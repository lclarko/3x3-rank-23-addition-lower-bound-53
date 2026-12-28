module
public import Mission53.Saturation
/-! The exceptional list. The unique slot with mask 192 is distinguished.
The four tests use masks 84, 95, 186 and 83. The last has one extra hit. -/
@[expose] public section
namespace Mission53.Four
open AddLB

def exceptionWords : List Nat :=
  [40,135,184,192,238,256,260,288,360,365,365,384,384,390,430,438,438,455,455,504,504,511,511]

theorem hits_perm {u : Leg} (hp : (words u).Perm exceptionWords) (q : Nat) :
    (hits u q).length = exceptionWords.countP (dot q) := by
  rw [← hp.countP_eq (dot q),words,List.countP_map,List.countP_eq_length_filter]
  rfl

def delta (a : Nat) := mul 84 a ^^^ mul 244 a ^^^ mul 224 a

theorem delta_bound (a : Nat) : delta a < 512 :=
  Nat.xor_lt_two_pow (n:=9)
    (Nat.xor_lt_two_pow (n:=9) (mul_bound _ _) (mul_bound _ _)) (mul_bound _ _)

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

theorem invA : ∀ x, x < 512 → mul 84 (mul 84 x) = x := by decide +kernel
theorem invB : ∀ x, x < 512 → mul 95 (mul 244 x) = x := by decide +kernel
theorem sepB : ∀ x, x < 512 → mul 244 (mul 95 x) = x := by decide +kernel
theorem sepC : ∀ x, x < 64 → mul 11 (mul 186 x) = x := by decide +kernel
theorem sepD : ∀ x, x < 64 → mul 19 (mul 83 x) = x := by decide +kernel

theorem fromC : ∀ x, x < 64 →
    mul 186 (mul 224 (mul 186 x)) = mul 186 x ∧
    mul 83 (delta (mul 186 x)) = 0 := by decide +kernel

theorem fromD : ∀ x, x < 512 → mul 83 (mul 19 (mul 83 x)) = mul 83 x := by
  decide +kernel

theorem intersection : ∀ a, a < 512 →
    mul 186 (mul 224 a) = a → mul 83 (mul 19 a) = a → mul 186 (mul 84 a) = 0 := by
  decide +kernel

/-- In the two tight invertible slices, and in the six-hit slice, the same
distinguished response must be one. Their three preimages sum to a kernel input of
the seven-hit slice. Hence the distinguished output lies in both rectangular images.
The first preimage is then silent in the six-hit slice, a contradiction. -/
theorem impossible {u v w : Leg} (hd : IsDecomp u v w) (hp : (words u).Perm exceptionWords) :
    False := by
  have here : 192 ∈ words u := hp.mem_iff.mpr (by decide)
  obtain ⟨p,pp,pe⟩ := List.mem_map.mp here
  have hit (q : Nat) (h : dot q 192 = true) : p ∈ hits u q :=
    List.mem_filter.mpr ⟨pp, pe.symm ▸ h⟩
  have HA := hit 84 (by decide)
  have HB := hit 95 (by decide)
  have HC := hit 186 (by decide)
  have HD := hit 83 (by decide)
  have hA : (hits u 84).length = 9 := by rw [hits_perm hp]; decide +kernel
  have hB : (hits u 95).length = 9 := by rw [hits_perm hp]; decide +kernel
  have hC : (hits u 186).length = 6 := by rw [hits_perm hp]; decide +kernel
  have hD : (hits u 83).length = 7 := by rw [hits_perm hp]; decide +kernel
  let a := reflect (ofFin w p)
  have ha : a < 512 := bsum_lt _ 9
  have eA : Separate 84 9 := left_separate (r:=84) invA
  have eB : Separate 95 9 := left_separate (r:=244) sepB
  have eC : Separate 186 6 := left_separate (r:=11) sepC
  have eD : Separate 83 6 := left_separate (r:=19) sepD
  obtain ⟨x,hx,hq,_⟩ := preimage hd HC hC eC
  have hc := fromC x hx
  rw [hq] at hc
  have da := required hd HA hA eA (invA a ha)
  have db := required hd HB hB eB (invB a ha)
  have dc := required hd HC hC eC hc.1
  have dd : dot (delta a) (ofFin v p) = true := by
    unfold delta
    rw [read_add,read_add,da,db,dc]
    rfl
  obtain ⟨t,ht,hq'⟩ := one_spare hd HD hD eD (delta_bound a) hc.2 dd
  have ht' := fromD t ht
  rw [hq'] at ht'
  have z := silent hd HC hC eC (intersection a ha hc.1 ht')
  exact Bool.false_ne_true (z.symm.trans da)

end Mission53.Four
#print axioms Mission53.Four.impossible
