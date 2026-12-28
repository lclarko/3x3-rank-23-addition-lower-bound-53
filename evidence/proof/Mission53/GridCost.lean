module
public import Mission53.GridData
/-!
Ordinary coordinate-permuting action. The full GL change of frame certainly
preserves identities, but here a proof that the inputs permute is also needed.
The proof moves an actual straight-line program and evaluates every renamed wire.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB Reduction PointProof

def movedLeg {n : Nat} (e : Move) (u : Fin n → Nat) := fun i => turn e (u i)

theorem acts {e : Move} (h : e ∈ actions) : e.left < 168 ∧ e.right < 168 := by
  have cl := List.all_eq_true.mp certified e h
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp cl).1

theorem coordinates {e : Move} (h : e ∈ actions) (j : Nat) (hj : j < 9) :
    coord e j < 9 ∧ turn e (2^j) = 2^(coord e j) ∧
      old e j < 9 ∧ turn e (2^(old e j)) = 2^j := by
  have cl := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp certified e h)).2
  exact of_decide_eq_true (List.all_eq_true.mp cl j (List.mem_range.mpr hj))

theorem acting {e : Move} (h : e ∈ actions) {n : Nat} (u : Fin n → Nat) :
    Reframe u (movedLeg e u) := by
  obtain ⟨a,b⟩ := acts h
  obtain ⟨p,p'⟩ := frame_inverse _ a
  obtain ⟨q,q'⟩ := frame_inverse _ b
  have first : Reframe u (fun i => op e.transpose (u i)) := by
    unfold op
    cases e.transpose with
    | false => exact Reframe.refl _
    | true => exact Reframe.transpose _
  exact Reframe.trans first <| Reframe.trans (Reframe.transpose _)
    (Reframe.trans (Reframe.step _ _ _ q q')
      (Reframe.trans (Reframe.transpose _) (Reframe.step _ _ _ p p')))

def wire (e : Move) (j : Nat) := if j < 9 then coord e j else j
def rename (e : Move) (P : SLP) := P.map (fun g => (wire e g.1, wire e g.2))

theorem wire_lt {e : Move} (h : e ∈ actions) {j k : Nat} (hj : j < 9+k) :
    wire e j < 9+k := by
  unfold wire
  split
  · next hj' => have := (coordinates h _ hj').1; omega
  · exact hj

theorem rename_wf {e : Move} (h : e ∈ actions) (P : SLP) (wf : WF 9 P) : WF 9 (rename e P) := by
  induction P with
  | nil => exact True.intro
  | cons g R ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hR⟩ := wf
    have ua := wire_lt h ha
    have ub := wire_lt h hb
    have eq : (rename e R).length = R.length := by simp [rename]
    change WF 9 ((wire e a,wire e b) :: rename e R)
    rw [WF,eq]
    exact ⟨ua,ub,ih hR⟩

theorem rename_value {e : Move} (h : e ∈ actions) (P : SLP) (wf : WF 9 P)
    (j : Nat) (hj : j < 9+P.length) :
    val 9 (rename e P) (wire e j) = turn e (val 9 P j) := by
  induction P generalizing j with
  | nil =>
    have hj9 : j < 9 := by simpa using hj
    have cert := coordinates h j hj9
    rw [wire,ite_eq_left hj9,val_input _ _ cert.1,val_input _ _ hj9,cert.2.1]
  | cons g R ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hR⟩ := wf
    have eq : (rename e R).length = R.length := by simp [rename]
    change val 9 ((wire e a,wire e b) :: rename e R) (wire e j) = _
    by_cases lt : j < 9+R.length
    · have less : wire e j < 9+(rename e R).length := by rw [eq];exact wire_lt h lt
      rw [val_cons_lt _ _ _ _ less,val_cons_lt _ _ _ _ lt]
      exact ih hR _ lt
    · simp only [List.length_cons] at hj
      have he : j = 9+R.length := by omega
      have stop : wire e j = 9+(rename e R).length := by
        rw [eq,he,wire,ite_eq_right (by omega)]
      rw [stop,he,val_head,val_head,ih hR _ ha,ih hR _ hb,turn_xor]

theorem move_computes {e : Move} (h : e ∈ actions) {n : Nat} {u : Fin n → Nat}
    {P : SLP} (hp : Computes 9 P (fun w => ∃ t, u t=w)) :
    Computes 9 (rename e P) (fun w => ∃ t, movedLeg e u t=w) := by
  refine ⟨rename_wf h _ hp.1,?_⟩
  rintro x ⟨i,rfl⟩
  obtain ⟨j,hj,e0⟩ := hp.2 _ ⟨i,rfl⟩
  refine ⟨wire e j,?_,?_⟩
  · rw [rename,List.length_map]
    exact wire_lt h hj
  · rw [rename_value h _ hp.1 _ hj,e0]
    rfl

def tapMask {n : Nat} (u : Fin n → Nat) :=
  bsum (fun j => (List.ofFn u).contains (2^j)) 9

theorem tap_bit {n : Nat} (u : Fin n → Nat) {j : Nat} (hj : j < 9) :
    (tapMask u).testBit j = true ↔ ∃ i, u i = 2^j := by
  rw [tapMask,bit_pack hj,List.contains_iff_mem,List.mem_ofFn]

theorem tap_image {n : Nat} (u : Fin n → Nat) (lo : ∀ i, u i < 512)
    {e : Move} (h : e ∈ actions) : tapMask (movedLeg e u) = shifted e (tapMask u) := by
  apply bit_bound_ext (n:=9) (bsum_lt _ 9) (bsum_lt _ 9)
  intro j hj
  have c := (coordinates h j hj).2.2
  apply Bool.eq_iff_iff.mpr
  change (tapMask (movedLeg e u)).testBit j = true ↔ (shifted e (tapMask u)).testBit j = true
  rw [tap_bit _ hj,shifted,bit_pack hj,tap_bit _ c.1]
  obtain ⟨a,b⟩ := acts h
  constructor
  · rintro ⟨i,hi⟩
    have he : turn e (u i) = turn e (2^(old e j)) := hi.trans c.2.symm
    have eq := congrArg (undo e) he
    have bound : 2^(old e j)<512 :=
      Nat.pow_lt_pow_right (by decide : 1<2) c.1
    rw [undo_turn e a b (lo i),undo_turn e a b bound] at eq
    exact ⟨i,eq⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,(congrArg (turn e) hi).trans c.2⟩

private theorem nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | a :: xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups,List.mem_filter]
    · exact nodup _
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == a) xs
  simp only [List.length_cons]
  omega

theorem count_taps {n : Nat} (u : Fin n → Nat) : taps u ≤ pop (tapMask u) := by
  let J := (List.range 9).filter (fun j => (tapMask u).testBit j)
  have sub : (distinct u).filter Coordinate ⊆ J.map (fun j => 2^j) := by
    intro x hx
    obtain ⟨hv,unit⟩ := List.mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := (show ∃ j, j<9 ∧ x=2^j by simpa [Coordinate] using unit)
    have present : ∃ i, u i = 2^j := by
      simpa only [distinct,List.mem_eraseDups,List.mem_ofFn] using hv
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_range.mpr hj,(tap_bit _ hj).mpr present⟩,rfl⟩
  have hn : ((distinct u).filter Coordinate).Nodup := List.Pairwise.filter _ (nodup (List.ofFn u))
  have h := hn.length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem send_to_grid {n : Nat} (u : Fin n → Nat) (lo : ∀ i, u i<512) (m : 6 ≤ taps u) :
    ∃ e ∈ actions, tapMask (movedLeg e u) ∈ grids := by
  have h := choices (tapMask u) (bsum_lt _ 9) (Nat.le_trans m (count_taps u))
  have present : select (tapMask u) ∈ actions := by
    have aux (k : Nat) (hk : k < actions.length) : actions.getD k ⟨0,0,0,false⟩ ∈ actions := by
      simp only [List.getD,List.getElem?_eq_getElem hk,Option.getD]
      exact List.getElem_mem hk
    exact aux _ h.1
  exact ⟨_,present,(tap_image u lo present).symm ▸ h.2⟩

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.move_computes
#print axioms Mission53.RR.Grid.send_to_grid
