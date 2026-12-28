module
public import Mission53.TripleCounts
@[expose] public section
namespace Mission53.RR.Marked
open AddLB

def count {n : Nat} (u : Fin n → Nat) : Nat :=
  ((distinct u).filter (fun x => decide (2 ≤ (List.ofFn u).count x))).length

private theorem count_remove (L : List Nat) (a : Nat) :
    L.length = (L.filter (fun b => !(b == a))).length + L.count a := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases he : b = a
    · subst b
      simpa [List.filter_cons,List.count_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg Nat.succ ih
    · simpa [List.filter_cons,List.count_cons,he,Ne.symm he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg Nat.succ ih

/-- Sum the multiplicities of the distinct labels, without losing duplicates. -/
theorem sum_counts (L : List Nat) : (L.eraseDups.map (fun x => L.count x)).sum = L.length := by
  match L with
  | [] => rfl
  | a :: L =>
    let R := L.filter (fun b => !(b == a))
    have ih := sum_counts R
    have he : ∀ x, x ∈ R.eraseDups → (a :: L).count x = R.count x := by
      intro x hx
      have hm := List.mem_filter.mp (List.mem_eraseDups.mp hx)
      have ne : x ≠ a := by simpa using hm.2
      change (a :: L).count x = (L.filter (fun b => !(b == a))).count x
      rw [List.count_filter (by simp [ne])]
      simp [Ne.symm ne]
    rw [List.eraseDups_cons,List.map_cons,List.sum_cons]
    change (a :: L).count a + (R.eraseDups.map (fun x => (a :: L).count x)).sum = L.length+1
    have hm := List.map_congr_left he
    rw [hm,ih]
    have hl := count_remove L a
    simp only [List.count_cons_self]
    change L.length = R.length + L.count a at hl
    omega
termination_by L.length
decreasing_by
  have hf := List.length_filter_le (fun b => !(b == a)) L
  simp only [List.length_cons]
  omega

private theorem weighted_counts (D : List Nat) (f : Nat → Nat)
    (h : ∀ x ∈ D, 1 ≤ f x ∧ f x ≤ 3) :
    (D.map f).sum = D.length +
      (D.filter (fun x => decide (2 ≤ f x))).length +
      (D.filter (fun x => decide (3 ≤ f x))).length := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have cases : f a = 1 ∨ f a = 2 ∨ f a = 3 := by omega
    rcases cases with he | he | he <;>
      simp [he,ht,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega

/-- General accounting with at most three copies of each label. -/
theorem accounting {n : Nat} (u : Fin n → Nat)
    (h : ∀ x, (List.ofFn u).count x ≤ 3) :
    n = (distinct u).length + count u +
      ((distinct u).filter (fun x => decide (3 ≤ (List.ofFn u).count x))).length := by
  have hw := weighted_counts (distinct u) (fun x => (List.ofFn u).count x)
    (fun x hx => ⟨List.count_pos_iff.mpr (List.mem_eraseDups.mp hx),h x⟩)
  simp only [distinct] at hw
  rw [sum_counts,List.length_ofFn] at hw
  exact hw

theorem double_identity {n : Nat} (u : Fin n → Nat)
    (h : ∀ x, (List.ofFn u).count x ≤ 2) : count u = repeats u := by
  have hc := accounting u (fun x => Nat.le_trans (h x) (by decide))
  have hz : (distinct u).filter (fun x => decide (3 ≤ (List.ofFn u).count x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _ he
    have ht : 3 ≤ (List.ofFn u).count x := of_decide_eq_true he
    have hb := h x
    omega
  rw [hz,List.length_nil] at hc
  unfold repeats
  omega

theorem triple_identity {n : Nat} (u : Fin n → Nat) (x : Nat)
    (hx : (List.ofFn u).count x = 3)
    (h : ∀ y, y ≠ x → (List.ofFn u).count y ≤ 2) : count u + 1 = repeats u := by
  have hb : ∀ y, (List.ofFn u).count y ≤ 3 := by
    intro y
    by_cases he : y = x
    · rw [he,hx]; exact Nat.le_refl _
    · exact Nat.le_trans (h y he) (by decide)
  have hc := accounting u hb
  let T := (distinct u).filter (fun y => decide (3 ≤ (List.ofFn u).count y))
  have hn : T.Nodup := List.Pairwise.filter _ (ShortCountProof.dedup_nodup _)
  have hs : T ⊆ [x] := by
    intro y hy
    have ht : 3 ≤ (List.ofFn u).count y := of_decide_eq_true (List.mem_filter.mp hy).2
    have he : y = x := by
      apply Decidable.byContradiction
      intro ne
      have le := h y ne
      omega
    simp [he]
  have top := hn.length_le_of_subset hs
  have mem : x ∈ T := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_eraseDups.mpr (List.count_pos_iff.mp (by omega)), ?_⟩
    simp [hx]
  have pos := List.length_pos_of_mem mem
  have len : T.length = 1 := by simpa using Nat.le_antisymm (by simpa using top) pos
  change n = (distinct u).length + count u + T.length at hc
  rw [len] at hc
  unfold repeats
  omega

end Mission53.RR.Marked
#print axioms Mission53.RR.Marked.accounting
