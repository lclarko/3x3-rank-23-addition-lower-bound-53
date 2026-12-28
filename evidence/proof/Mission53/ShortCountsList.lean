module
public import Mission53.TwentyTwo
@[expose] public section
namespace Mission53.RR.ShortCountProof
open AddLB

private theorem count_remove (L : List Nat) (a : Nat) :
    L.length = (L.filter (fun b => !(b == a))).length + L.count a := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases he : b = a
    · subst b
      simpa [List.filter_cons, List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ ih
    · simpa [List.filter_cons, List.count_cons, he, Ne.symm he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ ih

private theorem filter_remove (L : List Nat) (a : Nat) (p : Nat → Bool) :
    (L.filter p).length = ((L.filter (fun b => !(b == a))).filter p).length +
      (if p a then L.count a else 0) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    by_cases he : b = a
    · subst b
      cases hp : p a with
      | false => simpa [hp] using ih
      | true => simpa [hp, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ ih
    · cases hb : p b <;> cases ha : p a <;>
        simp [he, hb, ha] at ih ⊢ <;> omega

/-- Multiplicity at most two, and uniqueness outside p, bound excess by half
    the number of slots in p. No list order or sorting assumption is used. -/
theorem list_bound (L : List Nat) (p : Nat → Bool)
    (hc : ∀ x, L.count x ≤ 2)
    (hu : ∀ x, p x = false → L.count x ≤ 1) :
    2*L.length ≤ 2*L.eraseDups.length + (L.filter p).length := by
  match L with
  | [] => simp
  | a :: L =>
    let R := L.filter (fun b => !(b == a))
    have sub : List.Sublist R (a :: L) := List.Sublist.trans (List.filter_sublist) (List.sublist_cons_self _ _)
    have ih := list_bound R p (fun x => Nat.le_trans (sub.count_le x) (hc x))
      (fun x hx => Nat.le_trans (sub.count_le x) (hu x hx))
    have hl := count_remove L a
    have hf := filter_remove L a p
    change (L.filter p).length = (R.filter p).length + (if p a then L.count a else 0) at hf
    have ha := hc a
    simp only [List.count_cons_self] at ha
    rw [List.eraseDups_cons, List.length_cons]
    change 2*(L.length+1) ≤ 2*(R.eraseDups.length+1) + ((a :: L).filter p).length
    have he : ((a :: L).filter p).length =
        (R.filter p).length + (if p a then L.count a + 1 else 0) := by
      cases hp : p a <;> simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_zero] at hf ⊢ <;> omega
    rw [he]
    cases hp : p a with
    | false =>
      have hz := hu a hp
      simp only [List.count_cons_self] at hz
      simp only [Bool.false_eq_true, ite_false]
      change L.length = R.length + L.count a at hl
      omega
    | true =>
      simp only [↓reduceIte]
      change L.length = R.length + L.count a at hl
      omega
termination_by L.length
decreasing_by
  have hf := List.length_filter_le (fun b => !(b == a)) L
  simp only [List.length_cons]
  omega

theorem dedup_nodup (L : List Nat) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: L =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp [List.mem_eraseDups, List.mem_filter]
    · exact dedup_nodup (L.filter (fun b => !(b == a)))
termination_by L.length
decreasing_by
  have hf := List.length_filter_le (fun b => !(b == a)) L
  simp only [List.length_cons]
  omega

/-- Applying any value map can only increase excess occurrences. -/
theorem repeats_map {n : Nat} (u : Fin n → Nat) (f : Nat → Nat) :
    repeats u ≤ repeats (fun i => f (u i)) := by
  have hn : (distinct (fun i => f (u i))).Nodup := dedup_nodup _
  have hs : distinct (fun i => f (u i)) ⊆ (distinct u).map f := by
    intro x hx
    have hm : ∃ i, f (u i) = x := by simpa only [distinct,List.mem_eraseDups,List.mem_ofFn] using hx
    obtain ⟨i,he⟩ := hm
    apply List.mem_map.mpr
    refine ⟨u i,?_,he⟩
    simp only [distinct,List.mem_eraseDups,List.mem_ofFn]
    exact ⟨i,rfl⟩
  have hl := hn.length_le_of_subset hs
  simp only [List.length_map] at hl
  unfold repeats
  omega

end Mission53.RR.ShortCountProof
#print axioms Mission53.RR.ShortCountProof.list_bound
#print axioms Mission53.RR.ShortCountProof.repeats_map
