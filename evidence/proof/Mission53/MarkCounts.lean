module
public import Mission53.MarkCountsAux

/-! Marked words count distinct repeated labels, whereas repeats counts excess
occurrences. They agree for doubles; one unique triple contributes one extra. -/
@[expose] public section
namespace Mission53.RR.Marked
open AddLB
set_option maxRecDepth 16384

private theorem occurrence {n : Nat} (u : Fin n → Nat) (x : Nat) :
    (List.ofFn u).count x = ((List.finRange n).filter (fun i => decide (u i ∈ [x]))).length := by
  have hr : List.ofFn u = (List.finRange n).map u := by simp [List.finRange,Function.comp_def]
  rw [List.count_eq_length_filter,hr,List.filter_map,List.length_map]
  congr 2
  funext i
  by_cases he : u i = x <;> simp [he]

/-- No triple means every repeated label is exactly a double. -/
theorem ordinary {u : Leg} (t : ¬ Triple.Tripled u) : count u = repeats u := by
  apply double_identity
  intro x
  by_cases hx : x ∈ List.ofFn u
  · obtain ⟨p,hp⟩ := List.mem_ofFn.mp hx
    have ht : ¬ 3 ≤ occupancy [u p] u := fun he => t ⟨p,he⟩
    rw [← hp,occurrence]
    change ((List.finRange 23).filter (fun i => decide (u i ∈ [u p]))).length ≤ 2
    unfold occupancy at ht
    omega
  · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le _

/-- Short profiles have no triples, without any realization hypothesis. -/
theorem short {u : ShortLeg} (s : ShortLists u) : count u = repeats u := by
  apply double_identity
  intro x
  by_cases hx : x ∈ List.ofFn u
  · obtain ⟨p,hp⟩ := List.mem_ofFn.mp hx
    rw [← hp,occurrence]
    exact (profile_multiplicity s p).1
  · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le _

private theorem singleton_map {n : Nat} (u : Fin n → Nat) (f : Nat → Nat) (x : Nat) :
    ((List.finRange n).filter (fun i => decide (u i ∈ [x]))).length ≤
    ((List.finRange n).filter (fun i => decide (f (u i) ∈ [f x]))).length := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange n))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by simp [he])⟩

private theorem action_injective (x : Nat) (hx : 0 < x) (hb : x < 512)
    (a b : Nat) (ha : a < 512) (hb' : b < 512)
    (he : PointProof.action x a = PointProof.action x b) : a = b := by
  let e : Reduction.Move := ⟨0,(PointProof.entry x).1,(PointProof.entry x).2.1,false⟩
  have good := PointProof.entry_good x hx hb
  change Reduction.turn e a = Reduction.turn e b at he
  have eq := congrArg (Reduction.undo e) he
  rw [Reduction.undo_turn e good.1 good.2.1 ha,
    Reduction.undo_turn e good.1 good.2.1 hb'] at eq
  exact eq

/-- The profile permits exactly one triple, and every other value is at most
    doubled. Normalization is pulled back through a proved inverse frame. -/
theorem unique_triple {u : Leg} (s : OriginalLists u) (t : Triple.Tripled u) :
    ∃ x, (List.ofFn u).count x = 3 ∧ ∀ y, y ≠ x → (List.ofFn u).count y ≤ 2 := by
  obtain ⟨p,hp3⟩ := t
  have hp := (s u (Reframe.refl _)).1 p
  let z : Leg := fun i => PointProof.action (u p) (u i)
  have frame := PointProof.action_frame (u p) hp.1 hp.2 u
  have sz : OriginalLists z := Triple.profile_reframe s frame
  have rep := (Triple.profile_multiplicity s p).2 hp3
  have one : z p = 1 := ((PointProof.entry_good (u p) hp.1 hp.2).2.2.2).trans rep
  have increase := singleton_map u (PointProof.action (u p)) (u p)
  change occupancy [u p] u ≤ occupancy [z p] z at increase
  rw [one] at increase
  have triple : 3 ≤ occupancy [1] z := Nat.le_trans hp3 increase
  refine ⟨u p,?_,?_⟩
  · have upper := (Triple.profile_multiplicity s p).1
    rw [occurrence]
    change occupancy [u p] u = 3
    omega
  · intro y hy
    by_cases hmem : y ∈ List.ofFn u
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hmem
      have ne : z j ≠ 1 := by
        intro he
        have images : PointProof.action (u p) (u j) = PointProof.action (u p) (u p) := he.trans one.symm
        have vals := action_injective (u p) hp.1 hp.2 (u j) (u p)
          ((s u (Reframe.refl _)).1 j).2 hp.2 images
        exact hy (hj.symm.trans vals)
      have upper := (Triple.second sz triple j ne).1
      have lower := singleton_map u (PointProof.action (u p)) (u j)
      change occupancy [u j] u ≤ occupancy [z j] z at lower
      rw [← hj,occurrence]
      exact Nat.le_trans lower upper
    · rw [List.count_eq_zero.mpr hmem]; exact Nat.zero_le _

/-- A unique triple contributes two excess occurrences but just one marked word. -/
theorem tripled {u : Leg} (s : OriginalLists u) (t : Triple.Tripled u) :
    count u + 1 = repeats u := by
  obtain ⟨x,hx,other⟩ := unique_triple s t
  exact triple_identity u x hx other

/-- Existence of a repeated label makes the marked count positive. -/
theorem positive {n : Nat} {u : Fin n → Nat} (p : Fin n)
    (h : 2 ≤ (List.ofFn u).count (u p)) : 1 ≤ count u := by
  apply List.length_pos_of_mem (a:=u p)
  apply List.mem_filter.mpr
  exact ⟨List.mem_eraseDups.mpr (List.mem_ofFn.mpr ⟨p,rfl⟩),decide_eq_true h⟩

end Mission53.RR.Marked
#print axioms Mission53.RR.Marked.ordinary
#print axioms Mission53.RR.Marked.short
#print axioms Mission53.RR.Marked.unique_triple
#print axioms Mission53.RR.Marked.tripled
