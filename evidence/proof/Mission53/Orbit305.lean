module
public import Mission53.TwentyTwo
public import Mission53.CoverFrame

/-! An omitted configuration. Its six doubled labels become crossed-arm labels
under the checked frame P=84, Q=428. The generator identifies it by its orbit,
not by the module number or a numerical table index. -/
@[expose] public section
namespace Mission53.RR.Orbit
open AddLB
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def Excluded (u : Leg) : Prop := ∀ x ∈ [511,504,455,384,320,256], 2 ≤ occupancy [x] u

def frame : Reduction.Move := ⟨0,0,138,false⟩
def turn (x : Nat) := Reduction.turn frame x

def six : List Nat := [73,9,65,3,5,7]
def rowWords : List Nat := [3,5,7]
def colWords : List Nat := [73,9,65]

theorem frame_matrices : (PointProof.frame 0).1 = 84 ∧ (PointProof.frame 138).1 = 428 := by
  decide +kernel

theorem frame_images : ([511,504,455,384,320,256].map turn) = six := by decide +kernel

private theorem turn_frame (u : Leg) : Reframe u (fun i => turn (u i)) := by
  obtain ⟨hp,hp'⟩ := PointProof.frame_inverse frame.left (by decide)
  obtain ⟨hq,hq'⟩ := PointProof.frame_inverse frame.right (by decide)
  exact Reframe.trans (Reframe.transpose u)
    (Reframe.trans (Reframe.step _ _ _ hq hq')
      (Reframe.trans (Reframe.transpose _) (Reframe.step _ _ _ hp hp')))

private theorem singleton_map (u : Leg) (f : Nat → Nat) (x : Nat) :
    occupancy [x] u ≤ occupancy [f x] (fun i => f (u i)) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by simp [he])⟩

private theorem occ_insert (u : Leg) (x : Nat) (S : List Nat) (hx : x ∉ S) :
    occupancy (x :: S) u = occupancy [x] u + occupancy S u := by
  have aux (L : List (Fin 23)) :
      (L.filter (fun i => decide (u i ∈ x :: S))).length =
      (L.filter (fun i => decide (u i ∈ [x]))).length +
      (L.filter (fun i => decide (u i ∈ S))).length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢
      by_cases he : u a = x
      · simpa [he,hx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using congrArg Nat.succ ih
      · by_cases hm : u a ∈ S <;> simpa [he,hm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih
  exact aux _

private theorem occ_sum (u : Leg) (S : List Nat) (hn : S.Nodup) :
    occupancy S u = (S.map (fun x => occupancy [x] u)).sum := by
  induction S with
  | nil => change ((List.finRange 23).filter (fun _ => false)).length = 0; decide
  | cons x S ih =>
    have h := List.nodup_cons.mp hn
    rw [occ_insert u x S h.1,ih h.2]
    rfl

private theorem occ_mono (u : Leg) {S T : List Nat} (hs : S ⊆ T) : occupancy S u ≤ occupancy T u := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hs (of_decide_eq_true (List.mem_filter.mp hi).2))⟩

private theorem six_in_cross : six ⊆ cross := by
  have h : six.all (fun x => decide (x ∈ cross)) = true := by decide +kernel
  exact fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem cross_full (u : Leg) (cap : occupancy cross u ≤ 12)
    (lower : 12 ≤ occupancy six u) :
    occupancy cross u = 12 ∧ ∀ i, u i ∈ cross → u i ∈ six := by
  have mono := occ_mono u six_in_cross
  constructor
  · omega
  · intro i hi
    apply Decidable.byContradiction
    intro no
    let J := (List.finRange 23).filter (fun j => decide (u j ∈ six))
    have hnot : i ∉ J := by intro hm; exact no (of_decide_eq_true (List.mem_filter.mp hm).2)
    have hn : (i :: J).Nodup := List.nodup_cons.mpr ⟨hnot,List.Pairwise.filter _ (List.nodup_finRange 23)⟩
    have sub : i :: J ⊆ (List.finRange 23).filter (fun j => decide (u j ∈ cross)) := by
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (he ▸ hi)⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (six_in_cross (of_decide_eq_true (List.mem_filter.mp hm).2))⟩
    have hl := hn.length_le_of_subset sub
    change J.length + 1 ≤ occupancy cross u at hl
    change 12 ≤ J.length at lower
    omega

/-- Six doubled crossed-arm labels force the forbidden SixSix profile. -/
theorem crossed {u : Leg} (s : OriginalLists u)
    (double : ∀ x ∈ six, 2 ≤ occupancy [x] u) : SixSix u := by
  have cap := (s u (Reframe.refl _)).2.1 ⟨87,[1,2,4,8,64],11,12⟩
    (List.mem_of_getElem? (i:=87) rfl) (by decide)
  change occupancy cross u ≤ 12 at cap
  have sum := occ_sum u six (by decide)
  have h73 := double 73 (by decide)
  have h9 := double 9 (by decide)
  have h65 := double 65 (by decide)
  have h3 := double 3 (by decide)
  have h5 := double 5 (by decide)
  have h7 := double 7 (by decide)
  change occupancy six u = occupancy [73] u + (occupancy [9] u + (occupancy [65] u +
    (occupancy [3] u + (occupancy [5] u + (occupancy [7] u + 0))))) at sum
  obtain ⟨full,inside⟩ := cross_full u cap (by omega)
  have rowsum := occ_sum u rowWords (by decide)
  have colsum := occ_sum u colWords (by decide)
  change occupancy rowWords u = occupancy [3] u + (occupancy [5] u + (occupancy [7] u + 0)) at rowsum
  change occupancy colWords u = occupancy [73] u + (occupancy [9] u + (occupancy [65] u + 0)) at colsum
  have small : ∀ i, u i < 512 := fun i => ((s u (Reframe.refl _)).1 i).2
  have refl_cross : ∀ x : Fin 512, reflect x.val ∈ cross ↔ x.val ∈ cross := by decide +kernel
  have arm_cross : ∀ x : Fin 512, Arm x.val → x.val ∈ cross := by decide +kernel
  have arm_rows : ∀ x ∈ six, Arm x → x ∈ rowWords := by decide +kernel
  have arm_cols : ∀ x ∈ six, Arm (reflect x) → x ∈ colWords := by decide +kernel
  have six_arms : ∀ x ∈ six, Arm x ∨ Arm (reflect x) := by decide +kernel
  have refl_eq : occupancy cross (tr u) = occupancy cross u := by
    unfold occupancy tr
    congr 2
    funext i
    simp only [refl_cross ⟨u i,small i⟩]
  have row_sub : rset u ⊆ (List.finRange 23).filter (fun i => decide (u i ∈ rowWords)) := by
    intro i hi
    have arm : Arm (u i) := of_decide_eq_true (List.mem_filter.mp hi).2
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true
      (arm_rows (u i) (inside i (arm_cross ⟨u i,small i⟩ arm)) arm)⟩
  have col_sub : rset (tr u) ⊆ (List.finRange 23).filter (fun i => decide (u i ∈ colWords)) := by
    intro i hi
    have arm : Arm (reflect (u i)) := of_decide_eq_true (List.mem_filter.mp hi).2
    have xc : reflect (u i) ∈ cross := arm_cross ⟨reflect (u i),bsum_lt _ 9⟩ arm
    have uc := (refl_cross ⟨u i,small i⟩).mp xc
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (arm_cols (u i) (inside i uc) arm)⟩
  have row_bound := List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23)) row_sub
  have col_bound := List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23)) col_sub
  change (rset u).length ≤ occupancy rowWords u at row_bound
  change (rset (tr u)).length ≤ occupancy colWords u at col_bound
  have mono := occ_mono u six_in_cross
  exact ⟨full,by omega,by omega,by omega,fun i hi => six_arms (u i) (inside i hi)⟩

/-- The omitted high orbit cannot satisfy the original list profile. -/
theorem omitted {u : Leg} (s : OriginalLists u) : ¬ Excluded u := by
  intro e
  let z : Leg := fun i => turn (u i)
  have move := turn_frame u
  have sz : OriginalLists z := fun q g => s q (Reframe.trans move g)
  have doubled : ∀ x ∈ six, 2 ≤ occupancy [x] z := by
    intro x hx
    rw [← frame_images] at hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    have bound := singleton_map u turn y
    rw [he] at bound
    exact Nat.le_trans (e y hy) bound
  exact (sz z (Reframe.refl _)).2.2 (crossed sz doubled)

end Mission53.RR.Orbit
#print axioms Mission53.RR.Orbit.frame_images
#print axioms Mission53.RR.Orbit.crossed
#print axioms Mission53.RR.Orbit.omitted
