module
public import Mission53.ShortCounts
public import Mission53.TripleFrames
/-!
Multiplicity in a 23-slot original-table profile. Once one triple is
present, the excess is at most four. This is independent of any circuit,
any realization, and all census assumptions.
-/
@[expose] public section
namespace Mission53.RR.Triple
open AddLB
set_option maxRecDepth 16384

def Tripled (u : Leg) : Prop := ∃ p, 3 ≤ occupancy [u p] u

theorem occupancy_mono {S T : List Nat} (u : Leg) (hs : S ⊆ T) :
    occupancy S u ≤ occupancy T u := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hs (of_decide_eq_true (List.mem_filter.mp hi).2))⟩

theorem occupancy_transport (x : Nat) (hx : 0 < x) (hb : x < 512) (u : Leg) :
    occupancy [x] u ≤ occupancy [0,PointProof.representative x] (fun i => PointProof.action x (u i)) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
  change PointProof.action x (u i) ∈ _
  rw [he, (PointProof.entry_good x hx hb).2.2.2]
  simp

/-- Exact bound on a chosen word, and classification of any tripled word. -/
theorem profile_multiplicity {u : Leg} (s : OriginalLists u) (p : Fin 23) :
    occupancy [u p] u ≤ 3 ∧
      (3 ≤ occupancy [u p] u → PointProof.representative (u p) = 1) := by
  have nz : 0 < u p := ((s u (Reframe.refl _)).1 p).1
  have small : u p < 512 := ((s u (Reframe.refl _)).1 p).2
  let z : Leg := fun i => PointProof.action (u p) (u i)
  have caps := (s z (PointProof.action_frame (u p) nz small u)).2.1
  have trans := occupancy_transport (u p) nz small u
  change occupancy [u p] u ≤ occupancy [0,PointProof.representative (u p)] z at trans
  rcases (PointProof.entry_good (u p) nz small).2.2.1 with one | ten | full
  · have cap := caps ⟨492,[1],20,3⟩ (List.mem_of_getElem? (i:=492) rfl) (by decide)
    change occupancy [0,1] z ≤ 3 at cap
    rw [one] at trans
    constructor
    · omega
    · intro _; exact one
  · have cap := caps ⟨493,[10],21,2⟩ (List.mem_of_getElem? (i:=493) rfl) (by decide)
    change occupancy [0,10] z ≤ 2 at cap
    rw [ten] at trans
    constructor <;> omega
  · have cap := caps ⟨494,[84],21,2⟩ (List.mem_of_getElem? (i:=494) rfl) (by decide)
    change occupancy [0,84] z ≤ 2 at cap
    rw [full] at trans
    constructor <;> omega

theorem profile_reframe {u z : Leg} (s : OriginalLists u) (f : Reframe u z) : OriginalLists z :=
  fun q g => s q (Reframe.trans f g)

private theorem occupancy_insert (u : Leg) (x : Nat) (S : List Nat) (hx : x ∉ S) :
    occupancy (x :: S) u = occupancy [x] u + occupancy S u := by
  have aux (L : List (Fin 23)) :
      (L.filter (fun i => decide (u i ∈ x :: S))).length =
      (L.filter (fun i => decide (u i ∈ [x]))).length +
      (L.filter (fun i => decide (u i ∈ S))).length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
      by_cases he : u a = x
      · simpa [he, hx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using congrArg Nat.succ ih
      · by_cases hm : u a ∈ S <;> simpa [he, hm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

  exact aux _

private theorem moved_profile_cap {u : Leg} (s : OriginalLists u)
    (e : Reduction.Move) (hs : e.source < 496) (hl : e.left < 168) (hr : e.right < 168)
    (hn : (Reduction.row e.source).basis ≠ []) :
    occupancy (Reduction.moved e) u ≤ (Reduction.row e.source).cap := by
  let z : Leg := fun i => Reduction.undo e (u i)
  have move := Reduction.inverse_frame e hl hr u
  have inside (i : Fin 23) (hi : u i ∈ Reduction.moved e) : z i ∈ Reduction.space e.source := by
    obtain ⟨x,hx,he⟩ := Reduction.moved_mem e hi
    change Reduction.undo e (u i) ∈ _
    rw [← he, Reduction.undo_turn e hl hr (Reduction.low e.source hs x hx)]
    exact hx
  have monotone : occupancy (Reduction.moved e) u ≤ occupancy (Reduction.space e.source) z := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (inside i (of_decide_eq_true (List.mem_filter.mp hi).2))⟩
  have cap := (s z move).2.1 (Reduction.row e.source) (Reduction.inside e.source hs) hn
  exact Nat.le_trans monotone cap

/-- No second triple. Every distinct marked word must lie on an axis through 1. -/
theorem second {u : Leg} (s : OriginalLists u) (ht : 3 ≤ occupancy [1] u)
    (j : Fin 23) (ne : u j ≠ 1) :
    occupancy [u j] u ≤ 2 ∧
      (2 ≤ occupancy [u j] u → u j ∈ ShortProof.rowAxis ∨ u j ∈ ShortProof.colAxis) := by
  have bounds := (s u (.refl _)).1 j
  have ck := planes_checked ⟨u j,bounds.2⟩ (by simp;omega)
  let e := plane (u j)
  obtain ⟨hs,hl,hr,hn,one,other,cap,axis⟩ := ck
  have lean := moved_profile_cap s e hs hl hr hn
  have add := occupancy_insert u 1 [u j] (by simp [Ne.symm ne])
  have mono := occupancy_mono u (S := [1,u j]) (T := Reduction.moved e)
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact one
        · exact other)
  have le : 3 + occupancy [u j] u ≤ (Reduction.row e.source).cap := by omega
  have lim : (Reduction.row e.source).cap ≤ 5 := cap
  constructor
  · omega
  · intro h; exact axis (show 5 ≤ (Reduction.row e.source).cap by omega)

private theorem repeated_axis {u : Leg} (s : OriginalLists u)
    (ht : 3 ≤ occupancy [1] u) (j : Fin 23)
    (hj : 2 ≤ occupancy [u j] u) : u j ∈ ShortProof.rowAxis ∨ u j ∈ ShortProof.colAxis := by
  by_cases h : u j = 1
  · left; rw [h]; decide
  · exact (second s ht j h).2 hj

private theorem no_opposite {u : Leg} (s : OriginalLists u)
    (hp2 : 3 ≤ occupancy [1] u) (i j : Fin 23)
    (hi : 2 ≤ occupancy [u i] u) (hj : 2 ≤ occupancy [u j] u)
    (row : u i ∈ ShortProof.rowAxis) (col : u j ∈ ShortProof.colAxis)
    (big : 1 < u i) (big' : 1 < u j) : False := by
  have small : u i < 8 := by
    simp only [ShortProof.rowAxis,List.mem_cons,List.not_mem_nil,or_false] at row
    omega
  have ne : u i ≠ u j := by
    intro he
    rw [he] at row
    simp only [ShortProof.rowAxis,ShortProof.colAxis,List.mem_cons,List.not_mem_nil,or_false] at row col
    omega
  have ck := ShortProof.opposite_checked ⟨u i,small⟩ (u j) col big big'
  have cap := moved_profile_cap s (ShortProof.opposite (u i) (u j)) (by change 411 < 496; decide) ck.1 ck.2.1
    (by change (Reduction.row 411).basis ≠ []; decide)
  change occupancy (Reduction.moved (ShortProof.opposite (u i) (u j))) u ≤ 6 at cap
  have first : 1 ∉ [u i,u j] := by simp; omega
  have add1 := occupancy_insert u 1 [u i,u j] first
  have add2 := occupancy_insert u (u i) [u j] (by simpa using ne)
  have mono := occupancy_mono u (S := [1,u i,u j])
    (T := Reduction.moved (ShortProof.opposite (u i) (u j)))
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ck.2.2.1
        · exact ck.2.2.2.1
        · exact ck.2.2.2.2)
  omega

private theorem row_cap {u : Leg} (s : OriginalLists u) :
    occupancy ShortProof.rowAxis u ≤ 7 :=
  (s u (.refl _)).2.1 ⟨410,[1,2,4],15,7⟩ (List.mem_of_getElem? (i:=410) rfl) (by decide)

private theorem col_cap {u : Leg} (s : OriginalLists u) :
    occupancy ShortProof.colAxis u ≤ 7 := by
  let z : Leg := fun i => reflect (u i)
  have sz := profile_reframe s (Reframe.transpose u)
  have cap := row_cap sz
  change occupancy ShortProof.rowAxis z ≤ 7 at cap
  have ck : ∀ x : Fin 512, x.val ∈ ShortProof.colAxis ↔ reflect x.val ∈ ShortProof.rowAxis := by
    decide +kernel
  have eq : occupancy ShortProof.colAxis u = occupancy ShortProof.rowAxis z := by
    unfold occupancy
    congr 2
    funext i
    simp only [z, ck ⟨u i,((s u (Reframe.refl _)).1 i).2⟩]
  omega

/-- Once one tripled word is normalized to 1, all doubled words lie on a
single common axis, which contains at most seven slots. -/
theorem profile_common_axis {u : Leg} (s : OriginalLists u)
    (hp2 : 3 ≤ occupancy [1] u) :
    ∃ A : List Nat, occupancy A u ≤ 7 ∧
      ∀ i, 2 ≤ occupancy [u i] u → u i ∈ A := by
  classical
  by_cases all : ∀ i, 2 ≤ occupancy [u i] u → u i ∈ ShortProof.rowAxis
  · exact ⟨ShortProof.rowAxis,row_cap s,all⟩
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp all
    have doubled : 2 ≤ occupancy [u j] u := Classical.byContradiction (fun hn => hj (fun h => False.elim (hn h)))
    have nr : u j ∉ ShortProof.rowAxis := fun h => hj (fun _ => h)
    have cj := (repeated_axis s hp2 j doubled).resolve_left nr
    refine ⟨ShortProof.colAxis,col_cap s,?_⟩
    intro i hi
    by_cases ci : u i ∈ ShortProof.colAxis
    · exact ci
    have ri := (repeated_axis s hp2 i hi).resolve_right ci
    have bi : 1 < u i := by
      have pos := ((s u (Reframe.refl _)).1 i).1
      have ne : u i ≠ 1 := by intro he; apply ci; rw [he]; decide
      omega
    have bj : 1 < u j := by
      have pos := ((s u (Reframe.refl _)).1 j).1
      have ne : u j ≠ 1 := by intro he; apply nr; rw [he]; decide
      omega
    exact False.elim (no_opposite s hp2 i j hi doubled ri cj bi bj)


private theorem ofFn_range (u : Leg) : List.ofFn u = (List.finRange 23).map u := by
  simp [List.finRange]

private theorem occurrence_count (u : Leg) (x : Nat) :
    (List.ofFn u).count x = occupancy [x] u := by
  rw [List.count_eq_length_filter,ofFn_range,List.filter_map,List.length_map]
  unfold occupancy
  congr 2
  funext i
  by_cases he : u i = x <;> simp [he]

private theorem axis_excess {u : Leg} (s : OriginalLists u) (p : Fin 23) (hp : u p = 1)
    (ht : 3 ≤ occupancy [1] u) (A : List Nat) (cap : occupancy A u ≤ 7)
    (all : ∀ i, 2 ≤ occupancy [u i] u → u i ∈ A) : repeats u ≤ 4 := by
  let L := List.ofFn u
  let R := L.erase 1
  have sub : R.Sublist L := List.erase_sublist
  have mem : 1 ∈ L := List.mem_ofFn.mpr ⟨p,hp⟩
  have len : R.length = 22 := by
    change (L.erase 1).length = 22
    rw [List.length_erase_of_mem mem]
    simp [L]
  have bound : ∀ x, R.count x ≤ 2 := by
    intro x
    by_cases he : x = 1
    · rw [he]
      have top := (profile_multiplicity s p).1
      rw [hp] at top
      change ((List.ofFn u).erase 1).count 1 ≤ 2
      rw [List.count_erase_self, occurrence_count]
      omega
    apply Nat.le_trans (sub.count_le x)
    by_cases hx : x ∈ List.ofFn u
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx
      change (List.ofFn u).count x ≤ 2
      rw [← hj,occurrence_count]
      exact (second s ht j (hj ▸ he : u j ≠ 1)).1
    · exact Nat.le_trans (Nat.le_of_eq (List.count_eq_zero.mpr hx)) (Nat.zero_le _)
  have unique : ∀ x, (fun y => decide (y ∈ A)) x = false → (List.ofFn u).count x ≤ 1 := by
    intro x hx
    have hnot : x ∉ A := of_decide_eq_false hx
    by_cases hm : x ∈ List.ofFn u
    · obtain ⟨p,hp⟩ := List.mem_ofFn.mp hm
      have no : ¬ 2 ≤ occupancy [u p] u := fun he => hnot (hp ▸ all p he)
      rw [← hp, occurrence_count]
      omega
    · rw [List.count_eq_zero.mpr hm]; exact Nat.zero_le _
  have count := ShortCountProof.list_bound R (fun x => decide (x ∈ A)) bound
    (fun x hx => Nat.le_trans (sub.count_le x) (unique x hx))
  have less := (sub.filter (fun x => decide (x ∈ A))).length_le
  have filtereq : ((List.ofFn u).filter (fun x => decide (x ∈ A))).length = occupancy A u := by
    rw [ofFn_range,List.filter_map,List.length_map]
    rfl
  have ideal : R.eraseDups ⊆ L.eraseDups := by
    intro x hx
    exact List.mem_eraseDups.mpr (sub.subset (List.mem_eraseDups.mp hx))
  have d : R.eraseDups.length ≤ (distinct u).length :=
    (ShortCountProof.dedup_nodup _).length_le_of_subset ideal
  have e : (L.filter (fun x => decide (x ∈ A))).length ≤ 7 := filtereq ▸ cap
  unfold repeats
  omega

private theorem singleton_map (u : Leg) (f : Nat → Nat) (x : Nat) :
    occupancy [x] u ≤ occupancy [f x] (fun i => f (u i)) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 23))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by simp [he])⟩

/-- Any length-23 list passing the old profile and containing a triple
has at most four excess occurrences. -/
theorem triple_excess {u : Leg} (s : OriginalLists u) (t : Tripled u) : repeats u ≤ 4 := by
  obtain ⟨p,hp2⟩ := t
  have hp := (s u (Reframe.refl _)).1 p
  let z : Leg := fun i => PointProof.action (u p) (u i)
  have frame := PointProof.action_frame (u p) hp.1 hp.2 u
  have sz : OriginalLists z := profile_reframe s frame
  have rep := (profile_multiplicity s p).2 hp2
  have one : z p = 1 := ((PointProof.entry_good (u p) hp.1 hp.2).2.2.2).trans rep
  have count := singleton_map u (PointProof.action (u p)) (u p)
  have image : PointProof.action (u p) (u p) = 1 := one
  rw [image] at count
  change occupancy [u p] u ≤ occupancy [1] z at count
  obtain ⟨A,cap,inside⟩ := profile_common_axis (u:=z) sz (by omega)
  have excess := axis_excess (u:=z) sz p one (by omega) A cap inside
  exact Nat.le_trans (ShortCountProof.repeats_map u (PointProof.action (u p))) excess

end Mission53.RR.Triple
#print axioms Mission53.RR.Triple.profile_multiplicity
#print axioms Mission53.RR.Triple.second
#print axioms Mission53.RR.Triple.profile_common_axis
#print axioms Mission53.RR.Triple.triple_excess
