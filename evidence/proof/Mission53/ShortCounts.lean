module
public import Mission53.TwentyTwo
public import Mission53.ShortCountsMoves
public import Mission53.ShortCountsList

/-! Counting consequences for active 22-slot identities, using only the
original RR numerical column and exact duplication. -/
@[expose] public section
namespace Mission53.RR
open AddLB
set_option maxRecDepth 16384

def shortOcc (S : List Nat) (u : ShortLeg) : Nat :=
  ((List.finRange 22).filter (fun i => decide (u i ∈ S))).length

theorem duplicate_occ (S : List Nat) (u : ShortLeg) (p : Fin 22) :
    occupancy S (duplicate u p) = shortOcc S u + (if u p ∈ S then 1 else 0) := by
  unfold occupancy shortOcc
  rw [List.finRange_succ_last]
  simp only [List.filter_append, List.length_append, List.filter_map, List.length_map]
  have he : (fun i : Fin 22 => decide (duplicate u p i.castSucc ∈ S)) =
      (fun i => decide (u i ∈ S)) := by
    funext i
    simp [duplicate, grow, i.isLt]
  simp only [Function.comp_def]
  rw [he]
  have hl : duplicate u p (Fin.last 22) = u p := rfl
  simp only [List.filter_cons, List.filter_nil, hl]
  by_cases hm : u p ∈ S <;> simp [hm]

theorem shortOcc_mono {S T : List Nat} (u : ShortLeg) (hs : S ⊆ T) :
    shortOcc S u ≤ shortOcc T u := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 22))
  intro i hi
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hs (of_decide_eq_true (List.mem_filter.mp hi).2))⟩

theorem shortOcc_transport (x : Nat) (hx : 0 < x) (hb : x < 512) (u : ShortLeg) :
    shortOcc [x] u ≤ shortOcc [0,PointProof.representative x] (fun i => PointProof.action x (u i)) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 22))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
  change PointProof.action x (u i) ∈ _
  rw [he, (PointProof.entry_good x hx hb).2.2.2]
  simp

/-- Exact bound on a chosen word, and classification of any word that repeats. -/
theorem profile_multiplicity {u : ShortLeg} (s : ShortLists u) (p : Fin 22) :
    shortOcc [u p] u ≤ 2 ∧
      (2 ≤ shortOcc [u p] u → PointProof.representative (u p) = 1) := by
  have nz : 0 < u p := ((s u (Reframe.refl _)).1 p).1
  have small : u p < 512 := ((s u (Reframe.refl _)).1 p).2
  let z : ShortLeg := fun i => PointProof.action (u p) (u i)
  have caps := (s z (PointProof.action_frame (u p) nz small u)).2 p
  have eq : z p = PointProof.representative (u p) := (PointProof.entry_good (u p) nz small).2.2.2
  have trans := shortOcc_transport (u p) nz small u
  change shortOcc [u p] u ≤ shortOcc [0,PointProof.representative (u p)] z at trans
  have dup := duplicate_occ [0,PointProof.representative (u p)] z p
  rw [eq] at dup
  have hm : PointProof.representative (u p) ∈ [0,PointProof.representative (u p)] := by simp
  rw [ite_eq_left hm] at dup
  rcases (PointProof.entry_good (u p) nz small).2.2.1 with one | ten | full
  · have cap := caps ⟨492,[1],20,3⟩ (List.mem_of_getElem? (i:=492) rfl) (by decide)
    change occupancy [0,1] (duplicate z p) ≤ 3 at cap
    rw [one] at dup trans
    constructor
    · omega
    · intro _; exact one
  · have cap := caps ⟨493,[10],21,2⟩ (List.mem_of_getElem? (i:=493) rfl) (by decide)
    change occupancy [0,10] (duplicate z p) ≤ 2 at cap
    rw [ten] at dup trans
    constructor <;> omega
  · have cap := caps ⟨494,[84],21,2⟩ (List.mem_of_getElem? (i:=494) rfl) (by decide)
    change occupancy [0,84] (duplicate z p) ≤ 2 at cap
    rw [full] at dup trans
    constructor <;> omega

theorem short_multiplicity (h : Inputs) {u : ShortLeg} (a : ActiveLeg u) (p : Fin 22) :
    shortOcc [u p] u ≤ 2 ∧
      (2 ≤ shortOcc [u p] u → PointProof.representative (u p) = 1) :=
  profile_multiplicity (short_lists h a) p


theorem short_profile_reframe {u z : ShortLeg} (s : ShortLists u) (f : Reframe u z) : ShortLists z :=
  fun q g => s q (Reframe.trans f g)

private theorem shortOcc_insert (u : ShortLeg) (x : Nat) (S : List Nat) (hx : x ∉ S) :
    shortOcc (x :: S) u = shortOcc [x] u + shortOcc S u := by
  have aux (L : List (Fin 22)) :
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

private theorem moved_profile_cap {u : ShortLeg} (s : ShortLists u)
    (e : Reduction.Move) (hs : e.source < 496) (hl : e.left < 168) (hr : e.right < 168)
    (hn : (Reduction.row e.source).basis ≠ []) (p : Fin 22)
    (hp : u p ∈ Reduction.moved e) :
    shortOcc (Reduction.moved e) u + 1 ≤ (Reduction.row e.source).cap := by
  let z : ShortLeg := fun i => Reduction.undo e (u i)
  have move := Reduction.inverse_frame e hl hr u
  have inside (i : Fin 22) (hi : u i ∈ Reduction.moved e) : z i ∈ Reduction.space e.source := by
    obtain ⟨x,hx,he⟩ := Reduction.moved_mem e hi
    change Reduction.undo e (u i) ∈ _
    rw [← he, Reduction.undo_turn e hl hr (Reduction.low e.source hs x hx)]
    exact hx
  have monotone : shortOcc (Reduction.moved e) u ≤ shortOcc (Reduction.space e.source) z := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 22))
    intro i hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (inside i (of_decide_eq_true (List.mem_filter.mp hi).2))⟩
  have cap := (s z move).2 p (Reduction.row e.source) (Reduction.inside e.source hs) hn
  have eq := duplicate_occ (Reduction.space e.source) z p
  rw [ite_eq_left (inside p hp)] at eq
  change occupancy (Reduction.space e.source) (duplicate z p) ≤ _ at cap
  omega


private theorem repeated_axis {u : ShortLeg} (s : ShortLists u) (p : Fin 22)
    (hp : u p = 1) (hp2 : 2 ≤ shortOcc [1] u) (j : Fin 22)
    (hj : 2 ≤ shortOcc [u j] u) : u j ∈ ShortProof.rowAxis ∨ u j ∈ ShortProof.colAxis := by
  classical
  by_cases hr : u j ∈ ShortProof.rowAxis
  · exact Or.inl hr
  by_cases hc : u j ∈ ShortProof.colAxis
  · exact Or.inr hc
  have hsmall := ((s u (Reframe.refl _)).1 j).2
  have rep := (profile_multiplicity s j).2 hj
  have ck := ShortProof.pair_checked ⟨u j,hsmall⟩ rep hr hc
  have cap := moved_profile_cap s (ShortProof.pair (u j)) (by change 480 < 496; decide) ck.1 ck.2.1 (by change (Reduction.row 480).basis ≠ []; decide) p
    (hp ▸ ck.2.2.1)
  change shortOcc (Reduction.moved (ShortProof.pair (u j))) u + 1 ≤ 4 at cap
  have hn : 1 ≠ u j := by intro he; apply hr; rw [← he]; decide
  have add := shortOcc_insert u 1 [u j] (by simpa using hn)
  have mono := shortOcc_mono u (S := [1,u j]) (T := Reduction.moved (ShortProof.pair (u j)))
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact ck.2.2.1
        · exact ck.2.2.2)
  exact False.elim (by omega)

private theorem no_opposite {u : ShortLeg} (s : ShortLists u) (p : Fin 22)
    (hp : u p = 1) (hp2 : 2 ≤ shortOcc [1] u) (i j : Fin 22)
    (hi : 2 ≤ shortOcc [u i] u) (hj : 2 ≤ shortOcc [u j] u)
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
    (by change (Reduction.row 411).basis ≠ []; decide) p (hp ▸ ck.2.2.1)
  change shortOcc (Reduction.moved (ShortProof.opposite (u i) (u j))) u + 1 ≤ 6 at cap
  have first : 1 ∉ [u i,u j] := by simp; omega
  have add1 := shortOcc_insert u 1 [u i,u j] first
  have add2 := shortOcc_insert u (u i) [u j] (by simpa using ne)
  have mono := shortOcc_mono u (S := [1,u i,u j])
    (T := Reduction.moved (ShortProof.opposite (u i) (u j)))
    (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ck.2.2.1
        · exact ck.2.2.2.1
        · exact ck.2.2.2.2)
  omega

private theorem row_short_cap {u : ShortLeg} (s : ShortLists u) (p : Fin 22)
    (hp : u p = 1) : shortOcc ShortProof.rowAxis u ≤ 6 := by
  have cap := (s u (Reframe.refl _)).2 p ⟨410,[1,2,4],15,7⟩
    (List.mem_of_getElem? (i:=410) rfl) (by decide)
  change occupancy ShortProof.rowAxis (duplicate u p) ≤ 7 at cap
  have eq := duplicate_occ ShortProof.rowAxis u p
  rw [hp, ite_eq_left (by decide)] at eq
  omega

private theorem col_short_cap {u : ShortLeg} (s : ShortLists u) (p : Fin 22)
    (hp : u p = 1) : shortOcc ShortProof.colAxis u ≤ 6 := by
  let z : ShortLeg := fun i => reflect (u i)
  have sz := short_profile_reframe s (Reframe.transpose u)
  have hz : z p = 1 := by change reflect (u p) = 1; rw [hp]; rfl
  have cap := row_short_cap sz p hz
  change shortOcc ShortProof.rowAxis z ≤ 6 at cap
  have ck : ∀ x : Fin 512, x.val ∈ ShortProof.colAxis ↔ reflect x.val ∈ ShortProof.rowAxis := by
    decide +kernel
  have eq : shortOcc ShortProof.colAxis u = shortOcc ShortProof.rowAxis z := by
    unfold shortOcc
    congr 2
    funext i
    simp only [z, ck ⟨u i,((s u (Reframe.refl _)).1 i).2⟩]
  omega

/-- Once one doubled word is normalized to 1, all doubled words lie on a
single common axis, which contains at most six slots. -/
theorem profile_common_axis {u : ShortLeg} (s : ShortLists u) (p : Fin 22)
    (hp : u p = 1) (hp2 : 2 ≤ shortOcc [1] u) :
    ∃ A : List Nat, shortOcc A u ≤ 6 ∧
      ∀ i, 2 ≤ shortOcc [u i] u → u i ∈ A := by
  classical
  by_cases all : ∀ i, 2 ≤ shortOcc [u i] u → u i ∈ ShortProof.rowAxis
  · exact ⟨ShortProof.rowAxis,row_short_cap s p hp,all⟩
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp all
    have doubled : 2 ≤ shortOcc [u j] u := Classical.byContradiction (fun hn => hj (fun h => False.elim (hn h)))
    have nr : u j ∉ ShortProof.rowAxis := fun h => hj (fun _ => h)
    have cj := (repeated_axis s p hp hp2 j doubled).resolve_left nr
    refine ⟨ShortProof.colAxis,col_short_cap s p hp,?_⟩
    intro i hi
    by_cases ci : u i ∈ ShortProof.colAxis
    · exact ci
    have ri := (repeated_axis s p hp hp2 i hi).resolve_right ci
    have bi : 1 < u i := by
      have pos := ((s u (Reframe.refl _)).1 i).1
      have ne : u i ≠ 1 := by intro he; apply ci; rw [he]; decide
      omega
    have bj : 1 < u j := by
      have pos := ((s u (Reframe.refl _)).1 j).1
      have ne : u j ≠ 1 := by intro he; apply nr; rw [he]; decide
      omega
    exact False.elim (no_opposite s p hp hp2 i j hi doubled ri cj bi bj)


private theorem ofFn_range (u : ShortLeg) : List.ofFn u = (List.finRange 22).map u := by
  simp [List.finRange]

private theorem occurrence_count (u : ShortLeg) (x : Nat) :
    (List.ofFn u).count x = shortOcc [x] u := by
  rw [List.count_eq_length_filter,ofFn_range,List.filter_map,List.length_map]
  unfold shortOcc
  congr 2
  funext i
  by_cases he : u i = x <;> simp [he]

private theorem axis_excess {u : ShortLeg} (s : ShortLists u) (A : List Nat)
    (cap : shortOcc A u ≤ 6)
    (all : ∀ i, 2 ≤ shortOcc [u i] u → u i ∈ A) : repeats u ≤ 3 := by
  have bound : ∀ x, (List.ofFn u).count x ≤ 2 := by
    intro x
    by_cases hx : x ∈ List.ofFn u
    · obtain ⟨p,hp⟩ := List.mem_ofFn.mp hx
      rw [← hp, occurrence_count]
      exact (profile_multiplicity s p).1
    · rw [List.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have unique : ∀ x, (fun y => decide (y ∈ A)) x = false → (List.ofFn u).count x ≤ 1 := by
    intro x hx
    have hnot : x ∉ A := of_decide_eq_false hx
    by_cases hm : x ∈ List.ofFn u
    · obtain ⟨p,hp⟩ := List.mem_ofFn.mp hm
      have no : ¬ 2 ≤ shortOcc [u p] u := fun he => hnot (hp ▸ all p he)
      rw [← hp, occurrence_count]
      omega
    · rw [List.count_eq_zero.mpr hm]; exact Nat.zero_le _
  have count := ShortCountProof.list_bound (List.ofFn u) (fun x => decide (x ∈ A)) bound unique
  have filtereq : ((List.ofFn u).filter (fun x => decide (x ∈ A))).length = shortOcc A u := by
    rw [ofFn_range,List.filter_map,List.length_map]
    rfl
  rw [List.length_ofFn,filtereq] at count
  change 2*22 ≤ 2*(distinct u).length + shortOcc A u at count
  unfold repeats
  omega

private theorem singleton_map (u : ShortLeg) (f : Nat → Nat) (x : Nat) :
    shortOcc [x] u ≤ shortOcc [f x] (fun i => f (u i)) := by
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 22))
  intro i hi
  have he : u i = x := by simpa using of_decide_eq_true (List.mem_filter.mp hi).2
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (by simp [he])⟩

/-- The original-table list profile alone permits at most three excess labels
    at length 22; no identity or gate-budget hypothesis is required here. -/
theorem short_profile_excess {u : ShortLeg} (s : ShortLists u) : repeats u ≤ 3 := by
  classical
  by_cases repeated : ∃ p, 2 ≤ shortOcc [u p] u
  · obtain ⟨p,hp2⟩ := repeated
    have hp := (s u (Reframe.refl _)).1 p
    let z : ShortLeg := fun i => PointProof.action (u p) (u i)
    have frame := PointProof.action_frame (u p) hp.1 hp.2 u
    have sz : ShortLists z := short_profile_reframe s frame
    have rep := (profile_multiplicity s p).2 hp2
    have one : z p = 1 := ((PointProof.entry_good (u p) hp.1 hp.2).2.2.2).trans rep
    have count := singleton_map u (PointProof.action (u p)) (u p)
    have image : PointProof.action (u p) (u p) = 1 := one
    rw [image] at count
    change shortOcc [u p] u ≤ shortOcc [1] z at count
    obtain ⟨A,cap,inside⟩ := profile_common_axis (u:=z) sz p one (by omega)
    have excess := axis_excess (u:=z) sz A cap inside
    exact Nat.le_trans (ShortCountProof.repeats_map u (PointProof.action (u p))) excess
  · apply axis_excess s [] (by change ((List.finRange 22).filter (fun _ => false)).length ≤ 6; decide)
    intro i hi
    exact False.elim (repeated ⟨i,hi⟩)

/-- Active 22-term identities have at most three excess occurrences, using
    exactly the original RR Inputs. -/
theorem short_excess (h : Inputs) {u : ShortLeg} (a : ActiveLeg u) : repeats u ≤ 3 :=
  short_profile_excess (short_lists h a)

end Mission53.RR
#print axioms Mission53.RR.short_profile_excess
#print axioms Mission53.RR.short_excess
