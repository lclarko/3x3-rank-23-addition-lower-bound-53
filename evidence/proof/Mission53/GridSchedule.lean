module
public import Mission53.GridCost
/-! The canonical bank predicate is equivalent to a circuit of the same budget.
Moving to another grid need not preserve priority. Recover a tape, move its
wires and reschedule from the beginning in the new coordinate frame.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB Reduction

private theorem known_val {P : SLP} {K : List Nat} (hk : ∀ w ∈ K, IsVal 9 P w)
    {x : Nat} (h : BankKnown K x) : IsVal 9 P x := by
  rcases h with unit|stored
  · obtain ⟨i,hi,rfl⟩ := (show ∃ j, j<9 ∧ x=2^j by simpa [Coordinate] using unit)
    exact isVal_input 9 P hi
  · exact hk _ stored

theorem restore_run {n : Nat} {u : Fin n → Nat} {W K steps : List Nat}
    (run : CanonicalRun u W K steps) (P : SLP) (wf : WF 9 P)
    (hk : ∀ w ∈ K, IsVal 9 P w) :
    ∃ Q : SLP, Computes 9 Q (fun x => ∃ i,u i=x) ∧ Q.length=P.length+steps.length := by
  induction run generalizing P with
  | done present =>
    refine ⟨P,⟨wf,?_⟩,rfl⟩
    rintro w ⟨i,rfl⟩
    exact known_val hk (present i)
  | @step K w tail _ move _ ih =>
    obtain ⟨a,b,ha,hb,eq⟩ := move.1.2.2.2
    obtain ⟨s,hs,va⟩ := known_val hk ha
    obtain ⟨t,ht,vb⟩ := known_val hk hb
    let R := (s,t)::P
    have wf' : WF 9 R := ⟨hs,ht,wf⟩
    have built : ∀ z ∈ w::K, IsVal 9 R z := by
      intro z hz
      rcases List.mem_cons.mp hz with he|h
      · refine ⟨9+P.length,by simp only [R,List.length_cons];omega,?_⟩
        unfold R
        rw [val_head,va,vb,eq,he]
      · obtain ⟨j,hj,hv⟩ := hk _ h
        refine ⟨j,by simp only [R,List.length_cons];omega,?_⟩
        exact (val_cons_lt _ _ _ _ hj).trans hv
    obtain ⟨Q,good,len⟩ := ih R wf' built
    refine ⟨Q,good,?_⟩
    simp only [R,List.length_cons] at len ⊢
    omega

theorem restore {n k : Nat} {u : Fin n → Nat} (s : Scheduled u k) :
    ∃ P : SLP, Computes 9 P (fun x => ∃ i,u i=x) ∧ P.length ≤ k := by
  obtain ⟨_,_,_,_,_,_,le,run⟩ := s
  obtain ⟨P,hp,len⟩ := restore_run run [] True.intro (by simp)
  refine ⟨P,hp,?_⟩
  simp only [List.length_nil,Nat.zero_add] at len
  omega

theorem exact_schedule {n k : Nat} {u : Fin n → Nat} (nz : ∀ i,u i≠0) :
    Scheduled u k ↔ ∃ P : SLP, Computes 9 P (fun x => ∃ i,u i=x) ∧ P.length ≤ k := by
  refine ⟨restore,?_⟩
  rintro ⟨P,hp,len⟩
  exact schedule_of_computes nz hp len

theorem reschedule {n k : Nat} {u : Fin n → Nat} {e : Move}
    (h : e ∈ actions) (nz : ∀ i,movedLeg e u i≠0)
    (s : Scheduled u k) : Scheduled (movedLeg e u) k := by
  obtain ⟨P,hp,len⟩ := restore s
  apply schedule_of_computes nz (move_computes h hp)
  simpa only [rename,List.length_map] using len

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

private theorem mem {n : Nat} {u : Fin n → Nat} {w : Nat} :
    w ∈ distinct u ↔ ∃ i, u i=w := by
  simp only [distinct,List.mem_eraseDups,List.mem_ofFn]

private theorem dist_le {n : Nat} (u v : Fin n → Nat)
    (f : Nat → Nat) (he : ∀ i, u i=f (v i)) :
    (distinct u).length ≤ (distinct v).length := by
  have sub : distinct u ⊆ (distinct v).map f := by
    intro x hx
    obtain ⟨i,rfl⟩ := mem.mp hx
    exact List.mem_map.mpr ⟨v i,mem.mpr ⟨i,rfl⟩,(he i).symm⟩
  have hn : (distinct u).Nodup := nodup _
  simpa only [List.length_map] using hn.length_le_of_subset sub

theorem move_excess {n : Nat} (u : Fin n → Nat) (lo : ∀ i,u i<512)
    {e : Move} (h : e ∈ actions) : repeats (movedLeg e u) = repeats u := by
  obtain ⟨l,r⟩ := acts h
  have a := dist_le (movedLeg e u) u (turn e) (fun _ => rfl)
  have b := dist_le u (movedLeg e u) (undo e) (fun i => (undo_turn e l r (lo i)).symm)
  rw [repeats,repeats,Nat.le_antisymm a b]

/-- Minimize the triple marker followed by the increasing marked tuple.
A missing early doubled mask contributes a one in the more significant bit.
For eligible lists marks have multiplicity at most three with at most one triple. -/
def key {n : Nat} (u : Fin n → Nat) : Nat :=
  let L := words u
  let triple := ((List.range 512).filter (fun x => decide (3 ≤ L.count x))).headD 0
  let missing := (List.range 512).foldl (fun z x => 2*z + (if 2 ≤ L.count x then 0 else 1)) 0
  triple * 2^512 + missing

def Standard {n : Nat} (u : Fin n → Nat) : Prop :=
  tapMask u ∈ grids ∧ ∀ e ∈ actions, tapMask (movedLeg e u) = tapMask u →
    key u ≤ key (movedLeg e u)

/-- Minimize inside the stabilizer of the tap mask. The argument does not
assume that priority comparisons of numeric wire labels commute with a move. -/
private theorem minimize {n : Nat} (P : (Fin n → Nat) → Prop)
    (closed : ∀ u, P u → ∀ e ∈ actions, P (movedLeg e u))
    (u : Fin n → Nat) (hu : P u) (grid : tapMask u ∈ grids) :
    ∃ z, P z ∧ Reframe u z ∧ Standard z := by
  classical
  by_cases good : Standard u
  · exact ⟨u,hu,.refl _,good⟩
  have smaller : ∃ e ∈ actions, tapMask (movedLeg e u) = tapMask u ∧
      key (movedLeg e u) < key u := by
    apply Classical.byContradiction
    intro none
    apply good
    refine ⟨grid,?_⟩
    intro e he same
    exact Nat.le_of_not_gt (fun h => none ⟨e,he,same,h⟩)
  obtain ⟨e,he,same,lt⟩ := smaller
  obtain ⟨z,hz,r,ok⟩ := minimize P closed (movedLeg e u) (closed u hu e he) (by rw [same];exact grid)
  exact ⟨z,hz,.trans (acting he u) r,ok⟩
termination_by key u

theorem representative {n : Nat} (P : (Fin n → Nat) → Prop)
    (closed : ∀ u, P u → ∀ e ∈ actions, P (movedLeg e u))
    (u : Fin n → Nat) (hu : P u) (lo : ∀ i, u i < 512) (ht : 6 ≤ taps u) :
    ∃ z, P z ∧ Reframe u z ∧ Standard z := by
  obtain ⟨e,he,hm⟩ := send_to_grid u lo ht
  obtain ⟨z,hz,r,ok⟩ := minimize P closed (movedLeg e u) (closed _ hu _ he) hm
  exact ⟨z,hz,.trans (acting he u) r,ok⟩

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.exact_schedule
#print axioms Mission53.RR.Grid.representative
