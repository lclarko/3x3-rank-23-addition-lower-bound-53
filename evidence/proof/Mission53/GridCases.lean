module
public import Mission53.GridBank
public import Mission53.MarkCounts
/-!
Replace a quantified circuit by its actual successful tape after moving
to a grid. Branch labels and bounds use the number of marked values.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB Triple

theorem two_occurrences {n : Nat} (u : Fin n → Nat) (i j : Fin n)
    (ne : i ≠ j) (same : u i = u j) : 2 ≤ (List.ofFn u).count (u i) := by
  have h : [i,j].Nodup := by simp [ne]
  have subset : [i,j] ⊆ (List.finRange n).filter (fun k => u k == u i) := by
    intro k hk
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · simp
    · have eq := List.mem_singleton.mp hk
      simp [eq,same]
  have eq : List.ofFn u = (List.finRange n).map u := by simp [List.finRange,Function.comp_def]
  rw [List.count_eq_length_filter,eq,List.filter_map,List.length_map]
  exact h.length_le_of_subset subset

/-- A budgeted branch includes the full list and the actual canonical path.
The budget on helpers is upper, with no requirement to spend every gate. -/
structure Branch {n : Nat} (u : Fin n → Nat) (g lo hi off : Nat) (S : List Nat) : Prop where
  grid : Standard u
  path : Tape u g S
  lower : lo ≤ Marked.count u
  upper : Marked.count u ≤ hi
  minTap : 6 ≤ taps u
  spend : helpers u S + off ≤ Marked.count u + taps u
  maxHelpers : helpers u S ≤ 3

def OrdinaryStart (u : Leg) (S : List Nat) : Prop :=
  OriginalLists u ∧ ¬ Tripled u ∧ Branch u 12 2 5 11 S

def TripleStart (u : Leg) (S : List Nat) : Prop :=
  OriginalLists u ∧ Tripled u ∧ 7 ≤ taps u ∧ helpers u S ≤ 2 ∧ Branch u 12 1 3 10 S

def ShortStart (u : ShortLeg) (S : List Nat) : Prop :=
  ShortLists u ∧ Branch u 13 1 3 9 S

theorem ordinary_start {u : Leg} (s : Small u) (g : Standard u)
    (t : ¬ Tripled u) : ∃ S, OrdinaryStart u S := by
  obtain ⟨a,lo,hi,m,sc⟩ := s
  obtain ⟨S,path⟩ := actual_tape sc
  have pay := budget path
  have marks := Marked.ordinary t
  have := taps_upper u
  exact ⟨S,a,t,g,path,by omega,by omega,by omega,by omega,by omega⟩

theorem triple_start {u : Leg} (s : Small u) (g : Standard u)
    (t : Tripled u) : ∃ S, TripleStart u S := by
  obtain ⟨a,lo,_,m,sc⟩ := s
  obtain ⟨S,path⟩ := actual_tape sc
  have pay := budget path
  have marks := Marked.tripled a t
  have hi := triple_excess a t
  have := taps_upper u
  exact ⟨S,a,t,by omega,by omega,g,path,by omega,by omega,by omega,by omega,by omega⟩

theorem short_start {u : ShortLeg} (s : Fewer u) (g : Standard u) :
    ∃ S, ShortStart u S := by
  obtain ⟨a,⟨i,j,ne,eq⟩,m,sc⟩ := s
  obtain ⟨S,path⟩ := actual_tape sc
  have pay := budget path
  have marks := Marked.short a
  have hi := short_profile_excess a
  have lo := Marked.positive (u:=u) i (two_occurrences u i j ne eq)
  have := taps_upper u
  exact ⟨S,a,g,path,lo,by omega,by omega,by omega,by omega⟩

theorem high_start {u : Leg} (a : OriginalLists u) (d : 6 ≤ repeats u) :
    ¬ Tripled u ∧ 6 ≤ Marked.count u := by
  have no : ¬ Tripled u := fun t => by have := triple_excess a t;omega
  exact ⟨no,(Marked.ordinary no).symm ▸ d⟩

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.ordinary_start
#print axioms Mission53.RR.Grid.triple_start
#print axioms Mission53.RR.Grid.short_start
#print axioms Mission53.RR.Grid.high_start
