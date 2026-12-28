import ProgramProof.Selectors
import Mission53.ReducedResult
/-!
The ordinary operational interval. Works is defined by direct evaluation
of integer circuits on arbitrary input matrices, with no equation for
the coefficients in its definition. The two external inputs are unchanged.
-/
namespace Mission53.Run
open RR

/-- The lower bound even allows arbitrary integer multipliers. It suffices
to check correctness on the 81 pairs of matrix units. -/
theorem weighted (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (s : Program) (legal : Legal s) (tests : UnitTests s) : 53 ≤ s.cost :=
  Reduced.weighted numerical finite (compile s legal ((basis_tests s).mpr tests))

theorem lower (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (s : Program) (signed : Ordinary s) (ok : Works s) : 53 ≤ s.cost :=
  weighted numerical finite s signed.toLegal ((basis_tests s).mp ok)

theorem no52 (numerical : Q321.Used167) (finite : Grid.Exhaustive) :
    ¬ ∃ s : Program, Ordinary s ∧ Works s ∧ s.cost ≤ 52 := by
  rintro ⟨s,w,h,small⟩
  have := lower numerical finite s w h
  omega

theorem stages (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (s : Program) (legal : Legal s) (ok : Works s) :
    13 ≤ s.PA.length ∧ 13 ≤ s.PB.length ∧ 27 ≤ s.PC.length :=
  Reduced.stage_bounds numerical finite (compile s legal ok)

theorem at53 (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (s : Program) (legal : Legal s) (ok : Works s) (h : s.cost ≤ 53) :
    s.PA.length = 13 ∧ s.PB.length = 13 ∧ s.PC.length = 27 ∧
    (∀ i, Live (binary s.U) (binary s.V) (binary s.W) i) ∧
    Single.At13 (binary s.U) ∧ Single.At13 (binary s.V) ∧ Single.At13 (binary s.W) :=
  Reduced.equality numerical finite (compile s legal ok) h

theorem at54 (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (s : Program) (legal : Legal s) (ok : Works s) (h : s.cost = 54) :
    At54 (compile s legal ok) :=
  Reduced.at54 numerical finite (compile s legal ok) h

theorem interval (numerical : Q321.Used167) (finite : Grid.Exhaustive) :
    (∀ s : Program, Ordinary s → Works s → 53 ≤ s.cost) ∧
    (Ordinary witness ∧ Works witness ∧ witness.cost = 55) ∧
    (∃ c, Minimum c ∧ 53 ≤ c ∧ c ≤ 55) := by
  obtain ⟨c, opt, bounds⟩ := (Reduced.interval numerical finite).2.2
  exact ⟨lower numerical finite, upper, c, (minimum_iff c).mpr opt, bounds⟩

end Mission53.Run
#check Mission53.Run.interval
#print axioms Mission53.Run.basis_tests
#print axioms Mission53.Run.correct_iff
#print axioms Mission53.Run.possible_iff
#print axioms Mission53.Run.minimum_iff
#print axioms Mission53.Run.upper
#print axioms Mission53.Run.weighted
#print axioms Mission53.Run.lower
#print axioms Mission53.Run.no52
#print axioms Mission53.Run.stages
#print axioms Mission53.Run.at53
#print axioms Mission53.Run.at54
#print axioms Mission53.Run.interval
#print axioms Mission53.upper55
