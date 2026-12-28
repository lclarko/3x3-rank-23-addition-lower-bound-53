import Mission53.CoreResult
import Mission53.GridCases
import Mission53.Orbit305
/-! The four coverage inclusions. The first two cases and the short case use
actual tapes on ordinary coordinate grids. No circuit is required in the high case. -/
namespace Mission53.RR.Grid
open AddLB Single Triple

def HighStart (u : Leg) : Prop :=
  OriginalLists u ∧ ¬ Tripled u ∧ 6 ≤ Marked.count u ∧
  ∀ z, Reframe u z → ¬ Orbit.Excluded z

theorem prepare_high {u : Leg} (a : OriginalLists u) (d : 6 ≤ repeats u) :
    HighStart u := by
  obtain ⟨no,marks⟩ := high_start a d
  exact ⟨a,no,marks,fun _ r => Orbit.omitted (Triple.profile_reframe a r)⟩

/-- The only finite-generation premise in the grid version. -/
structure Exhaustive : Prop where
  ordinary : ∀ (u : Leg) (S : List Nat), OrdinaryStart u S →
    ∃ x, (InPacket Compact.Short x ∨ InPacket Compact.Extras x) ∧ Matches u x
  triple : ∀ (u : Leg) (S : List Nat), TripleStart u S →
    ∃ x, InPacket Compact.Triples x ∧ Matches u x
  high : ∀ u : Leg, HighStart u →
    (∃ x, High x ∧ Matches u x) ∨
    (∃ z, Reframe u z ∧ (words z).Perm Four.exceptionWords)
  short : ∀ (u : ShortLeg) (S : List Nat), ShortStart u S →
    ∃ x, Shorter x ∧ Matches22 u x

theorem suffices_for_lists (finite : Exhaustive) : Single.Exhaustive := by
  apply widen (fun _ s => short_profile_excess s)
  constructor
  · intro u s g
    by_cases t : Tripled u
    · obtain ⟨S,start⟩ := triple_start s g t
      obtain ⟨x,p,m⟩ := finite.triple u S start
      exact ⟨x,Or.inr (Or.inl p),m⟩
    · obtain ⟨S,start⟩ := ordinary_start s g t
      obtain ⟨x,p,m⟩ := finite.ordinary u S start
      exact ⟨x,p.imp_right Or.inr,m⟩
  · exact fun u a d => finite.high u (prepare_high a d)
  · intro u s g
    obtain ⟨S,start⟩ := short_start s g
    exact finite.short u S start

theorem interval (numerical : Reduction.Used) (finite : Exhaustive) :
    (∀ c, Attains c → 53 ≤ c) ∧ Attains 55 ∧ (∃ c, Optimal c ∧ 53 ≤ c ∧ c ≤ 55) :=
  Mission53.interval numerical (suffices_for_lists finite)

theorem stage_bounds (numerical : Reduction.Used) (finite : Exhaustive) (a : BilinAlgZ) :
    13 ≤ a.PA.length ∧ 13 ≤ a.PB.length ∧ 27 ≤ a.PC.length :=
  Mission53.stage_bounds numerical (suffices_for_lists finite) a

theorem rigidity (numerical : Reduction.Used) (finite : Exhaustive)
    (a : BilinAlgZ) (h : a.additions ≤ 53) :
    a.PA.length = 13 ∧ a.PB.length = 13 ∧ a.PC.length = 27 ∧
    (∀ i, Live (binary a.u) (binary a.v) (binary a.w) i) ∧
    Single.At13 (binary a.u) ∧ Single.At13 (binary a.v) ∧ Single.At13 (binary a.w) :=
  Mission53.equality numerical (suffices_for_lists finite) a h

end Mission53.RR.Grid
#check Mission53.RR.Grid.interval
#print axioms Mission53.RR.Grid.suffices_for_lists
#print axioms Mission53.RR.Grid.interval
#print axioms Mission53.RR.Grid.stage_bounds
#print axioms Mission53.RR.Grid.rigidity
#print axioms Mission53.upper55
