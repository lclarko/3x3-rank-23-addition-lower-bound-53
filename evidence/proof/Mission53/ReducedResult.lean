import Mission53.Near
import Mission53.QResult
/-!
The reduced proof uses 167 direct restricted-product statements. Neither 303
nor 321 is cited. All four finite list coverage obligations remain external.
-/
namespace Mission53.RR.Reduced
open AddLB

theorem interval (numerical : Q321.Used167) (finite : Grid.Exhaustive) :
    (∀ c, Attains c → 53 ≤ c) ∧ Attains 55 ∧ (∃ c, Optimal c ∧ 53 ≤ c ∧ c ≤ 55) :=
  Single.interval (Q321.input167 numerical) (Grid.suffices_for_lists finite)

theorem weighted (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (a : BilinAlgZ) : 53 ≤ a.additions :=
  Single.weighted (Q321.input167 numerical) (Grid.suffices_for_lists finite) a

theorem active_side (numerical : Q321.Used167) (finite : Grid.Exhaustive) :
    ActiveSideBound := Single.per_leg (Q321.input167 numerical) (Grid.suffices_for_lists finite)

theorem shorter_side (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (u : ShortLeg) (h : ActiveLeg u) :
    LGe 9 (fun x => ∃ t, u t = x) 14 :=
  Single.per_leg22 (Q321.input167 numerical) (Grid.suffices_for_lists finite) u h

theorem sharp (numerical : Q321.Used167) (finite : Grid.Exhaustive) :
    ActiveLeg (binary Upper.v) ∧ Single.At13 (binary Upper.v) :=
  Single.sharp (Q321.input167 numerical) (Grid.suffices_for_lists finite)

theorem dead (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (a : BilinAlgZ) {t : Fin 23}
    (h : ¬ Live (binary a.u) (binary a.v) (binary a.w) t) : 55 ≤ a.additions :=
  inactive_ge55 (Q321.input167 numerical) (active_side numerical finite)
    (Single.repeated (Q321.input167 numerical) (Grid.suffices_for_lists finite) Single.shorter_ok) a h

theorem stage_bounds (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (a : BilinAlgZ) : 13 ≤ a.PA.length ∧ 13 ≤ a.PB.length ∧ 27 ≤ a.PC.length :=
  Single.stages (Q321.input167 numerical) (Grid.suffices_for_lists finite) a

theorem equality (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (a : BilinAlgZ) (h : a.additions ≤ 53) :
    a.PA.length = 13 ∧ a.PB.length = 13 ∧ a.PC.length = 27 ∧
    (∀ i, Live (binary a.u) (binary a.v) (binary a.w) i) ∧
    Single.At13 (binary a.u) ∧ Single.At13 (binary a.v) ∧ Single.At13 (binary a.w) :=
  Single.rigidity (Q321.input167 numerical) (Grid.suffices_for_lists finite) a h

theorem at54 (numerical : Q321.Used167) (finite : Grid.Exhaustive)
    (a : BilinAlgZ) (h : a.additions = 54) : At54 a :=
  shape54 (Q321.input167 numerical) (Grid.suffices_for_lists finite) a h

end Mission53.RR.Reduced
#check Mission53.RR.Reduced.interval
#print axioms Mission53.RR.Q321.at321
#print axioms Mission53.RR.Q321.input167
#print axioms Mission53.RR.Reduced.interval
#print axioms Mission53.RR.Reduced.weighted
#print axioms Mission53.RR.Reduced.active_side
#print axioms Mission53.RR.Reduced.shorter_side
#print axioms Mission53.RR.Reduced.sharp
#print axioms Mission53.RR.Reduced.dead
#print axioms Mission53.RR.Reduced.stage_bounds
#print axioms Mission53.RR.Reduced.equality
#print axioms Mission53.upper55
#print axioms Mission53.RR.Reduced.at54
