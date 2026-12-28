import Mission53.CoverTable
import Mission53.ListResult
/-!
Small numerical interface. Each cited statement just forbids a shorter
restricted-input program on binary matrices. Neither a full-product rank
theorem nor rank-23 activity is assumed here. The finite list coverage
statement is the second argument. It has no companion constraints.
-/
namespace Mission53
open AddLB RR

theorem interval (numerical : Reduction.Used) (census : Single.Exhaustive) :
    (∀ c, Attains c → 53 ≤ c) ∧ Attains 55 ∧ (∃ c, Optimal c ∧ 53 ≤ c ∧ c ≤ 55) :=
  Single.interval (Reduction.original numerical) census

theorem weighted (numerical : Reduction.Used) (census : Single.Exhaustive)
    (a : BilinAlgZ) : 53 ≤ a.additions :=
  Single.weighted (Reduction.original numerical) census a

theorem active_side (numerical : Reduction.Used) (census : Single.Exhaustive) :
    ActiveSideBound := Single.per_leg (Reduction.original numerical) census

theorem shorter_side (numerical : Reduction.Used) (census : Single.Exhaustive)
    (u : ShortLeg) (h : ActiveLeg u) :
    LGe 9 (fun x => ∃ t, u t = x) 14 :=
  Single.per_leg22 (Reduction.original numerical) census u h

theorem sharp (numerical : Reduction.Used) (census : Single.Exhaustive) :
    ActiveLeg (binary Upper.v) ∧ Single.At13 (binary Upper.v) :=
  Single.sharp (Reduction.original numerical) census

theorem dead (numerical : Reduction.Used) (census : Single.Exhaustive)
    (a : BilinAlgZ) {t : Fin 23}
    (h : ¬ Live (binary a.u) (binary a.v) (binary a.w) t) : 55 ≤ a.additions :=
  inactive_ge55 (Reduction.original numerical) (active_side numerical census)
    (Single.repeated (Reduction.original numerical) census Single.shorter_ok) a h

theorem stage_bounds (numerical : Reduction.Used) (census : Single.Exhaustive)
    (a : BilinAlgZ) : 13 ≤ a.PA.length ∧ 13 ≤ a.PB.length ∧ 27 ≤ a.PC.length :=
  Single.stages (Reduction.original numerical) census a

theorem equality (numerical : Reduction.Used) (census : Single.Exhaustive)
    (a : BilinAlgZ) (h : a.additions ≤ 53) :
    a.PA.length = 13 ∧ a.PB.length = 13 ∧ a.PC.length = 27 ∧
    (∀ i, Live (binary a.u) (binary a.v) (binary a.w) i) ∧
    Single.At13 (binary a.u) ∧ Single.At13 (binary a.v) ∧ Single.At13 (binary a.w) :=
  Single.rigidity (Reduction.original numerical) census a h

end Mission53
#check Mission53.interval
#print axioms Mission53.RR.Reduction.original
#print axioms Mission53.Four.impossible
#print axioms Mission53.interval
#print axioms Mission53.weighted
#print axioms Mission53.active_side
#print axioms Mission53.shorter_side
#print axioms Mission53.sharp
#print axioms Mission53.dead
#print axioms Mission53.stage_bounds
#print axioms Mission53.equality
#print axioms Mission53.upper55
