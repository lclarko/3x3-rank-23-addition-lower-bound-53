import Mission53.GridResult
/-!
Consequences for a possible 54. The two minimum legs are attached to
the actual stage counts. The third binary minimum could still be 13.
-/
namespace Mission53.RR
open AddLB Single

def Within14 (u : Leg) : Prop :=
  ∃ P : SLP, Computes 9 P (fun x => ∃ t,u t=x) ∧ P.length ≤ 14

def At54 (a : BilinAlgZ) : Prop :=
  (∀ i, Live (binary a.u) (binary a.v) (binary a.w) i) ∧
  ((a.PA.length = 14 ∧ a.PB.length = 13 ∧ a.PC.length = 27 ∧
    Within14 (binary a.u) ∧ At13 (binary a.v) ∧ At13 (binary a.w)) ∨
   (a.PA.length = 13 ∧ a.PB.length = 14 ∧ a.PC.length = 27 ∧
    At13 (binary a.u) ∧ Within14 (binary a.v) ∧ At13 (binary a.w)) ∨
   (a.PA.length = 13 ∧ a.PB.length = 13 ∧ a.PC.length = 28 ∧
    At13 (binary a.u) ∧ At13 (binary a.v) ∧ Within14 (binary a.w)))

theorem shape54 (ranks : Inputs) (lists : Single.Exhaustive)
    (a : BilinAlgZ) (h : a.additions = 54) : At54 a := by
  have live := active_below55 ranks lists a (by omega)
  have side := per_leg ranks lists
  have limits := stages ranks lists a
  obtain ⟨B,ea,eb,ec,la,lb,lc⟩ := stage_reduction a live
  have l : ∀ i,Live B.u B.v B.w i := by rwa [ea,eb,ec]
  have l' : ∀ i,Live B.v B.w B.u i := fun i => live_cycle.mp (l i)
  have l'' : ∀ i,Live B.w B.u B.v i := fun i => live_cycle.mp (l' i)
  have sa := side _ _ _ B.decomp l
  have sb := side _ _ _ (isDecomp_cyc B.decomp) l'
  have sc := side _ _ _ (isDecomp_cyc (isDecomp_cyc B.decomp)) l''
  obtain ⟨Q,hq,len⟩ := pc_transpose B (fun i => (l i).2.2)
  have A := sa _ B.hA
  have D := sb _ B.hB
  have E := sc _ hq
  unfold BilinAlgZ.additions at h
  refine ⟨live,?_⟩
  rw [← ea,← eb,← ec]
  by_cases extra : a.PA.length = 14
  · exact Or.inl ⟨extra,by omega,by omega,⟨B.PA,B.hA,by omega⟩,
      ⟨sb,B.PB,B.hB,by omega⟩,⟨sc,Q,hq,by omega⟩⟩
  by_cases next : a.PB.length = 14
  · exact Or.inr (Or.inl ⟨by omega,next,by omega,⟨sa,B.PA,B.hA,by omega⟩,
      ⟨B.PB,B.hB,by omega⟩,⟨sc,Q,hq,by omega⟩⟩)
  exact Or.inr (Or.inr ⟨by omega,by omega,by omega,⟨sa,B.PA,B.hA,by omega⟩,
    ⟨sb,B.PB,B.hB,by omega⟩,⟨Q,hq,by omega⟩⟩)

end Mission53.RR
#print axioms Mission53.RR.shape54
