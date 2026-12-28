module
public import Mission53.GridSchedule
public import Mission53.ListReduction
/-!
Restrict the two circuit-census obligations to the eight grids and the
minimum tuple of marked words. The high-multiplicity obligation is unchanged.
This proof acts on mask lists alone, even if they admit no tensor completion.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB Reduction Single

def Small (u : Leg) : Prop :=
  OriginalLists u ∧ 2 ≤ repeats u ∧ repeats u ≤ 5 ∧
    11 ≤ repeats u + taps u ∧ Scheduled u 12

def Fewer (u : ShortLeg) : Prop :=
  ShortLists u ∧ (∃ i j, i ≠ j ∧ u i = u j) ∧
    9 ≤ repeats u + taps u ∧ Scheduled u 13

theorem tap_necessary {n k : Nat} {u : Fin n → Nat} (s : Scheduled u k) :
    n ≤ repeats u + taps u + k := by
  obtain ⟨P,hp,le⟩ := restore s
  have h := cost_wire hp
  omega

theorem small_move (u : Leg) (ok : Small u) (e : Move) (he : e ∈ actions) :
    Small (movedLeg e u) := by
  obtain ⟨profile,d,e5,_,s⟩ := ok
  have p : OriginalLists (movedLeg e u) := fun z f => profile z (.trans (acting he u) f)
  have pos := (p _ (.refl _)).1
  have moved := reschedule he (fun i => Nat.ne_of_gt (pos i).1) s
  have eq := move_excess u (fun i => ((profile _ (.refl _)).1 i).2) he
  have cost := tap_necessary moved
  exact ⟨p,by omega,by omega,by omega,moved⟩

theorem fewer_move (u : ShortLeg) (ok : Fewer u) (e : Move) (he : e ∈ actions) :
    Fewer (movedLeg e u) := by
  obtain ⟨profile,⟨i,j,ne,eq⟩,_,s⟩ := ok
  have p : ShortLists (movedLeg e u) := fun z f => profile z (.trans (acting he u) f)
  have pos := (p _ (.refl _)).1
  have moved := reschedule he (fun i => Nat.ne_of_gt (pos i).1) s
  have cost := tap_necessary moved
  exact ⟨p,⟨i,j,ne,congrArg (turn e) eq⟩,by omega,moved⟩

theorem ordinary_representative {u : Leg} (ok : Small u) :
    ∃ z, Small z ∧ Reframe u z ∧ Standard z := by
  have h := ok.1 u (.refl _)
  exact representative Small small_move u ok (fun i => (h.1 i).2)
    (by obtain ⟨_,_,d,t,_⟩ := ok; omega)

def ShortCeiling := ∀ u : ShortLeg, ShortLists u → repeats u ≤ 3

theorem fewer_representative (short : ShortCeiling) {u : ShortLeg} (ok : Fewer u) :
    ∃ z, Fewer z ∧ Reframe u z ∧ Standard z := by
  have h := ok.1 u (.refl _)
  have d := short u ok.1
  exact representative Fewer fewer_move u ok (fun i => (h.1 i).2)
    (by obtain ⟨_,_,t,_⟩ := ok;omega)

structure Representatives (ordinary high : Leg → Prop) (short : ShortLeg → Prop) : Prop where
  small : ∀ u, Small u → Standard u → ∃ x, ordinary x ∧ Matches u x
  many : ∀ u : Leg, OriginalLists u → 6 ≤ repeats u →
    (∃ x, high x ∧ Matches u x) ∨ (∃ z, Reframe u z ∧ (words z).Perm Four.exceptionWords)
  fewer : ∀ u, Fewer u → Standard u → ∃ x, short x ∧ Matches22 u x

theorem widen {ordinary high : Leg → Prop} {short : ShortLeg → Prop} (ceiling : ShortCeiling)
    (cover : Representatives ordinary high short) : Lists ordinary high short := by
  constructor
  · intro u adm lb ub ord s
    obtain ⟨z,q,r,ns⟩ := ordinary_representative (u:=u) ⟨adm,lb,ub,ord,s⟩
    obtain ⟨x,c,w,f,p⟩ := cover.small z q ns
    exact ⟨x,c,w,.trans r f,p⟩
  · exact cover.many
  · intro u adm rep ord s
    obtain ⟨z,q,r,ns⟩ := fewer_representative ceiling (u:=u) ⟨adm,rep,ord,s⟩
    obtain ⟨x,c,w,f,p⟩ := cover.fewer z q ns
    exact ⟨x,c,w,.trans r f,p⟩

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.ordinary_representative
#print axioms Mission53.RR.Grid.widen
