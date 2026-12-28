module
public import Mission53.Dead
public import Mission53.Duplicate
/-!
Finite coverage for the original numerical column. This variant allows
three occurrences of a rank-one word and separately handles 22 products.
-/
@[expose] public section
namespace Mission53.RR
open AddLB

def OriginalCaps (z : Leg) : Prop :=
  ∀ b ∈ rows, b.basis ≠ [] → occupancy (spanWords b.basis) z ≤ b.cap

def OriginalLists (u : Leg) : Prop :=
  ∀ z, Reframe u z →
    (∀ i, 0 < z i ∧ z i < 512) ∧ OriginalCaps z ∧ ¬ SixSix z

def ShortLists (u : ShortLeg) : Prop :=
  ∀ z, Reframe u z →
    (∀ i, 0 < z i ∧ z i < 512) ∧ ∀ i, OriginalCaps (duplicate z i)

def Matches22 (u target : ShortLeg) : Prop :=
  ∃ z, Reframe u z ∧ (words z).Perm (words target)

theorem original_lists (h : Inputs) {u : Leg} (hu : ActiveLeg u) :
    OriginalLists u := by
  intro z move
  have a := move.active hu
  obtain ⟨v,w,hd,hl⟩ := a
  exact ⟨fun i => ⟨Nat.pos_of_ne_zero (hl i).1,(hd.1 i).1⟩,
    active_cap h ⟨v,w,hd,hl⟩,bad_cross h hd⟩

theorem short_lists (h : Inputs) {u : ShortLeg} (hu : ActiveLeg u) :
    ShortLists u := by
  intro z move
  have a := move.active hu
  obtain ⟨v,w,hd,hl⟩ := a
  exact ⟨fun i => ⟨Nat.pos_of_ne_zero (hl i).1,(hd.1 i).1⟩,
    fun i => active_cap h (duplicate_active ⟨v,w,hd,hl⟩ i)⟩

end Mission53.RR
