module
public import Mission53.OldDomain
/-! Drop the inert last field of the packed 22-slot witness layout. -/
@[expose] public section
namespace Mission53.RR
open AddLB

def first22 (u : Leg) : ShortLeg := fun i => u ⟨i.val,by have := i.isLt; omega⟩

theorem image_nonempty (M : Nat) : 1 ≤ (smallImages M).length := by
  have h : applySmall M 0 ∈ smallImages M :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨0,List.mem_range.mpr (by decide),rfl⟩)
  exact List.length_pos_of_mem h

theorem restrict_strict (u : Leg) (h : Strict u) : Strict (first22 u) := by
  obtain ⟨B,hf,lt⟩ := h
  refine ⟨B,hf,?_⟩
  have agree : ∀ i, i < 22 → ofFin (first22 u) i = ofFin u i := by
    intro i hi
    rw [ofFin_lt _ hi,ofFin_lt u (by omega)]
    rfl
  rw [bound_eq _ agree]
  have enough : loadBound B (ofFin u) 22 ≤ loadBound B (ofFin u) 23 := by
    unfold loadBound
    conv => rhs; rw [imageProduct]
    exact Nat.le_mul_of_pos_right _ (image_nonempty _)
  exact Nat.lt_of_le_of_lt enough lt

def In22 (packet : List (List Nat)) (x : ShortLeg) : Prop :=
  ∃ z ∈ packet.flatten, first22 (payload z) = x

theorem checked22 {packet : List (List Nat)} (ok : Checked packet) (x : ShortLeg)
    (found : In22 packet x) : Strict x := by
  obtain ⟨z,hz,rfl⟩ := found
  exact restrict_strict _ (packed_strict ok ⟨z,hz,rfl⟩)

end Mission53.RR
#print axioms Mission53.RR.checked22
