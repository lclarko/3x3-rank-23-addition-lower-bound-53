module
public import Mission53.Compact.Extras0000
/-! An explicit checked set of terminal one-sided obstructions. -/
@[expose] public section
namespace Mission53.Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 40000000
def Extras : List (List Nat) := [Extras0000]
theorem Extras_ok : Checked Extras := by
  simp only [Checked, Extras, List.all_cons, List.all_nil, Extras0000_ok]
  <;> rfl

theorem Extras_len : Extras.flatten.length = 107 := by
  simp only [Extras, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    Extras0000_len]

end Mission53.Compact
