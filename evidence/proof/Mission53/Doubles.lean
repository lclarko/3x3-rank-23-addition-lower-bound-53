module
public import Mission53.Compact.Doubles0000
/-! An explicit checked set of terminal one-sided obstructions. -/
@[expose] public section
namespace Mission53.Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 40000000
def Doubles : List (List Nat) := [Doubles0000]
theorem Doubles_ok : Checked Doubles := by
  simp only [Checked, Doubles, List.all_cons, List.all_nil, Doubles0000_ok]
  <;> rfl

theorem Doubles_len : Doubles.flatten.length = 92 := by
  simp only [Doubles, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    Doubles0000_len]

end Mission53.Compact
