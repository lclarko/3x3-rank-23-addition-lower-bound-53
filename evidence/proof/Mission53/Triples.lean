module
public import Mission53.Compact.Triples0000
public import Mission53.Compact.Triples0001
public import Mission53.Compact.Triples0002
/-! An explicit checked set of terminal one-sided obstructions. -/
@[expose] public section
namespace Mission53.Compact
set_option maxRecDepth 15000
set_option maxHeartbeats 40000000
def Triples : List (List Nat) := [Triples0000, Triples0001, Triples0002]
theorem Triples_ok : Checked Triples := by
  simp only [Checked, Triples, List.all_cons, List.all_nil, Triples0000_ok, Triples0001_ok, Triples0002_ok]
  <;> rfl

theorem Triples_len : Triples.flatten.length = 730 := by
  simp only [Triples, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    Triples0000_len, Triples0001_len, Triples0002_len]

end Mission53.Compact
