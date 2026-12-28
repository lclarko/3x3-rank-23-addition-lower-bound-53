module
public import Mission53.CoverFrame
/-! Explicit grid choices. No nonpermutation basis change is used for cost. -/
@[expose] public section
namespace Mission53.RR.Grid
open Reduction AddLB
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

def actions : List Move := [
  ⟨0,76,76,false⟩,
  ⟨0,76,76,true⟩,
  ⟨0,76,32,false⟩,
  ⟨0,76,32,true⟩,
  ⟨0,76,72,false⟩,
  ⟨0,76,72,true⟩,
  ⟨0,76,24,false⟩,
  ⟨0,76,24,true⟩,
  ⟨0,76,8,false⟩,
  ⟨0,76,8,true⟩,
  ⟨0,76,0,false⟩,
  ⟨0,76,0,true⟩,
  ⟨0,32,76,false⟩,
  ⟨0,32,76,true⟩,
  ⟨0,32,32,false⟩,
  ⟨0,32,32,true⟩,
  ⟨0,32,72,false⟩,
  ⟨0,32,72,true⟩,
  ⟨0,32,24,false⟩,
  ⟨0,32,24,true⟩,
  ⟨0,32,8,false⟩,
  ⟨0,32,8,true⟩,
  ⟨0,32,0,false⟩,
  ⟨0,32,0,true⟩,
  ⟨0,72,76,false⟩,
  ⟨0,72,76,true⟩,
  ⟨0,72,32,false⟩,
  ⟨0,72,32,true⟩,
  ⟨0,72,72,false⟩,
  ⟨0,72,72,true⟩,
  ⟨0,72,24,false⟩,
  ⟨0,72,24,true⟩,
  ⟨0,72,8,false⟩,
  ⟨0,72,8,true⟩,
  ⟨0,72,0,false⟩,
  ⟨0,72,0,true⟩,
  ⟨0,24,76,false⟩,
  ⟨0,24,76,true⟩,
  ⟨0,24,32,false⟩,
  ⟨0,24,32,true⟩,
  ⟨0,24,72,false⟩,
  ⟨0,24,72,true⟩,
  ⟨0,24,24,false⟩,
  ⟨0,24,24,true⟩,
  ⟨0,24,8,false⟩,
  ⟨0,24,8,true⟩,
  ⟨0,24,0,false⟩,
  ⟨0,24,0,true⟩,
  ⟨0,8,76,false⟩,
  ⟨0,8,76,true⟩,
  ⟨0,8,32,false⟩,
  ⟨0,8,32,true⟩,
  ⟨0,8,72,false⟩,
  ⟨0,8,72,true⟩,
  ⟨0,8,24,false⟩,
  ⟨0,8,24,true⟩,
  ⟨0,8,8,false⟩,
  ⟨0,8,8,true⟩,
  ⟨0,8,0,false⟩,
  ⟨0,8,0,true⟩,
  ⟨0,0,76,false⟩,
  ⟨0,0,76,true⟩,
  ⟨0,0,32,false⟩,
  ⟨0,0,32,true⟩,
  ⟨0,0,72,false⟩,
  ⟨0,0,72,true⟩,
  ⟨0,0,24,false⟩,
  ⟨0,0,24,true⟩,
  ⟨0,0,8,false⟩,
  ⟨0,0,8,true⟩,
  ⟨0,0,0,false⟩,
  ⟨0,0,0,true⟩]

def grids : List Nat := [427,497,500,504,501,508,510,511]
def choice : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,0,0,0,0,0,0,0,60,0,0,0,46,0,44,36,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,0,0,0,0,23,0,0,0,42,0,40,19,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,45,0,0,0,37,0,61,37,45,0,0,0,0,0,0,0,54,0,0,0,65,0,55,10,58,0,0,0,41,0,6,19,23,0,22,18,39,18,22,18,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,11,0,0,0,42,0,31,7,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,52,0,0,0,67,0,53,8,56,0,0,0,0,0,0,0,33,0,0,0,49,0,25,25,33,0,0,0,3,0,29,7,11,0,20,16,20,16,27,7,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,21,0,0,0,43,0,2,17,21,0,0,0,0,0,0,0,9,0,0,0,0,0,31,5,9,0,0,0,13,0,1,1,9,0,12,14,14,3,3,3,7,0,0,0,0,0,0,0,24,0,0,0,34,0,32,24,32,0,0,0,30,0,28,17,26,0,10,6,37,6,10,6,30,0,0,0,30,0,28,5,24,0,8,4,8,4,25,4,28,0,0,2,2,0,0,1,5,0,8,2,6,0,4,0,0]
def select (m : Nat) : Move :=
  actions.getD (choice.getD m 0) ⟨0,0,0,false⟩

def coord (e : Move) (i : Nat) := Nat.log2 (turn e (2^i))
def old (e : Move) (i : Nat) := Nat.log2 (undo e (2^i))
def passes (e : Move) : Bool :=
  decide (e.left<168 ∧ e.right<168) &&
    (List.range 9).all (fun i => decide (
      coord e i < 9 ∧ turn e (2^i) = 2^(coord e i) ∧
      old e i < 9 ∧ turn e (2^(old e i)) = 2^i))
def pop (m : Nat) := ((List.range 9).filter (fun i => m.testBit i)).length
def shifted (e : Move) (m : Nat) := bsum (fun j => m.testBit (old e j)) 9

theorem count : actions.length = 72 := by decide +kernel
theorem certified : actions.all passes = true := by decide +kernel
theorem choices : ∀ m, m<512 → 6 ≤ pop m →
    choice.getD m 0 < actions.length ∧ shifted (select m) m ∈ grids := by decide +kernel

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.certified
#print axioms Mission53.RR.Grid.choices
