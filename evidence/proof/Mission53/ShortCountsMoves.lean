module
public import Mission53.CoverFrame
@[expose] public section
namespace Mission53.RR.ShortProof
open AddLB Reduction
set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def rowAxis : List Nat := [0,1,2,3,4,5,6,7]
def colAxis : List Nat := [0,1,8,9,64,65,72,73]
def pairData : List (Nat × Nat × Nat) := [
  (16,76,76),
  (18,77,76),
  (24,76,77),
  (27,77,77),
  (32,76,32),
  (36,77,32),
  (40,76,33),
  (45,77,33),
  (48,76,40),
  (54,77,40),
  (56,76,41),
  (63,77,41),
  (128,32,76),
  (130,33,76),
  (144,40,76),
  (146,41,76),
  (192,32,77),
  (195,33,77),
  (216,40,77),
  (219,41,77),
  (256,32,32),
  (260,33,32),
  (288,40,32),
  (292,41,32),
  (320,32,33),
  (325,33,33),
  (360,40,33),
  (365,41,33),
  (384,32,40),
  (390,33,40),
  (432,40,40),
  (438,41,40),
  (448,32,41),
  (455,33,41),
  (504,40,41),
  (511,41,41)
]
def pair (x : Nat) : Move :=
  let e := (pairData.find? (fun e => e.1 == x)).getD (0,0,0)
  ⟨480,e.2.1,e.2.2,false⟩

theorem pair_checked : ∀ x : Fin 512,
    PointProof.representative x.val = 1 → x.val ∉ rowAxis → x.val ∉ colAxis →
    (pair x.val).left < 168 ∧ (pair x.val).right < 168 ∧
    1 ∈ moved (pair x.val) ∧ x.val ∈ moved (pair x.val) := by decide +kernel
def oppositeData : List (Nat × Nat × Nat × Nat) := [
  (2,8,76,76),
  (2,9,77,76),
  (2,64,32,76),
  (2,65,33,76),
  (2,72,40,76),
  (2,73,41,76),
  (3,8,76,77),
  (3,9,77,77),
  (3,64,32,77),
  (3,65,33,77),
  (3,72,40,77),
  (3,73,41,77),
  (4,8,76,32),
  (4,9,77,32),
  (4,64,32,32),
  (4,65,33,32),
  (4,72,40,32),
  (4,73,41,32),
  (5,8,76,33),
  (5,9,77,33),
  (5,64,32,33),
  (5,65,33,33),
  (5,72,40,33),
  (5,73,41,33),
  (6,8,76,40),
  (6,9,77,40),
  (6,64,32,40),
  (6,65,33,40),
  (6,72,40,40),
  (6,73,41,40),
  (7,8,76,41),
  (7,9,77,41),
  (7,64,32,41),
  (7,65,33,41),
  (7,72,40,41),
  (7,73,41,41)
]
def opposite (x y : Nat) : Move :=
  let e := (oppositeData.find? (fun e => e.1 == x && e.2.1 == y)).getD (0,0,0,0)
  ⟨411,e.2.2.1,e.2.2.2,false⟩

theorem opposite_checked : ∀ x : Fin 8, ∀ y ∈ colAxis,
    1 < x.val → 1 < y →
    (opposite x.val y).left < 168 ∧ (opposite x.val y).right < 168 ∧
    1 ∈ moved (opposite x.val y) ∧ x.val ∈ moved (opposite x.val y) ∧
    y ∈ moved (opposite x.val y) := by decide +kernel

end Mission53.RR.ShortProof
#print axioms Mission53.RR.ShortProof.pair_checked
#print axioms Mission53.RR.ShortProof.opposite_checked
