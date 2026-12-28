module
public import Mission53.GridPruning
/-!
The payment, minimum, tied-closure and slack lemmas used by the generator.
All charge lists contain *positions*. Two positions may ask for the same
label. A helper without an output request never belongs to any charge list.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB

namespace Residual

/-- A subspace occupancy rule, specified by its actual list of masks. -/
structure Rule where
  masks : List Nat
  ceiling : Nat

variable {n : Nat}

def charged (u : Fin n → Nat) (t : Rule) (J : List (Fin n)) :=
  (J.filter (fun i => decide (u i ∈ t.masks))).length

def Accepts (u : Fin n → Nat) (t : Rule) := charged u t (List.finRange n) ≤ t.ceiling

def Contains (u : Fin n → Nat) (t : Rule) (J : List (Fin n)) :=
  ∀ i ∈ J, u i ∈ t.masks

theorem payment (u : Fin n → Nat) (t : Rule) (tap extra chosen : List (Fin n))
    (valid : Accepts u t) (disjoint : (tap ++ extra ++ chosen).Nodup)
    (inside : Contains u t (extra ++ chosen)) :
    charged u t tap + extra.length + chosen.length ≤ t.ceiling := by
  let p := fun i => decide (u i ∈ t.masks)
  have nod : ((tap ++ extra ++ chosen).filter p).Nodup := List.Pairwise.filter _ disjoint
  have sub : (tap ++ extra ++ chosen).filter p ⊆ (List.finRange n).filter p := by
    apply List.filter_subset
    exact fun i _ => List.mem_finRange i
  have full : (extra ++ chosen).filter p = extra ++ chosen := by
    apply List.filter_eq_self.mpr
    exact fun i hi => decide_eq_true (inside _ hi)
  have count := Nat.le_trans (nod.length_le_of_subset sub) valid
  rw [List.append_assoc,List.filter_append,full,List.length_append,List.length_append] at count
  rw [Nat.add_assoc];exact count

def Least {α : Type} (eligible : α → Prop) (f : α → Nat) (k : Nat) : Prop :=
  (∀ t, eligible t → k ≤ f t) ∧ ∃ t, eligible t ∧ f t = k

/-- F after paying taps, over all admissible superspaces. Containing the
span of chosen labels is equivalent to containing each of those labels. -/
def First (u : Fin n → Nat) (tap extra chosen : List (Fin n))
    (domain : Rule → Prop) (k : Nat) :=
  Least (fun t => domain t ∧ Contains u t (extra ++ chosen))
    (fun t => t.ceiling - charged u t tap) k

theorem first_bound {u : Fin n → Nat} {tap extra chosen : List (Fin n)}
    {domain : Rule → Prop} {k : Nat}
    (valid : ∀ t, domain t → Accepts u t)
    (ok : (tap ++ extra ++ chosen).Nodup)
    (least : First u tap extra chosen domain k) : extra.length + chosen.length ≤ k := by
  obtain ⟨t,⟨mem,contained⟩,eq⟩ := least.2
  have le := payment u t tap extra chosen (valid _ mem) ok contained
  change t.ceiling - charged u t tap = k at eq
  omega

theorem first_mono {u : Fin n → Nat} {tap extra s t : List (Fin n)}
    {domain : Rule → Prop} {k l : Nat}
    (hs : First u tap extra s domain k) (ht : First u tap extra t domain l)
    (sub : s ⊆ t) : k ≤ l := by
  obtain ⟨r,⟨mem,contained⟩,eq⟩ := ht.2
  rw [← eq]
  apply hs.1
  refine ⟨mem,?_⟩
  intro i hi
  exact contained _ (List.mem_append.mpr ((List.mem_append.mp hi).imp_right (fun h => sub h)))

/-- The extra charges may range over every subset of the marked words.
A charge for a tapped marked word contains just its additional occurrences. -/
def cost {α : Type} (D : α → List (Fin n)) (F : α → Nat) (j : α) :=
  F j - (D j).length

def Second {α : Type} (D : α → List (Fin n)) (F : α → Nat) (g : Nat) :=
  Least (fun _ => True) (cost D F) g

theorem second_bound {α : Type} {u : Fin n → Nat} {tap chosen : List (Fin n)}
    {D : α → List (Fin n)} {F : α → Nat} {domain : Rule → Prop} {g : Nat}
    (valid : ∀ t, domain t → Accepts u t)
    (ok : ∀ j, (tap ++ D j ++ chosen).Nodup)
    (first : ∀ j, First u tap (D j) chosen domain (F j))
    (second : Second D F g) : chosen.length ≤ g := by
  obtain ⟨j,_,eq⟩ := second.2
  have bound := first_bound valid (ok j) (first j)
  unfold cost at eq
  omega

theorem second_mono {α : Type} {D : α → List (Fin n)} {F N : α → Nat} {g h : Nat}
    (a : Second D F g) (b : Second D N h) (mono : ∀ j,F j ≤ N j) : g ≤ h := by
  obtain ⟨j,_,eq⟩ := b.2
  rw [← eq]
  exact Nat.le_trans (a.1 j trivial) (Nat.sub_le_sub_right (mono j) _)

/-- The successor stays tight exactly when some current minimizer already
has its uncharged capacity unchanged. Testing only one tie is insufficient
to recover the full equality set. -/
theorem tied_closure {α : Type} {D : α → List (Fin n)} {F N : α → Nat} {g h : Nat}
    (a : Second D F g) (b : Second D N h) (mono : ∀ j,F j ≤ N j)
    (solvent : ∀ j,(D j).length ≤ F j) :
    h = g ↔ ∃ j, cost D F j = g ∧ N j = F j := by
  constructor
  · intro same
    obtain ⟨j,_,eq⟩ := b.2
    have lb := a.1 j trivial
    have hf := mono j
    have pay := solvent j
    unfold cost at eq lb
    refine ⟨j,?_,?_⟩
    · unfold cost;omega
    · omega
  · rintro ⟨j,eq,stable⟩
    have ub := b.1 j trivial
    have lb := second_mono a b mono
    unfold cost at eq ub
    omega

/-- A test with slack at least the remaining count cannot be violated
by any subset of the future choices, even with zero gain in capacity. -/
theorem slack {α : Type} {D : α → List (Fin n)} {F N : α → Nat}
    {g h size left added : Nat} (a : Second D F g) (b : Second D N h)
    (mono : ∀ j,F j ≤ N j) (spare : size+left ≤ g)
    (few : added ≤ left) : size+added ≤ h := by
  have := second_mono a b mono
  omega

end Residual
end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.Residual.payment
#print axioms Mission53.RR.Grid.Residual.second_bound
#print axioms Mission53.RR.Grid.Residual.tied_closure
#print axioms Mission53.RR.Grid.Residual.slack
