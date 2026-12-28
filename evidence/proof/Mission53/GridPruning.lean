module
public import Mission53.GridProof
/-!
Checks on a fixed successful path. These lemmas justify the offer priorities,
the last-helper test and the optimistic parent filter, independently of which
subspace limits are used. They make no assertion about a C++ implementation.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB

variable {n : Nat} {u : Fin n → Nat} {W K : List Nat} {w : Nat}

/-- The true remaining singleton offers lie inside the search pool. -/
def CoversPending (u : Fin n → Nat) (K : List Nat) (pool : Nat → Prop) :=
  ∀ a, Target u a → ¬ Mandatory u a → ¬ BankKnown K a → pool a

def Closed (u : Fin n → Nat) (K : List Nat) :=
  ∀ x, Mandatory u x → ¬ Reachable K x

def TargetsOnly (u : Fin n → Nat) (rest : List Nat) := ∀ x ∈ rest, Target u x

def Maybe (u : Fin n → Nat) (K : List Nat) (pool : Nat → Prop) (x : Nat) :=
  BankKnown K x ∨ Mandatory u x ∨ pool x

def Singleton (u : Fin n → Nat) (x : Nat) : Prop :=
  Target u x ∧ ¬ Mandatory u x ∧ Coordinate x = false

def BuiltHelper (u : Fin n → Nat) (K : List Nat) (x : Nat) :=
  x ∈ K ∧ ¬ Target u x

/-- A declined larger reachable offer cannot be any singleton target if the
current step takes the largest true one. It can still be in W as a helper. -/
theorem skipped_target (s : CanonicalStep u W K w)
    (d : ¬ Mandatory u w) (target : Target u w)
    (have_all : ∀ i, Coordinate (u i) = true ∨ u i ∈ W)
    {z : Nat} (reach : Reachable K z) (larger : w < z) : ¬ Target u z := by
  intro used
  have e : Eligible W K z := by
    obtain ⟨i,e⟩ := used
    have known := (have_all i).resolve_left (fun c => reach.2.1 (Or.inl (e ▸ c)))
    exact ⟨e ▸ known,reach⟩
  rcases s.2 with a|b|c
  · exact d a
  · exact Nat.not_lt_of_ge (b.2.2 z e used) larger
  · exact c.2.1 target

/-- On entry into a helper branch, every available target has been tried.
A smaller helper that could be reached now is absent from the fixed bank. -/
theorem skipped_helper (s : CanonicalStep u W K w) (helper : ¬ Target u w)
    {z : Nat} (reach : Reachable K z) (smaller : z < w) : z ∉ W := by
  intro hz
  rcases s.2 with a|b|c
  · obtain ⟨i,_,_,e,_⟩ := a
    exact helper ⟨i,e⟩
  · exact helper b.2.1
  · have e : Eligible W K z := ⟨hz,reach⟩
    have no : ¬ Target u z := fun t => c.1 ⟨z,e,t⟩
    exact Nat.not_lt_of_ge (c.2.2 _ e no) smaller

/-- With no further helper needed and repeats closed, there must be a new
singleton reachable now, unless the tape is already finished. -/
theorem next_offer {rest : List Nat} (s : CanonicalRun u W K rest)
    (left : rest ≠ []) (no_more : TargetsOnly u rest) (closed : Closed u K)
    {pool : Nat → Prop} (sound : CoversPending u K pool) :
    ∃ x, pool x ∧ Reachable K x := by
  cases s with
  | done => exact False.elim (left rfl)
  | @step _ w _ _ actual _ =>
    have reach := actual.1.2
    exact ⟨w,sound w (no_more w List.mem_cons_self)
      (fun h => closed w h reach) reach.2.1, reach⟩

private theorem no_zero {x : Nat} (a : BankKnown K x) (nz : ∀ z ∈ K, z ≠ 0) : x ≠ 0 := by
  rcases a with coord|hk
  · intro h
    subst x
    exact (by decide : Coordinate 0 ≠ true) coord
  · exact nz x hk

/-- Each still wanted value has two distinct possible parents among the
present bank and the true targets whenever there are no more helper steps. -/
theorem parents {rest : List Nat} (s : CanonicalRun u W K rest)
    (no_more : TargetsOnly u rest) (nz : ∀ z ∈ K,z ≠ 0)
    (need : Target u w) (missing : ¬ BankKnown K w) :
    ∃ a b, a≠0 ∧ b≠0 ∧ a≠b ∧ a ^^^ b=w ∧
      (BankKnown K a ∨ Target u a) ∧ (BankKnown K b ∨ Target u b) := by
  induction s with
  | done built =>
    obtain ⟨i,hi⟩ := need
    exact False.elim (missing (hi ▸ built i))
  | @step K x tail _ can _ ih =>
    have next := no_more x List.mem_cons_self
    have reach := can.1.2
    by_cases eq : x=w
    · obtain ⟨a,b,ha,hb,sum⟩ := reach.2.2
      have ne : a ≠ b := by
        intro z
        rw [z,Nat.xor_self] at sum
        exact reach.1 sum.symm
      exact ⟨a,b,no_zero ha nz,no_zero hb nz,ne,sum.trans eq,Or.inl ha,Or.inl hb⟩
    have later : TargetsOnly u tail := fun z hz => no_more z (List.mem_cons_of_mem x hz)
    have nz' : ∀ z ∈ x::K,z ≠ 0 := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact reach.1
      · exact nz z old
    have miss : ¬ BankKnown (x :: K) w := by
      rintro (a|a)
      · exact missing (Or.inl a)
      · exact missing (Or.inr ((List.mem_cons.mp a).resolve_left (Ne.symm eq)))
    obtain ⟨a,b,na,nb,ne,sum,ha,hb⟩ := ih later nz' miss
    have lower (c : Nat) (ok : BankKnown (x::K) c ∨ Target u c) :
        BankKnown K c ∨ Target u c := by
      rcases ok with (u0|u0)|t
      · exact Or.inl (Or.inl u0)
      · rcases List.mem_cons.mp u0 with rfl|old
        · exact Or.inr next
        · exact Or.inl (Or.inr old)
      · exact Or.inr t
    exact ⟨a,b,na,nb,ne,sum,lower a ha,lower b hb⟩

private theorem pool_parent {pool : Nat → Prop} (sound : CoversPending u K pool)
    {x : Nat} (available : BankKnown K x ∨ Target u x) :
    Maybe u K pool x ∧ (BuiltHelper u K x ∨ Coordinate x = true ∨ Mandatory u x ∨ Singleton u x) := by
  by_cases known : BankKnown K x
  · refine ⟨Or.inl known,?_⟩
    rcases known with c|k
    · exact Or.inr (Or.inl c)
    · by_cases t : Target u x
      · by_cases m : Mandatory u x
        · exact Or.inr (Or.inr (Or.inl m))
        cases c : Coordinate x with
        | true => exact Or.inr (Or.inl rfl)
        | false => exact Or.inr (Or.inr (Or.inr ⟨t,m,c⟩))
      · exact Or.inl ⟨k,t⟩
  have t := available.resolve_left known
  by_cases m : Mandatory u x
  · exact ⟨Or.inr (Or.inl m),Or.inr (Or.inr (Or.inl m))⟩
  have c : Coordinate x = false := by
    cases e : Coordinate x with
    | true => exact False.elim (known (Or.inl e))
    | false => rfl
  exact ⟨Or.inr (Or.inr (sound _ t m known)),Or.inr (Or.inr (Or.inr ⟨t,m,c⟩))⟩

/-- A necessary pair test may be applied to two true singleton targets.
The helper rescue is explicit, even for helpers once offered as targets. -/
def Optimistic (u : Fin n → Nat) (K : List Nat) (pool : Nat → Prop)
    (fits : Nat → Nat → Prop) (w : Nat) : Prop :=
  ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ^^^ b = w ∧ Maybe u K pool a ∧ Maybe u K pool b ∧
    (BuiltHelper u K a ∨ BuiltHelper u K b ∨ Coordinate a = true ∨ Coordinate b = true ∨
      Mandatory u a ∨ Mandatory u b ∨ fits a b)

theorem support {rest : List Nat} (s : CanonicalRun u W K rest)
    (no_more : TargetsOnly u rest) (nz : ∀ z ∈ K,z≠0)
    {pool : Nat → Prop} (sound : CoversPending u K pool)
    {fits : Nat → Nat → Prop}
    (pair : ∀ a b, Singleton u a → Singleton u b → a≠b → fits a b)
    (need : Target u w) (missing : ¬ BankKnown K w) :
    Optimistic u K pool fits w := by
  obtain ⟨a,b,na,nb,ne,sum,ha,hb⟩ := parents s no_more nz need missing
  obtain ⟨ma,ca⟩ := pool_parent sound ha
  obtain ⟨mb,cb⟩ := pool_parent sound hb
  refine ⟨a,b,na,nb,ne,sum,ma,mb,?_⟩
  rcases ca with h|h|h|za
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · simp [h]
  rcases cb with h|h|h|zb
  · exact Or.inr (Or.inl h)
  · simp [h]
  · simp [h]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (pair a b za zb ne))))))

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.skipped_target
#print axioms Mission53.RR.Grid.skipped_helper
#print axioms Mission53.RR.Grid.next_offer
#print axioms Mission53.RR.Grid.support
