module
public import Mission53.Residual
public import Mission53.ShortCountsList
/-!
The bank may be replaced by the values actually used in the successful
path. The exact payment counts all nontarget steps, regardless of their
location. Different closure orders for mandatory labels have the same bank.
-/
@[expose] public section
namespace Mission53.RR.Grid
open AddLB
variable {n k : Nat} {u : Fin n → Nat} {W K B S : List Nat}

def helpers (u : Fin n → Nat) (S : List Nat) :=
  (S.filter (fun x => ! (distinct u).contains x)).length

def Permitted (x : Nat) := x ≠ 0 ∧ x < 512 ∧ Coordinate x = false

structure Tape (u : Fin n → Nat) (k : Nat) (S : List Nat) : Prop where
  fresh : S.Nodup
  size : S.length ≤ k
  values : ∀ x ∈ S, Permitted x
  targets : ∀ i, BankKnown S (u i)
  canonical : CanonicalRun u S [] S
  payment : n + helpers u S = repeats u + taps u + S.length

private theorem run_shape (run : CanonicalRun u W K S) :
    S ⊆ W ∧ S.Nodup ∧ (∀ x ∈ S, ¬ BankKnown K x) ∧
    ∀ i, BankKnown K (u i) ∨ u i ∈ S := by
  induction run with
  | done last =>
    exact ⟨by simp,by simp,by simp,fun i => Or.inl (last i)⟩
  | @step K x tail _ take _ ih =>
    obtain ⟨sub,nodup,new,all⟩ := ih
    refine ⟨List.cons_subset.mpr ⟨take.1.1,sub⟩,
      List.nodup_cons.mpr ⟨fun hx => new _ hx (Or.inr List.mem_cons_self),nodup⟩,?_,?_⟩
    · intro y hy known
      rcases List.mem_cons.mp hy with rfl|rest
      · exact take.1.2.2.1 known
      apply new y rest
      exact known.imp_right (List.mem_cons_of_mem _)
    · intro i
      rcases all i with (coord|built)|later
      · exact Or.inl (Or.inl coord)
      · rcases List.mem_cons.mp built with eq|old
        · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
        · exact Or.inl (Or.inr old)
      · exact Or.inr (List.mem_cons_of_mem x later)

private theorem shrink (run : CanonicalRun u W K S) (lo : S ⊆ B) (hi : B ⊆ W) :
    CanonicalRun u B K S := by
  induction run with
  | done ok => exact .done ok
  | @step K x tail missing take _ ih =>
    have fromB (y : Nat) (e : Eligible B K y) : Eligible W K y := ⟨hi e.1,e.2⟩
    obtain ⟨incl,sub⟩ := List.cons_subset.mp lo
    refine .step missing ⟨⟨incl,take.1.2⟩,?_⟩ (ih sub)
    rcases take.2 with a|b|c
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨fun ⟨v,h,t⟩ => b.1 ⟨v,fromB _ h,t⟩,b.2.1,
        fun v h t => b.2.2 v (fromB _ h) t⟩)
    · exact Or.inr (Or.inr ⟨fun ⟨v,h,t⟩ => c.1 ⟨v,fromB _ h,t⟩,c.2.1,
        fun v h t => c.2.2 v (fromB _ h) t⟩)

private theorem partition (xs : List Nat) (p : Nat → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

private theorem counted (nodup : S.Nodup) (values : ∀ x ∈ S, Permitted x)
    (all : ∀ i, BankKnown S (u i)) :
    n + helpers u S = repeats u + taps u + S.length := by
  let target := fun x => (distinct u).contains x
  let nonunit := fun x => !(Coordinate x)
  have nd : (distinct u).Nodup := ShortCountProof.dedup_nodup _
  have nd' : (S.filter target).Nodup := List.Pairwise.filter _ nodup
  have nd'' : ((distinct u).filter nonunit).Nodup := List.Pairwise.filter _ nd
  have here : S.filter target ⊆ (distinct u).filter nonunit := by
    intro x hx
    obtain ⟨mem,incl⟩ := List.mem_filter.mp hx
    have c := (values x mem).2.2
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp incl, by simp [nonunit,c]⟩
  have there : (distinct u).filter nonunit ⊆ S.filter target := by
    intro x hx
    obtain ⟨mem,incl⟩ := List.mem_filter.mp hx
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp (List.mem_eraseDups.mp mem)
    have h : BankKnown S x := eq ▸ all i
    have off : Coordinate x ≠ true := by simpa [nonunit] using incl
    exact List.mem_filter.mpr ⟨h.resolve_left off,List.contains_iff_mem.mpr mem⟩
  have a := nd'.length_le_of_subset here
  have b := nd''.length_le_of_subset there
  have sub : distinct u ⊆ List.ofFn u := fun _ hx => List.mem_eraseDups.mp hx
  have le := nd.length_le_of_subset sub
  rw [List.length_ofFn] at le
  have total := partition S target
  change (S.filter target).length + helpers u S = S.length at total
  have unit := partition (distinct u) Coordinate
  change taps u + ((distinct u).filter nonunit).length = (distinct u).length at unit
  unfold repeats
  omega

theorem actual_tape (s : Scheduled u k) : ∃ S, Tape u k S := by
  obtain ⟨W,_,_,values,_,S,le,run⟩ := s
  obtain ⟨sub,nodup,_,all⟩ := run_shape run
  have bound : ∀ x ∈ S, Permitted x := fun x hx => values x (sub hx)
  have targets : ∀ i, BankKnown S (u i) := by
    intro i
    rcases all i with (unit|empty)|present
    · exact Or.inl unit
    · exact False.elim (List.not_mem_nil empty)
    · exact Or.inr present
  exact ⟨S,nodup,le,bound,targets,shrink run (List.Subset.refl _) sub,counted nodup bound targets⟩

theorem back (t : Tape u k S) : Scheduled u k :=
  ⟨S,t.fresh,t.size,t.values,t.targets,S,t.size,t.canonical⟩

/-- The actual number of helper steps, including helpers with no singleton
successor. No assumption of optimality of the input program is necessary. -/
theorem budget (t : Tape u k S) : helpers u S + n ≤ repeats u + taps u + k := by
  have := t.payment
  have := t.size
  omega

/-- Saturate a bank by any order of fresh mandatory moves. -/
inductive Close (u : Fin n → Nat) : List Nat → List Nat → Prop where
  | done {K : List Nat} : Closed u K → Close u K K
  | step {K B : List Nat} {x : Nat} : Mandatory u x → Reachable K x → Close u (x :: K) B → Close u K B

theorem closed {A : List Nat} (a : Close u K A) : Closed u A := by
  induction a with
  | done h => exact h
  | step _ _ _ ih => exact ih

theorem extends_bank {A : List Nat} (a : Close u K A) : K ⊆ A := by
  induction a with
  | done _ => exact List.Subset.refl _
  | @step K B x _ _ _ ih => exact fun _ hx => ih (List.mem_cons_of_mem x hx)

private theorem minimal {A : List Nat} (a : Close u K A) (b : Closed u B) (start : K ⊆ B) :
    ∀ x, BankKnown A x → BankKnown B x := by
  induction a with
  | done _ => exact fun _ hx => hx.imp_right (fun h => start h)
  | @step K A w m r _ ih =>
    have present : w ∈ B := by
      apply Classical.byContradiction
      intro miss
      have absent : ¬ BankKnown B w := fun h => miss (h.resolve_left (fun c => r.2.1 (Or.inl c)))
      obtain ⟨x,y,hx,hy,eq⟩ := r.2.2
      exact b w m ⟨r.1,absent,x,y,hx.imp_right (fun h => start h),hy.imp_right (fun h => start h),eq⟩
    exact ih (List.cons_subset.mpr ⟨present,start⟩)

theorem closure_unique {A : List Nat} (a : Close u K A) (b : Close u K B) :
    ∀ w, BankKnown A w ↔ BankKnown B w :=
  fun w => ⟨minimal a (closed b) (extends_bank b) w,minimal b (closed a) (extends_bank a) w⟩

end Mission53.RR.Grid
#print axioms Mission53.RR.Grid.actual_tape
#print axioms Mission53.RR.Grid.budget
#print axioms Mission53.RR.Grid.closure_unique
