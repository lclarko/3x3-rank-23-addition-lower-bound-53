/- Adapted for this paper from T. S. Tomar, additions_lean, v1.0 (Apache-2.0).
   Changes include application of the parity reduction in Zred to the new list bounds.
   See proof/AddLB/LICENSE and RIGHTS.md. -/
import Mission53.ListReduction
import Mission53.Short
import Mission53.Doubles
import Mission53.Triples
import Mission53.Extras
import Mission53.Direct
import Mission53.Upper
/-!
Single-list interval theorem, with a finite hypothesis on lists alone.
The numerical input is the original table, no increases. The 78,985 strict
rows are checked inside the kernel. One exceptional list uses four tests.
-/
namespace Mission53.RR.Single
open AddLB

def Ordinary (x : Leg) : Prop :=
  InPacket Compact.Short x ∨ InPacket Compact.Triples x ∨ InPacket Compact.Extras x

def High := InPacket Compact.Direct
def Shorter := In22 Compact.Doubles
def Exhaustive := Lists Ordinary High Shorter

theorem packet_size : Compact.Short.flatten.length + Compact.Triples.flatten.length +
    Compact.Extras.flatten.length + Compact.Direct.flatten.length +
    Compact.Doubles.flatten.length = 78985 := by
  rw [Compact.Short_len,Compact.Triples_len,Compact.Extras_len,Compact.Direct_len,Compact.Doubles_len]

theorem ordinary_ok (x : Leg) (p : Ordinary x) : Strict x := by
  rcases p with t|t|t
  · exact packed_strict Compact.Short_ok t
  · exact packed_strict Compact.Triples_ok t
  · exact packed_strict Compact.Extras_ok t

theorem high_ok (x : Leg) (p : High x) : Strict x := packed_strict Compact.Direct_ok p
theorem shorter_ok (x : ShortLeg) (p : Shorter x) : Strict x := checked22 Compact.Doubles_ok x p

theorem per_leg (ranks : Inputs) (lists : Exhaustive) : ActiveSideBound :=
  side ranks lists ordinary_ok high_ok
theorem per_leg22 (ranks : Inputs) (lists : Exhaustive)
    (u : ShortLeg) (a : ActiveLeg u) : LGe 9 (fun x => ∃ t, u t = x) 14 :=
  length22 ranks (per_leg ranks lists) (repeated ranks lists shorter_ok) u a
theorem all_active (ranks : Inputs) (lists : Exhaustive)
    {u : Leg} (a : ActiveLeg u) : repeats u ≤ 5 :=
  no_six ranks lists high_ok a

/-- The lower bound even in the weighted model of the AddLB companion. -/
theorem weighted (ranks : Inputs) (lists : Exhaustive) (A : BilinAlgZ) : 53 ≤ A.additions :=
  from_original ranks (per_leg ranks lists) (repeated ranks lists shorter_ok) A

theorem signed (ranks : Inputs) (lists : Exhaustive)
    (c : Nat) (att : Attains c) : 53 ≤ c := by
  obtain ⟨A,_,rfl⟩ := att
  exact weighted ranks lists A

theorem interval (ranks : Inputs) (lists : Exhaustive) :
    (∀ c, Attains c → 53 ≤ c) ∧ Attains 55 ∧ (∃ c, Optimal c ∧ 53 ≤ c ∧ c ≤ 55) := by
  have lo := signed ranks lists
  refine ⟨lo,upper55,?_⟩
  by_cases a : Attains 53
  · exact ⟨53,⟨a,lo⟩, Nat.le_refl 53,by decide⟩
  have lo' : ∀ n, Attains n → 54 ≤ n := by
    intro n hn
    have := lo n hn
    have ne : n ≠ 53 := fun e => a (e ▸ hn)
    omega
  by_cases b : Attains 54
  · exact ⟨54,⟨b,lo'⟩,by decide,by decide⟩
  have lo'' : ∀ n, Attains n → 55 ≤ n := by
    intro n hn
    have := lo' n hn
    have ne : n ≠ 54 := fun e => b (e ▸ hn)
    omega
  exact ⟨55,⟨upper55,lo''⟩,by decide,Nat.le_refl 55⟩

theorem all_optima (ranks : Inputs) (lists : Exhaustive)
    (c : Nat) (opt : Optimal c) : 53 ≤ c ∧ c ≤ 55 :=
  ⟨signed ranks lists c opt.1,opt.2 55 upper55⟩

def At13 (u : Leg) : Prop :=
  LGe 9 (fun x => ∃ t, u t = x) 13 ∧
  ∃ P : SLP, Computes 9 P (fun x => ∃ t, u t = x) ∧ P.length = 13

theorem upper_active : ∀ i, Live (binary Upper.u) (binary Upper.v) (binary Upper.w) i := by
  decide +kernel

theorem forward_at_13 :
    ActiveLeg (binary Upper.v) ∧
    ∃ P : SLP, Computes 9 P (fun x => ∃ t, binary Upper.v t = x) ∧ P.length ≤ 13 := by
  have hd : IsDecomp (binary Upper.u) (binary Upper.v) (binary Upper.w) :=
    isDecomp_red Upper.decomp
  have hv : ActiveLeg (binary Upper.v) :=
    ⟨binary Upper.w,binary Upper.u,isDecomp_cyc hd,fun t => live_cycle.mp (upper_active t)⟩
  obtain ⟨wf,_,le,_⟩ := zred_spec 9 Upper.PB Upper.wfB
  refine ⟨hv,(zred 9 Upper.PB).1,⟨wf,?_⟩,Nat.le_trans le (by decide)⟩
  rintro y ⟨t,rfl⟩
  exact zred_isVal Upper.wfB (Upper.formsB t).zIsVal (upper_active t).2.1

theorem side_sharp (side : ActiveSideBound) :
    ActiveLeg (binary Upper.v) ∧ At13 (binary Upper.v) := by
  obtain ⟨a,Q,hq,le⟩ := forward_at_13
  refine ⟨a,?_⟩
  obtain ⟨v,w,hd,hl⟩ := a
  have lo := side _ _ _ hd hl
  exact ⟨lo,Q,hq,Nat.le_antisymm le (lo Q hq)⟩

theorem binary_rigid (side : ActiveSideBound) (B : BilinAlg)
    (live : ∀ i, Live B.u B.v B.w i) (cost : B.additions ≤ 53) :
    B.PA.length = 13 ∧ B.PB.length = 13 ∧ B.PC.length = 27 ∧
      At13 B.u ∧ At13 B.v ∧ At13 B.w := by
  obtain ⟨ha,hb,hc⟩ := active_binary_cost side B live
  unfold BilinAlg.additions at cost
  have sa := side _ _ _ B.decomp live
  have sv : ∀ i, Live B.v B.w B.u i := fun i => live_cycle.mp (live i)
  have sw : ∀ i, Live B.w B.u B.v i := fun i => live_cycle.mp (sv i)
  have sb := side _ _ _ (isDecomp_cyc B.decomp) sv
  have sc := side _ _ _ (isDecomp_cyc (isDecomp_cyc B.decomp)) sw
  obtain ⟨Q,hQ,len⟩ := pc_transpose B (fun i => (live i).2.2)
  have lo := sc Q hQ
  exact ⟨by omega,by omega,by omega,⟨sa,B.PA,B.hA,by omega⟩,
    ⟨sb,B.PB,B.hB,by omega⟩,⟨sc,Q,hQ,by omega⟩⟩

theorem sharp (ranks : Inputs) (lists : Exhaustive) :
    ActiveLeg (binary Upper.v) ∧ At13 (binary Upper.v) :=
  side_sharp (per_leg ranks lists)

/-- Modulo two, each of the three gate counts can only go down. -/
theorem stage_reduction (A : BilinAlgZ)
    (live : ∀ i, Live (binary A.u) (binary A.v) (binary A.w) i) :
    ∃ B : BilinAlg, B.u = binary A.u ∧ B.v = binary A.v ∧ B.w = binary A.w ∧
      B.PA.length ≤ A.PA.length ∧ B.PB.length ≤ A.PB.length ∧ B.PC.length ≤ A.PC.length := by
  have hd := isDecomp_red A.decomp
  obtain ⟨wfA, _, lenA, _⟩ := zred_spec 9 A.PA A.hA.1
  obtain ⟨wfB, _, lenB, _⟩ := zred_spec 9 A.PB A.hB.1
  obtain ⟨wfC, _, lenC, _⟩ := zred_spec 23 A.PC A.hC.1
  refine ⟨⟨binary A.u,binary A.v,binary A.w,hd,
    (zred 9 A.PA).1, (zred 9 A.PB).1, (zred 23 A.PC).1, ⟨wfA, ?_⟩, ⟨wfB, ?_⟩, ⟨wfC, ?_⟩⟩,
    rfl,rfl,rfl,lenA,lenB,lenC⟩
  · rintro x ⟨t, rfl⟩
    exact zred_isVal A.hA.1 (A.hA.2 (A.u t) ⟨t, rfl⟩) (live t).1
  · rintro x ⟨t, rfl⟩
    exact zred_isVal A.hB.1 (A.hB.2 (A.v t) ⟨t, rfl⟩) (live t).2.1
  · rintro x ⟨γ, hγ, rfl⟩
    have hne : red 23 (rowDZ A.w γ) ≠ 0 := by
      rw [red_rowDZ A.w hγ]
      exact rowD_ne_zero hd hγ
    have := zred_isVal A.hC.1 (A.hC.2 (rowDZ A.w γ) ⟨γ, hγ, rfl⟩) hne
    rwa [red_rowDZ A.w hγ] at this

theorem active_below55 (ranks : Inputs) (lists : Exhaustive)
    (A : BilinAlgZ) (bound : A.additions < 55) :
    ∀ i, Live (binary A.u) (binary A.v) (binary A.w) i := by
  intro i
  apply Decidable.byContradiction
  intro bad
  exact (Nat.not_lt_of_ge
    (inactive_ge55 ranks (per_leg ranks lists) (repeated ranks lists shorter_ok) A bad)) bound

theorem stages (ranks : Inputs) (lists : Exhaustive) (A : BilinAlgZ) :
    13 ≤ A.PA.length ∧ 13 ≤ A.PB.length ∧ 27 ≤ A.PC.length := by
  by_cases live : ∀ i, Live (binary A.u) (binary A.v) (binary A.w) i
  · obtain ⟨B,e,f,g,a,b,c⟩ := stage_reduction A live
    have h : ∀ i, Live B.u B.v B.w i := by rwa [e,f,g]
    obtain ⟨a',b',c'⟩ := active_binary_cost (per_leg ranks lists) B h
    omega
  · obtain ⟨t,ht⟩ := Classical.not_forall.mp live
    obtain ⟨a,b,c⟩ := dead_Z_cost ranks (per_leg ranks lists) (repeated ranks lists shorter_ok) A ht
    omega

theorem rigidity (ranks : Inputs) (lists : Exhaustive)
    (A : BilinAlgZ) (bound : A.additions ≤ 53) :
    A.PA.length = 13 ∧ A.PB.length = 13 ∧ A.PC.length = 27 ∧
    (∀ i, Live (binary A.u) (binary A.v) (binary A.w) i) ∧
    At13 (binary A.u) ∧ At13 (binary A.v) ∧ At13 (binary A.w) := by
  have live := active_below55 ranks lists A (by omega)
  obtain ⟨B,e,f,g,a,b,c⟩ := stage_reduction A live
  have h : ∀ i, Live B.u B.v B.w i := by rwa [e,f,g]
  unfold BilinAlgZ.additions at bound
  have cost : B.additions ≤ 53 := by unfold BilinAlg.additions; omega
  obtain ⟨x,y,z,j,k,l⟩ := binary_rigid (per_leg ranks lists) B h cost
  rw [e] at j
  rw [f] at k
  rw [g] at l
  exact ⟨by omega,by omega,by omega,live,j,k,l⟩

end Mission53.RR.Single
#check Mission53.RR.Single.interval
#print axioms Mission53.RR.Single.interval
#print axioms Mission53.RR.Single.per_leg
#print axioms Mission53.RR.Single.per_leg22
#print axioms Mission53.RR.Single.ordinary_ok
#print axioms Mission53.RR.Single.high_ok
#print axioms Mission53.RR.Single.shorter_ok
#print axioms Mission53.Four.impossible
#print axioms Mission53.RR.Single.sharp
#print axioms Mission53.RR.Single.stages
#print axioms Mission53.RR.Single.rigidity
#print axioms Mission53.upper55
