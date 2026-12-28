module
public import Mission53.TwentyTwo
public import Mission53.FourTests
/-!
A census on one list alone. Apart from the 496 original table statements,
only these three coverage fields are needed. No auxiliary filling by the
other two factors, compatibility or projected companion test is assumed.
-/
@[expose] public section
namespace Mission53.RR.Single
open AddLB

structure Lists (ordinary high : Leg → Prop) (short : ShortLeg → Prop) : Prop where
  small : ∀ u : Leg, OriginalLists u → 2 ≤ repeats u → repeats u ≤ 5 →
    11 ≤ repeats u + taps u → Scheduled u 12 →
    ∃ x, ordinary x ∧ Matches u x
  many : ∀ u : Leg, OriginalLists u → 6 ≤ repeats u →
    (∃ x, high x ∧ Matches u x) ∨
    (∃ z, Reframe u z ∧ (words z).Perm Four.exceptionWords)
  fewer : ∀ u : ShortLeg, ShortLists u → (∃ i j, i ≠ j ∧ u i = u j) →
    9 ≤ repeats u + taps u → Scheduled u 13 →
    ∃ x, short x ∧ Matches22 u x

variable {ordinary high : Leg → Prop} {short : ShortLeg → Prop}

/-- The high branch drops the gate budget. Its contradiction therefore gives
a repeat bound on every active leg of every length-23 binary decomposition. -/
theorem no_six (h : Inputs) (c : Lists ordinary high short)
    (deny : ∀ x, high x → Strict x) {u : Leg} (a : ActiveLeg u) : repeats u ≤ 5 := by
  by_cases d : repeats u ≤ 5
  · exact d
  rcases c.many u (original_lists h a) (by omega) with ⟨x,hx,m⟩ | ⟨y,r,p⟩
  · exact (no_match a m (deny x hx)).elim
  · obtain ⟨v,w,hd,_⟩ := r.active a
    exact (Four.impossible hd p).elim

theorem side (h : Inputs) (c : Lists ordinary high short)
    (few : ∀ x, ordinary x → Strict x) (many : ∀ x, high x → Strict x) : ActiveSideBound := by
  intro u v w hd live P hp
  by_cases ge : 13 ≤ P.length
  · exact ge
  have cheap : P.length ≤ 12 := by omega
  have a : ActiveLeg u := ⟨v,w,hd,live⟩
  obtain ⟨two,tap⟩ := cheap_profile hp cheap
  obtain ⟨x,hit,m⟩ := c.small u (original_lists h a) two (no_six h c many a) tap
    (schedule_of_computes (fun i => (live i).1) hp cheap)
  exact (no_match a m (few x hit)).elim

theorem repeated (h : Inputs) (c : Lists ordinary high short)
    (deny : ∀ x, short x → Strict x) : Repeated22 := by
  intro u a rep P hp
  by_cases ge : 14 ≤ P.length
  · exact ge
  have cheap : P.length ≤ 13 := by omega
  have tap : 9 ≤ repeats u + taps u := by
    have h := cost_wire hp
    omega
  have ok := short_lists h a
  have nz := (ok u (Reframe.refl _)).1
  obtain ⟨x,hx,y,frame,perm⟩ := c.fewer u ok rep tap
    (schedule_of_computes (fun i => Nat.ne_of_gt (nz i).1) hp cheap)
  obtain ⟨v,w,hd,_⟩ := frame.active a
  exact (strict_excludes hd (strict_permute perm (deny x hx))).elim

theorem pad {u v w : ShortLeg} (hd : IsDecomp u v w) :
    IsDecomp (grow u 0) (grow v 0) (grow w 0) := by
  constructor
  · intro i
    by_cases e : i.val < 22
    · simpa only [grow,e,↓reduceDIte] using hd.1 ⟨i.val,e⟩
    · simp [grow,e]
  intro i j k hi hj hk
  have eq (s : Nat) (hs : s < 22) :
      ((ofFin (grow u 0) s).testBit i && (ofFin (grow v 0) s).testBit j &&
        (ofFin (grow w 0) s).testBit k) =
      ((ofFin u s).testBit i && (ofFin v s).testBit j && (ofFin w s).testBit k) := by
    rw [ofFin_lt _ hs,ofFin_lt _ hs,ofFin_lt _ hs,
      ofFin_lt (grow u 0) (by omega),ofFin_lt (grow v 0) (by omega),ofFin_lt (grow w 0) (by omega)]
    simp [grow, hs]
  rw [xsum, xsum_congr eq, hd.2 i j k hi hj hk]
  have end0 : ofFin (grow u 0) 22 = 0 := rfl
  simp [end0]

theorem length22 (h : Inputs) (a : ActiveSideBound) (rep : Repeated22)
    (u : ShortLeg) (active : ActiveLeg u) :
    LGe 9 (fun x => ∃ t, u t = x) 14 := by
  obtain ⟨v,w,hd,_⟩ := active
  intro P hp
  have dead : ¬ Live (grow u 0) (grow v 0) (grow w 0) 22 := fun z => z.1 rfl
  apply dead_side h a rep (pad hd) dead P hp.1
  intro i hi
  have lt : i.val < 22 := by
    have : i.val ≠ 22 := fun e => hi (Fin.ext e)
    omega
  have hv := hp.2 (u ⟨i.val,lt⟩) ⟨_,rfl⟩
  simpa only [grow, lt, ↓reduceDIte] using hv

end Mission53.RR.Single
#print axioms Mission53.RR.Single.no_six
#print axioms Mission53.RR.Single.side
#print axioms Mission53.RR.Single.length22
