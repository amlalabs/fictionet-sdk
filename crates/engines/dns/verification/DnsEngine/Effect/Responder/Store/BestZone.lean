import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::best_zone`, the one place proofs read it

`best_zone` walks the zone rows in order, carrying the best zone so far and
its origin's label count (`BestZone.Acc`): a zone of CLASS `class` whose
origin the name at `a` in `x` is at or below (`zones::below`) becomes the
best when there is none yet or its origin has more labels (`zones::labels`).
Past the last zone row it answers the best. `best_zone_effect` states the
walk as a `Fold` whose index steps are `BestZone.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The best zone so far and its origin's label count. -/
structure BestZone.Acc where
  best : Option Usize
  labels : Usize

/-- Whether a zone whose origin has `l` labels is better than the best so far. -/
def BestZone.better (acc : BestZone.Acc) (l : Usize) : Bool :=
  match acc.best with
  | none => true
  | some _ => decide (l > acc.labels)

/-- What zone row `i` does to the best so far. -/
inductive BestZone.Step (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (i : Usize) : BestZone.Acc → BestZone.Acc → Prop
  | otherClass {z : responder.ZoneRow} {acc : BestZone.Acc}
      (read : responder.store.Server.zone MI s i = ok z) (cls : ¬ z.class = «class») :
      BestZone.Step s x a «class» i acc acc
  | notBelow {z : responder.ZoneRow} {o : Slice U8} {acc : BestZone.Acc}
      (read : responder.store.Server.zone MI s i = ok z) (cls : z.class = «class»)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below x a o z.origin = ok false) :
      BestZone.Step s x a «class» i acc acc
  | worse {z : responder.ZoneRow} {o : Slice U8} {l : Usize} {acc : BestZone.Acc}
      (read : responder.store.Server.zone MI s i = ok z) (cls : z.class = «class»)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below x a o z.origin = ok true)
      (labels : zones.labels o z.origin = ok l) (notBetter : BestZone.better acc l = false) :
      BestZone.Step s x a «class» i acc acc
  | better {z : responder.ZoneRow} {o : Slice U8} {l : Usize} {acc : BestZone.Acc}
      (read : responder.store.Server.zone MI s i = ok z) (cls : z.class = «class»)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : zones.below x a o z.origin = ok true)
      (labels : zones.labels o z.origin = ok l) (isBetter : BestZone.better acc l = true) :
      BestZone.Step s x a «class» i acc ⟨some i, l⟩

/-- The walk of `best_zone` from zone row `i` with the best so far `acc`. -/
def BestZone (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize) («class» : U16) :
    Usize → BestZone.Acc → Option Usize → Prop :=
  Fold s.zones_len.val (BestZone.Step MI s x a «class») BestZone.Acc.best

private theorem best_zone_step (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (i : Usize) (acc : BestZone.Acc) (v : Option Usize)
    (hi : i.val < s.zones_len.val) :
    responder.store.Server.best_zone_loop MI s x a «class» acc.best acc.labels i = ok v ↔
      ∃ acc', ∃ i1 : Usize, FoldPast (BestZone.Step MI s x a «class») i acc acc' i1 (
        responder.store.Server.best_zone_loop MI s x a «class» acc'.best acc'.labels i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.zones_len hi
  have hlt : i < s.zones_len := by scalar_tac
  rw [responder.store.Server.best_zone_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨z, hz, h⟩ := bind_ok_iff.mp h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, l1⟩ := p
    obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
    rw [hi1] at hj
    have hj' := DnsEffect.Lib.ok_inj hj
    subst hj'
    refine ⟨⟨b1, l1⟩, i1, { step := ?_, succ := hi1v, rest := h }⟩
    by_cases hc : z.class = «class»
    · rw [ite_yes hc] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_iff.mp hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      cases b
      · rw [ite_no Bool.false_ne_true] at hp
        have e := DnsEffect.Lib.ok_inj hp
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        exact BestZone.Step.notBelow hz hc ho hb
      · rw [ite_yes rfl] at hp
        obtain ⟨l, hl, hp⟩ := bind_ok_iff.mp hp
        obtain ⟨bt, hbt, hp⟩ := bind_ok_iff.mp hp
        have hbt' : bt = BestZone.better acc l := by
          obtain ⟨best, bl⟩ := acc
          cases best <;> exact (DnsEffect.Lib.ok_inj hbt).symm
        subst hbt'
        cases hbe : BestZone.better acc l
        · rw [hbe, ite_no Bool.false_ne_true] at hp
          have e := DnsEffect.Lib.ok_inj hp
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact BestZone.Step.worse hz hc ho hb hl hbe
        · rw [hbe, ite_yes rfl] at hp
          have e := DnsEffect.Lib.ok_inj hp
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact BestZone.Step.better hz hc ho hb hl hbe
    · rw [ite_no hc] at hp
      have e := DnsEffect.Lib.ok_inj hp
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact BestZone.Step.otherClass hz hc
  · rintro ⟨acc', j, hpast⟩
    have step := hpast.step; have hj := hpast.succ; have hf := hpast.rest
    have he : j = i1 := usize_eq (hj.trans hi1v.symm)
    subst he
    cases step with
    | otherClass hz hc =>
      simp only [hz, bind_ok, ite_no hc, hi1]
      exact hf
    | notBelow hz hc ho hb =>
      simp only [hz, bind_ok, ite_yes hc, ho, hb, Bool.false_eq_true, ↓reduceIte, hi1]
      exact hf
    | @worse z o l acc hz hc ho hb hl hbe =>
      obtain ⟨best, bl⟩ := acc
      cases best with
      | none =>
        simp only [BestZone.better] at hbe
        cases hbe
      | some _ =>
        simp only [BestZone.better] at hbe
        simp only [hz, bind_ok, ite_yes hc, ho, hb, hl, ↓reduceIte, hbe, Bool.false_eq_true, hi1]
        exact hf
    | @better z o l acc hz hc ho hb hl hbe =>
      obtain ⟨best, bl⟩ := acc
      cases best <;> simp only [BestZone.better] at hbe <;>
        simp only [hz, bind_ok, ite_yes hc, ho, hb, hl, ↓reduceIte, hbe, hi1] <;>
        exact hf

private theorem best_zone_stop (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (i : Usize) (acc : BestZone.Acc) (hi : s.zones_len.val ≤ i.val) :
    responder.store.Server.best_zone_loop MI s x a «class» acc.best acc.labels i = ok acc.best := by
  rw [responder.store.Server.best_zone_loop]
  have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::best_zone`: its walk from zone row 0 with no best. -/
theorem best_zone_effect (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (v : Option Usize) :
    responder.store.Server.best_zone MI s x a «class» = ok v ↔
      BestZone MI s x a «class» 0#usize ⟨none, 0#usize⟩ v :=
  fold_effect _ _ _
    (fun acc i => responder.store.Server.best_zone_loop MI s x a «class» acc.best acc.labels i)
    (fun i acc v hi => best_zone_step MI s x a «class» i acc v hi)
    (fun i acc hi => best_zone_stop MI s x a «class» i acc hi) ⟨none, 0#usize⟩ 0#usize v

end DnsEffect.Responder.Store


namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The walk of `best_zone`'s loop from zone row `i` with the best so far `best`, `bl`. -/
theorem best_zone_loop_effect (s : responder.Server M Z R B O S X) (x : Slice U8) (a : Usize)
    («class» : U16) (best : Option Usize) (bl i : Usize) (v : Option Usize) :
    responder.store.Server.best_zone_loop MI s x a «class» best bl i = ok v ↔
      BestZone MI s x a «class» i ⟨best, bl⟩ v :=
  fold_effect _ _ _
    (fun acc i => responder.store.Server.best_zone_loop MI s x a «class» acc.best acc.labels i)
    (fun i acc v hi => best_zone_step MI s x a «class» i acc v hi)
    (fun i acc hi => best_zone_stop MI s x a «class» i acc hi) ⟨best, bl⟩ i v

end DnsEffect.Responder.Store
