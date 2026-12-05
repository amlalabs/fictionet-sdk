import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::cut_of`, the one place proofs read it

`cut_of` reads zone row `z`'s origin and walks the record rows in order,
carrying the best cut so far and its owner's label count (`CutOf.Acc`): an
NS row of zone `z` whose owner is strictly below the origin
(`names::strictly_below`) with the name at `a` in `x` at or below it
(`zones::below`) becomes the best when there is none yet or its owner has
fewer labels (`zones::labels`): the highest cut. Past the last row it answers
the best. `cut_of_effect` states the walk as a `Fold` whose index steps are
`CutOf.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The best cut so far and its owner's label count. -/
structure CutOf.Acc where
  best : Option Usize
  labels : Usize

/-- Whether a cut whose owner has `l` labels is higher than the best so far. -/
def CutOf.better (acc : CutOf.Acc) (l : Usize) : Bool :=
  match acc.best with
  | none => true
  | some _ => decide (l < acc.labels)

/-- What record row `i` does to the best cut so far. -/
inductive CutOf.Step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (origin : Usize) (i : Usize) : CutOf.Acc → CutOf.Acc → Prop
  | other {row : responder.RecordRow} {acc : CutOf.Acc}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = z) && (row.kind = responder.store.NS)) ≠ true) :
      CutOf.Step s z x a origin i acc acc
  | notCut {row : responder.RecordRow} {o : Slice U8} {b b1 : Bool} {acc : CutOf.Acc}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = z) && (row.kind = responder.store.NS)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (strict : responder.names.strictly_below o row.owner o origin = ok b)
      (below : zones.below x a o row.owner = ok b1) (notBoth : (b && b1) ≠ true) :
      CutOf.Step s z x a origin i acc acc
  | lower {row : responder.RecordRow} {o : Slice U8} {l : Usize} {acc : CutOf.Acc}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = z) && (row.kind = responder.store.NS)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (strict : responder.names.strictly_below o row.owner o origin = ok true)
      (below : zones.below x a o row.owner = ok true)
      (labels : zones.labels o row.owner = ok l) (notBetter : CutOf.better acc l = false) :
      CutOf.Step s z x a origin i acc acc
  | higher {row : responder.RecordRow} {o : Slice U8} {l : Usize} {acc : CutOf.Acc}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.zone = z) && (row.kind = responder.store.NS)) = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (strict : responder.names.strictly_below o row.owner o origin = ok true)
      (below : zones.below x a o row.owner = ok true)
      (labels : zones.labels o row.owner = ok l) (isBetter : CutOf.better acc l = true) :
      CutOf.Step s z x a origin i acc ⟨some i, l⟩

/-- The walk of `cut_of`'s loop from record row `i` with the best so far `acc`,
for zone `z` with origin at `origin` in the octets arena. -/
def CutOf (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (origin : Usize) : Usize → CutOf.Acc → Option Usize → Prop :=
  Fold s.records_len.val (CutOf.Step MI s z x a origin) CutOf.Acc.best

private theorem cut_of_step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (origin : Usize) (i : Usize) (acc : CutOf.Acc) (v : Option Usize)
    (hi : i.val < s.records_len.val) :
    responder.store.Server.cut_of_loop MI s z x a origin acc.best acc.labels i = ok v ↔
      ∃ acc', ∃ i1 : Usize, FoldPast (CutOf.Step MI s z x a origin) i acc acc' i1 (
        responder.store.Server.cut_of_loop MI s z x a origin acc'.best acc'.labels i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.cut_of_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨b1, l1⟩ := p
    obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
    rw [hi1] at hj
    have hj' := DnsEffect.Lib.ok_inj hj
    subst hj'
    refine ⟨⟨b1, l1⟩, i1, { step := ?_, succ := hi1v, rest := h }⟩
    by_cases hc : ((row.zone = z) && (row.kind = responder.store.NS)) = true
    · rw [ite_yes hc] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_iff.mp hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      obtain ⟨b2, hb2, hp⟩ := bind_ok_iff.mp hp
      by_cases hbb : (b && b2) = true
      · rw [ite_yes hbb] at hp
        have hbb' := hbb
        simp only [Bool.and_eq_true] at hbb'
        obtain ⟨hbt, hb2t⟩ := hbb'
        rw [hbt] at hb
        rw [hb2t] at hb2
        obtain ⟨l, hl, hp⟩ := bind_ok_iff.mp hp
        obtain ⟨bt, hbt', hp⟩ := bind_ok_iff.mp hp
        have hbe : bt = CutOf.better acc l := by
          obtain ⟨best, bl⟩ := acc
          cases best <;> exact (DnsEffect.Lib.ok_inj hbt').symm
        subst hbe
        cases hbe : CutOf.better acc l
        · rw [hbe, ite_no Bool.false_ne_true] at hp
          have e := DnsEffect.Lib.ok_inj hp
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact CutOf.Step.lower hrow hc ho hb hb2 hl hbe
        · rw [hbe, ite_yes rfl] at hp
          have e := DnsEffect.Lib.ok_inj hp
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact CutOf.Step.higher hrow hc ho hb hb2 hl hbe
      · rw [ite_no hbb] at hp
        have e := DnsEffect.Lib.ok_inj hp
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        exact CutOf.Step.notCut hrow hc ho hb hb2 hbb
    · rw [ite_no hc] at hp
      have e := DnsEffect.Lib.ok_inj hp
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact CutOf.Step.other hrow hc
  · rintro ⟨acc', j, hpast⟩
    have step := hpast.step; have hj := hpast.succ; have hf := hpast.rest
    have he : j = i1 := usize_eq (hj.trans hi1v.symm)
    subst he
    cases step with
    | other hrow hc =>
      simp only [hrow, bind_ok, ite_no hc, hi1]
      exact hf
    | notCut hrow hc ho hb hb2 hbb =>
      simp only [hrow, bind_ok, ite_yes hc, ho, hb, hb2, ite_no hbb, hi1]
      exact hf
    | @lower row o l acc hrow hc ho hb hb2 hl hbe =>
      obtain ⟨best, bl⟩ := acc
      cases best with
      | none =>
        simp only [CutOf.better] at hbe
        cases hbe
      | some _ =>
        simp only [CutOf.better] at hbe
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hb2, Bool.and_self, ↓reduceIte, hl, hbe,
          Bool.false_eq_true, hi1]
        exact hf
    | @higher row o l acc hrow hc ho hb hb2 hl hbe =>
      obtain ⟨best, bl⟩ := acc
      cases best <;> simp only [CutOf.better] at hbe <;>
        simp only [hrow, bind_ok, ite_yes hc, ho, hb, hb2, Bool.and_self, ↓reduceIte, hl, hbe,
          hi1] <;>
        exact hf

private theorem cut_of_stop (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (origin : Usize) (i : Usize) (acc : CutOf.Acc) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.cut_of_loop MI s z x a origin acc.best acc.labels i = ok acc.best := by
  rw [responder.store.Server.cut_of_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The walk of `cut_of`'s loop from record row 0 with no cut. -/
theorem cut_of_loop_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (origin : Usize) (v : Option Usize) :
    responder.store.Server.cut_of_loop MI s z x a origin none 0#usize 0#usize = ok v ↔
      CutOf MI s z x a origin 0#usize ⟨none, 0#usize⟩ v :=
  fold_effect _ _ _
    (fun acc i => responder.store.Server.cut_of_loop MI s z x a origin acc.best acc.labels i)
    (fun i acc v hi => cut_of_step MI s z x a origin i acc v hi)
    (fun i acc hi => cut_of_stop MI s z x a origin i acc hi) ⟨none, 0#usize⟩ 0#usize v

/-- The effect of `Server::cut_of`: zone row `z`'s origin, then the walk. -/
theorem cut_of_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize)
    (v : Option Usize) :
    responder.store.Server.cut_of MI s z x a = ok v ↔
      ∃ zr, responder.store.Server.zone MI s z = ok zr ∧
        CutOf MI s z x a zr.origin 0#usize ⟨none, 0#usize⟩ v := by
  unfold responder.store.Server.cut_of
  constructor
  · intro h
    obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
    exact ⟨zr, hzr, (cut_of_loop_effect MI s z x a zr.origin v).mp h⟩
  · rintro ⟨zr, hzr, h⟩
    rw [hzr, bind_ok]
    exact (cut_of_loop_effect MI s z x a zr.origin v).mpr h

end DnsEffect.Responder.Store


namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The walk of `cut_of`'s loop from record row `i` with the best so far `best`, `bl`. -/
theorem cut_of_loop_effect_from (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8)
    (a : Usize) (origin : Usize) (best : Option Usize) (bl i : Usize) (v : Option Usize) :
    responder.store.Server.cut_of_loop MI s z x a origin best bl i = ok v ↔
      CutOf MI s z x a origin i ⟨best, bl⟩ v :=
  fold_effect _ _ _
    (fun acc i => responder.store.Server.cut_of_loop MI s z x a origin acc.best acc.labels i)
    (fun i acc v hi => cut_of_step MI s z x a origin i acc v hi)
    (fun i acc hi => cut_of_stop MI s z x a origin i acc hi) ⟨best, bl⟩ i v

end DnsEffect.Responder.Store
