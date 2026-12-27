import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Queue
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Effect.Queued.Uses
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.OnTcp
import DnsEngine.Effect.Table.Uses
import DnsEngine.Effect.Table.QueueAny
import DnsEngine.Effect.Slots.Any
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Record.Clause.Idle

/-! # Closing an idle connection against `rfc/dns`

`close_if_idle_rfc`: `tick::Dns::close_if_idle` closes a TCP connection only
when `wake::Dns::outstanding` answers `false`: no queued output and no
transmission in flight is on the connection (`Dns.ClientSessionIdle`,
RFC 7766 6.2.3). The proof builds the statement through `IdleClosed`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineIdle

variable {L S A C Q P X : Std.Usize}

/-- `attemptOn` is `Route::is_tcp`'s answer on the transmission's route. -/
private theorem attemptOn_eq (key : Std.U64) (a : Attempt) :
    attemptOn key a = DnsEffect.Lib.routeIsTcp a.route key := by
  unfold attemptOn
  generalize a.route = r
  cases r <;> rfl

/-- Whether a queued output uses TCP connection `key`: what `Queued::uses`
answers (`uses_queuedUsesTcp`). It stays before `close_if_idle_rfc`: the
statement's case split on `Queued` is elaborated with this one's, and the
statement's pin records it. -/
def queuedUsesTcp (q : Queued) (key : Std.U64) : Bool :=
  match q with
  | .Query _ r _ _ _ => DnsEffect.Lib.routeIsTcp r key
  | _ => false

/-- `Queued::uses` answers `queuedUsesTcp`. -/
private theorem uses_queuedUsesTcp (key : Std.U64) (q : Queued) :
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test key q = ok (queuedUsesTcp q key) := by
  rw [DnsEffect.Table.uses_test key q]
  cases q with
  | Query h r i qu o => rw [DnsEffect.Lib.queued_uses_query, DnsEffect.Lib.route_is_tcp_eq]; rfl
  | Connect l r => rw [DnsEffect.Lib.queued_uses_connect]; rfl
  | Close k => rw [DnsEffect.Lib.queued_uses_close]; rfl
  | Failed h w => rw [DnsEffect.Lib.queued_uses_failed]; rfl

/-- The statement's query test is `queuedUsesTcp`. -/
private theorem queryOn_eq (key : Std.U64) (q : Queued) : queryOn key q = queuedUsesTcp q key := by
  cases q with
  | Query h r i qu o => cases r <;> rfl
  | _ => rfl

/-- `table::queue_any` on a queue holding `xs`, for a test that always
answers `pred`, read through `Table.queue_any_effect`. -/
private theorem queue_any_holds {T K : Type} {N : Std.Usize}
    (TestInst : table.Test K T) (test : K) (pred : T → Bool)
    (htest : ∀ x, TestInst.test test x = ok (pred x))
    (q : fictionet_core.queue.Queue T N) (xs : List T) (hh : QueueProofs.Holds q xs) :
    ∃ q', table.queue_any TestInst q test = ok (xs.any pred, q') ∧ QueueProofs.Holds q' xs := by
  obtain ⟨r, w⟩ := DnsEffect.Table.AnyWalk.total TestInst test hh (fun x _ => htest x)
  refine ⟨r.2, ?_, w.holds hh (fun x _ => htest x)⟩
  rw [(DnsEffect.Table.queue_any_effect TestInst q test _).mpr w, ← w.found hh (fun x _ => htest x)]

/-- A lookup with a live transmission on TCP connection `key`. -/
private def onKey (key : Std.U64) (p : Pending S A) : Bool :=
  (DnsEffect.Table.live p.attempts p.attempt_count).any
    (fun a => DnsEffect.Lib.routeIsTcp a.route key)

/-- No lookup has a transmission on connection `key` when `Slots::any` with
the `OnTcp` test answers false (`Slots.any_eq`). -/
private theorem slots_any_onTcp_false
    (lookups : slots.Slots (Pending S A) L) (key : Std.U64)
    (hlcnt : lookups.count.val ≤ L.val)
    (hfalse : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
      (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key = ok false) :
    attemptsOn lookups key = [] := by
  have hany := DnsEffect.Slots.any_eq (Pending.Insts.CoreMarkerCopy S A)
    (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key (onKey key)
    (fun p _ => DnsEffect.Table.onTcp_pending_test key p
      (fun a => DnsEffect.Lib.routeIsTcp a.route key)
      (fun a _ => DnsEffect.Lib.route_is_tcp_eq a.route key))
  have hpick := DnsEffect.Lib.ok_inj (hfalse.symm.trans hany)
  unfold attemptsOn liveLookups
  rw [List.flatMap_eq_nil_iff]
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨i, hi_rng, hsome⟩ := hp
  have hi_lt : i < lookups.count.val := List.mem_range.mp hi_rng
  split at hsome
  · rename_i hi_ord
    dsimp only at hsome
    split at hsome
    · rename_i hs_row
      simp only [Option.some.injEq] at hsome
      subst hsome
      have hpk : DnsEffect.Slots.picks lookups (onKey key) i = false := by
        cases hk : DnsEffect.Slots.picks lookups (onKey key) i with
        | false => rfl
        | true =>
          have hp := (DnsEffect.Slots.anyPicked_iff lookups (onKey key)).mpr ⟨i, hi_lt, hk⟩
          rw [← hpick] at hp; cases hp
      have hiL : i < L.val := by omega
      have hentry : DnsEffect.Slots.entryAt lookups i =
          some (lookups.rows.val[(lookups.order.val[i]'hi_ord).val]'hs_row) := by
        unfold DnsEffect.Slots.entryAt
        simp only [hiL, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ord,
          Option.getD_some, List.getElem?_eq_getElem hs_row]
      unfold DnsEffect.Slots.picks at hpk
      rw [hentry] at hpk
      simp only [Option.any_some] at hpk
      unfold onKey at hpk
      rw [List.filter_eq_nil_iff]
      intro a ha hrt
      rw [attemptOn_eq] at hrt
      exact List.any_eq_false.mp hpk a ha hrt
    · cases hsome
  · cases hsome

/-- RFC 7766 3 and 6.2.3: `tick::Dns::close_if_idle` closes a TCP connection only
when `wake::Dns::outstanding` returns `false`, which guarantees that the engine's
actual output queue (`queuedOnKey`) and in-flight lookup attempts
(`attemptsOnKey`) on that connection are both empty —
satisfying `Dns.ClientSessionIdle` over the real engine state rather than empty
placeholders. -/
theorem close_if_idle_rfc
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (closed : Bool)
    (self' : Dns L S A C Q P X)
    (outXs : List Queued)
    (hOut : QueueProofs.Holds self.output outXs)
    (hlcnt : self.lookups.count.val ≤ L.val)
    (hacnt : ∀ p ∈ (List.range self.lookups.count.val).filterMap (fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none), p.attempt_count.val ≤ A.val)
    (hclose : tick.Dns.close_if_idle self at_ = ok (closed, self'))
    (hcl : closed = true) :
    ∃ (hltC : at_.val < C.val) (self1 : Dns L S A C Q P X),
      let key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
      let qOnKey := outXs.filter fun q =>
        match q with
        | .Query _ (.Tcp k) _ _ _ => decide (k = key)
        | _ => false
      let tOnKey := ((List.range self.lookups.count.val).filterMap fun i =>
        if hi : i < self.lookups.order.val.length then
          let slot := (self.lookups.order.val[i]'hi).val
          if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
        else none).flatMap fun p =>
          (p.attempts.val.take p.attempt_count.val).filter fun a =>
            match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false
      wake.Dns.outstanding self key = ok (false, self1) ∧
      qOnKey = [] ∧ tOnKey = [] ∧
      (∀ (msgOfQ : Queued → Dns.Message) (msgOfT : Attempt → Dns.Message),
        Dns.ClientSessionIdle
          (qOnKey.map msgOfQ)
          (tOnKey.map msgOfT)) := by
  -- `hacnt` is part of the pinned statement; the proof does not need it.
  have _ := hacnt
  subst hcl
  have run := (DnsEffect.Tick.close_if_idle_effect self self' at_ true).mp hclose
  match run with
  | .closed (conn := conn) (s1 := s1) (read := read) (outstanding := outstanding) .. =>
    have hltC : at_.val < C.val := by scalar_tac
    have hconn : conn = self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC) :=
      DnsEffect.Lib.ok_inj (read.symm.trans (DnsEffect.Table.index_live self.connections at_ hltC))
    subst hconn
    set key := (self.connections.val[at_.val]'(by rw [self.connections.property]; exact hltC)).key
    have orun := (DnsEffect.Wake.outstanding_effect self key (false, s1)).mp outstanding
    cases orun with
    | @queued b q any scan =>
      obtain ⟨qO, hqO, -⟩ := queue_any_holds
        table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key (fun q => queuedUsesTcp q key)
        (uses_queuedUsesTcp key) self.output outXs hOut
      have hb := congrArg Prod.fst (DnsEffect.Lib.ok_inj (scan.symm.trans hqO))
      have hany : outXs.any (fun q => queuedUsesTcp q key) = false := hb.symm
      have no_queries : queriesOn outXs key = [] := by
        unfold queriesOn
        rw [List.filter_eq_nil_iff]
        intro x hx hpred
        rw [queryOn_eq] at hpred
        exact List.any_eq_false.mp hany x hx hpred
      exact ⟨hltC, { self with output := q }, (idle_closed_iff self _ key outXs).mpr
        (IdleClosed.of_nil outstanding no_queries (slots_any_onTcp_false self.lookups key hlcnt any))⟩

end DnsEngineIdle
