import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Queue
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.RouteIsTcp
import DnsEngine.Effect.Lib.QueuedUses
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Tests
import DnsEngine.Effect.Table.QueueAny
import DnsEngine.Effect.Slots.Any
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Effect.IdleFacts

/-! # DNS engine idle connection closing against `rfc/dns`

The top theorem connects the Aeneas translation of `engines/dns/src/tick.rs` and
`engines/dns/src/wake.rs` directly to `DnsProtoSpec` (RFC 7766 6.2.3).

* `close_if_idle_rfc`: `tick::Dns::close_if_idle` only closes a TCP connection
  when `wake::Dns::outstanding` is false (no queued outputs or in-flight
  transmissions: `Dns.ClientSessionIdle`, RFC 7766 6.2.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineIdle

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

/-- Whether a route refers to TCP connection `key`. -/
def routeIsTcp (r : Route) (key : Std.U64) : Bool :=
  match r with
  | .Udp _ _ => false
  | .Tcp own => decide (own = key)

/-- Whether a queued output refers to TCP connection `key`. -/
def queuedUsesTcp (q : Queued) (key : Std.U64) : Bool :=
  match q with
  | .Query _ r _ _ _ => routeIsTcp r key
  | _ => false

/-- Queued outputs referencing TCP connection `key`. -/
def queuedOnKey (outXs : List Queued) (key : Std.U64) : List Queued :=
  outXs.filter (fun q => queuedUsesTcp q key)

/-- Active pending lookups in `slots` (those indexed by `0 .. count - 1` with valid slot `< L`). -/
def activeLookups (lookups : slots.Slots (Pending S A) L) : List (Pending S A) :=
  (List.range lookups.count.val).filterMap fun i =>
    if hi : i < lookups.order.val.length then
      let slot := (lookups.order.val[i]'hi).val
      if hs : slot < lookups.rows.val.length then some (lookups.rows.val[slot]'hs) else none
    else none

/-- In-flight attempts across active lookups referencing TCP connection `key`. -/
def attemptsOnKey (lookups : slots.Slots (Pending S A) L) (key : Std.U64) :
    List Attempt :=
  (activeLookups lookups).flatMap fun p =>
    (p.attempts.val.take p.attempt_count.val).filter (fun a => routeIsTcp a.route key)

/-- `table::queue_any` on a queue holding `xs`, for a test that always
answers `pred`, read through `Table.queue_any_effect`. -/
private theorem table_queue_any_spec {T K : Type} {N : Std.Usize}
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

private theorem routeIsTcp_eq (r : Route) (key : Std.U64) :
    routeIsTcp r key = DnsEffect.Lib.routeIsTcp r key := by
  cases r <;> rfl

/-- No lookup has a transmission on connection `key` when `Slots::any` with
the `OnTcp` test answers false (`Slots.any_eq`). -/
private theorem slots_any_onTcp_false
    (lookups : slots.Slots (Pending S A) L) (key : Std.U64)
    (hlcnt : lookups.count.val ≤ L.val)
    (hfalse : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
      (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key = ok false) :
    attemptsOnKey lookups key = [] := by
  have hany := DnsEffect.Slots.any_eq (Pending.Insts.CoreMarkerCopy S A)
    (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) lookups key (onKey key)
    (fun p _ => DnsEffect.Table.onTcp_pending_test key p
      (fun a => DnsEffect.Lib.routeIsTcp a.route key)
      (fun a _ => DnsEffect.Lib.route_is_tcp_eq a.route key))
  have hpick := DnsEffect.Lib.ok_inj (hfalse.symm.trans hany)
  unfold attemptsOnKey activeLookups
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
      rw [routeIsTcp_eq] at hrt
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
      obtain ⟨qO, hqO, -⟩ := table_queue_any_spec
        table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key
        (fun q : Queued => queuedUsesTcp q key)
        (fun q => (DnsEffect.Table.uses_test key q).trans (by
          cases q with
          | Query h r i qu o =>
            rw [DnsEffect.Lib.queued_uses_query, DnsEffect.Lib.route_is_tcp_eq]
            cases r <;> rfl
          | Connect l r => rw [DnsEffect.Lib.queued_uses_connect]; rfl
          | Close k => rw [DnsEffect.Lib.queued_uses_close]; rfl
          | Failed h w => rw [DnsEffect.Lib.queued_uses_failed]; rfl))
        self.output outXs hOut
      have hb := congrArg Prod.fst (DnsEffect.Lib.ok_inj (scan.symm.trans hqO))
      have hOutAny : outXs.any (fun q => queuedUsesTcp q key) = false := hb.symm
      have hOutNil : queuedOnKey outXs key = [] := by
        unfold queuedOnKey
        rw [List.filter_eq_nil_iff]
        intro x hx hpred
        exact List.any_eq_false.mp hOutAny x hx hpred
      have hAttNil : attemptsOnKey self.lookups key = [] :=
        slots_any_onTcp_false self.lookups key hlcnt any
      have hOutNil' : (outXs.filter fun q =>
          match q with
          | .Query _ (.Tcp k) _ _ _ => decide (k = key)
          | _ => false) = [] := by
        have heq : (fun q : Queued =>
            match q with
            | .Query _ (.Tcp k) _ _ _ => decide (k = key)
            | _ => false) = (fun q => queuedUsesTcp q key) := by
          funext q; cases q with
          | Query _ r _ _ _ => cases r <;> rfl
          | _ => rfl
        rw [heq]; exact hOutNil
      have heqR : ∀ r : Route, (match r with | .Tcp k => decide (k = key) | .Udp _ _ => false) =
          routeIsTcp r key := fun r => by cases r <;> rfl
      have hAttNil' : (((List.range self.lookups.count.val).filterMap fun i =>
          if hi : i < self.lookups.order.val.length then
            let slot := (self.lookups.order.val[i]'hi).val
            if hs : slot < self.lookups.rows.val.length then some (self.lookups.rows.val[slot]'hs) else none
          else none).flatMap fun p =>
            (p.attempts.val.take p.attempt_count.val).filter fun a =>
              match a.route with | .Tcp k => decide (k = key) | .Udp _ _ => false) = [] := by
        simpa [heqR, attemptsOnKey, activeLookups] using hAttNil
      exact ⟨hltC, { self with output := q }, (idleClosed_iff self _ key outXs).mp
        (IdleClosed.of_nil outstanding hOutNil' hAttNil')⟩

end DnsEngineIdle
