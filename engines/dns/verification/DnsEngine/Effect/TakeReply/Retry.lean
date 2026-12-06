import FictionetEngineDns
import DnsEngine.Effect.Dns.Pushed
import Queue
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.UsablePort
import DnsEngine.Effect.Lib.DnsNew
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Effect.Lib.ConfigUdpDelay
import DnsEngine.Lemmas.Resolver.Eligible
import DnsEngine.Lemmas.Resolver.Select
import DnsEngine.Record.Clause.Expire
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Cancel
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.RouteSame
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Tests
import DnsEngine.Effect.Table.DropWhere
import DnsEngine.Effect.Tick.ClearQueries
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Retry.RetryClassic
import DnsEngine.Effect.Retry.ConsumeAttempt

/-! # The rewrites of a lookup the reply step makes, one spec per function

Each `*_spec` below reads its function through that function's effect lemma
(`DnsEffect.Retry.spend_effect`, `restart_effect`, `retry_tcp_effect`, …). They describe exactly how the lookup row in
slot `slot` changes (as a structure update of the row it held) and that the
other rows, the lookup list and the other fields of the engine stay as they
were, apart from the output queue (`clearQueries`) and the credits (`spend`).

* `clear_queries_spec`, `restart_spec`, `spend_spec`;
* `retry_tcp_spec`, `retry_classic_spec` (`retryTcp`, `retryClassic`);
* `finish_spec`: the lookup leaves the list, its credits are returned. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyRetry

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem slot_lt (rows : Array (Pending S A) L) (slot : Std.Usize)
    (p : Pending S A) (hrow : rows.val[slot.val]? = some p) :
    slot.val < rows.val.length := by
  rcases Nat.lt_or_ge slot.val rows.val.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hrow; cases hrow

/-- The row in slot `slot`, read with `index_usize`. -/
theorem row_index (rows : Array (Pending S A) L) (slot : Std.Usize)
    (p : Pending S A) (hrow : rows.val[slot.val]? = some p) :
    slot.val < L.val ∧ Array.index_usize rows slot = ok p := by
  have hlt := slot_lt rows slot p hrow
  refine ⟨by rw [rows.property] at hlt; exact hlt, ?_⟩
  simp [Array.index_usize, Slice.index_usize, hrow]

theorem set_get (rows : Array (Pending S A) L) (slot : Std.Usize)
    (p v : Pending S A) (hrow : rows.val[slot.val]? = some p) :
    (Aeneas.Std.Array.set rows slot v).val[slot.val]? = some v := by
  have hlt := slot_lt rows slot p hrow
  have hltL : slot.val < L.val := by rw [rows.property] at hlt; exact hlt
  simp [Aeneas.Std.Array.set_val_eq, List.getElem?_set, hlt, hltL]

theorem set_set (rows : Array (Pending S A) L) (slot : Std.Usize)
    (v w : Pending S A) :
    Aeneas.Std.Array.set (Aeneas.Std.Array.set rows slot v) slot w =
      Aeneas.Std.Array.set rows slot w :=
  Aeneas.Std.Array.ext _ _ (by simp [Aeneas.Std.Array.set_val_eq])

/-- Reading back the row just written. -/
theorem index_set (rows : Array (Pending S A) L) (slot : Std.Usize)
    (v : Pending S A) (hsl : slot.val < L.val) :
    Array.index_usize (Aeneas.Std.Array.set rows slot v) slot = ok v := by
  have hlt : slot.val < rows.val.length := by rw [rows.property]; exact hsl
  have hget : (rows.val.set slot.val v)[slot.val]? = some v := by
    simp [List.getElem?_set, hlt, hsl]
  simp [Array.index_usize, Slice.index_usize, Aeneas.Std.Array.set_val_eq, hget, hsl]

/-- A transmission's test of an attempt always ends. -/
theorem transmission_test_total (t : table.Transmission) (a : Attempt) :
    ∃ b, table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test t a = ok b := by
  rw [DnsEffect.Table.transmission_attempt_test]
  by_cases hid : a.id = t.id
  · exact ⟨DnsEffect.Lib.routeSame a.route t.route, by
      simp only [hid, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        DnsEffect.Lib.route_same_eq]⟩
  · exact ⟨false, by simp [bne_iff_ne, hid]⟩

/-- The queued queries of a lookup's transmissions: the test is total. -/
theorem queued_test_total (p : Pending S A) (x : Queued) :
    ∃ b, Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p x = ok b := by
  cases x with
  | Query h route id q opt =>
    have htot := fun a => transmission_test_total (DnsEffect.Retry.consumeAttemptKey route id) a
    rw [DnsEffect.Tick.pending_test_query p h route id q opt
      (DnsEffect.Retry.consumeAttemptKey route id) (DnsEffect.Retry.consumeAttemptKey_route route id)
      (DnsEffect.Retry.consumeAttemptKey_id route id)]
    exact ⟨_, DnsEffect.Table.any_eq _ _ _ _ (fun a => Classical.choose (htot a))
      (fun a _ => Classical.choose_spec (htot a))⟩
  | Connect l r => exact ⟨false, DnsEffect.Tick.pending_test_connect p l r⟩
  | Close k => exact ⟨false, DnsEffect.Tick.pending_test_close p k⟩
  | Failed h w => exact ⟨false, DnsEffect.Tick.pending_test_failed p h w⟩

/-- `clearQueries`: only the output queue changes, and it stays a queue. -/
theorem clear_queries_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (_hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs) :
    ∃ q ys, tick.Dns.clear_queries self slot = ok { self with output := q } ∧
      QueueProofs.Holds q ys := by
  obtain ⟨-, hidx⟩ := row_index self.lookups.rows slot p hrow
  by_cases hz : p.attempt_count = 0#usize
  · exact ⟨self.output, xs, (DnsEffect.Tick.clear_queries_effect _ _ _).mpr (.none hidx hz), hout⟩
  · have htot := queued_test_total p
    have htest : ∀ x ∈ xs, (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A).test p x =
        ok (Classical.choose (htot x)) := fun x _ => Classical.choose_spec (htot x)
    obtain ⟨q', w⟩ := DnsEffect.Table.DropWalk.total
      (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A) p hout htest
    have hdrop := (DnsEffect.Table.drop_where_effect _ self.output p q').mpr w
    exact ⟨q', _, (DnsEffect.Tick.clear_queries_effect _ _ _).mpr (.dropped hidx hz hdrop),
      w.holds hout htest⟩

/-- `restart`: the row's transmissions are gone and it is due now. -/
theorem restart_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs) :
    ∃ q ys, retry.Dns.restart self slot =
      ok { self with
            output := q,
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot
                { p with attempt_count := 0#usize, next := self.now } } } ∧
      QueueProofs.Holds q ys := by
  obtain ⟨q, ys, hclr, hq⟩ := clear_queries_spec self slot p xs hrow hac hout
  have hidx := (row_index self.lookups.rows slot p hrow).2
  exact ⟨q, ys, (DnsEffect.Retry.restart_effect _ _ _).mpr (.run hclr hidx), hq⟩

/-- What `spend` of the row `p` in slot `slot` leaves: the row's work
`rem` and the engine's credits `cred`. -/
structure SpendPost (s : Dns L S A C Q P X) (slot : Std.Usize) (p : Pending S A)
    (rem : Std.U32) (cred : Std.U64) : Prop where
  ok_eq : retry.Dns.spend s slot =
    ok { s with
          client_credits := cred,
          lookups := { s.lookups with
            rows := Aeneas.Std.Array.set s.lookups.rows slot { p with remaining := rem } } }
  spent : 0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
    cred.val = s.client_credits.val - 2
  idle : p.remaining.val = 0 → rem = p.remaining ∧ cred = s.client_credits

/-- `spend`: one unit of the row's work and its two credits, when work is
left; nothing otherwise. -/
theorem spend_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ∃ rem cred, SpendPost self slot p rem cred := by
  have hidx := (row_index self.lookups.rows slot p hrow).2
  by_cases hpos : p.remaining > 0#u32
  · have hpv : 0 < p.remaining.val := by scalar_tac
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec
      (UScalar.sub_spec (x := p.remaining) (y := 1#u32) (by scalar_tac))
    obtain ⟨cred, hc, hcv⟩ := ok_of_spec
      (UScalar.sub_spec (x := self.client_credits) (y := 2#u64)
        (by have := hcred hpv; scalar_tac))
    exact ⟨rem, cred, {
      ok_eq := (DnsEffect.Retry.spend_effect _ _ _).mpr (.spent hidx hpos hrem hc)
      spent := fun _ => ⟨by simpa using hremv.1, by simpa using hcv.1⟩
      idle := fun h0 => absurd h0 (by omega) }⟩
  · have hz : p.remaining.val = 0 := by scalar_tac
    refine ⟨p.remaining, self.client_credits, {
      ok_eq := ?_, spent := fun h => absurd h (by omega), idle := fun _ => ⟨rfl, rfl⟩ }⟩
    rw [(DnsEffect.Retry.spend_effect _ _ _).mpr (.idle hidx hpos)]
    exact congrArg ok (DnsEffect.Lib.withRow_self self slot p hidx).symm

/-- The engine a retry leaves: the output queue `q`, the credits `cred` and
the row `v` in slot `slot`, the rest as in `s0`. -/
def retried (s0 : Dns L S A C Q P X) (slot : Std.Usize) (q : fictionet_core.queue.Queue Queued Q)
    (cred : Std.U64) (v : Pending S A) : Dns L S A C Q P X :=
  DnsEffect.Lib.withRow { s0 with output := q, client_credits := cred } slot v

/-- What a retry (`retryTcp`, `retryClassic`) of the row `p` in slot `slot`
leaves (`run` is the call): the output queue `q`, still a queue, the engine's
credits `cred`, and the row `row rem` in the slot, `rem` its work after
`spend`. -/
structure RetryOut (s0 : Dns L S A C Q P X) (slot : Std.Usize) (p : Pending S A)
    (row : Std.U32 → Pending S A) (run : Result (Dns L S A C Q P X)) : Type where
  q : fictionet_core.queue.Queue Queued Q
  ys : List Queued
  rem : Std.U32
  cred : Std.U64
  ok_eq : run = ok (retried s0 slot q cred (row rem))
  holds : QueueProofs.Holds q ys
  spent : 0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
    cred.val = s0.client_credits.val - 2
  idle : p.remaining.val = 0 → rem = p.remaining ∧ cred = s0.client_credits

section RetryOutReads
variable {s0 : Dns L S A C Q P X} {slot : Std.Usize} {p : Pending S A}
  {row : Std.U32 → Pending S A} {run : Result (Dns L S A C Q P X)}

/-- The row the retry leaves in the slot. -/
abbrev RetryOut.next (o : RetryOut s0 slot p row run) : Pending S A := row o.rem

/-- The engine the retry leaves. -/
abbrev RetryOut.state (o : RetryOut s0 slot p row run) : Dns L S A C Q P X :=
  retried s0 slot o.q o.cred o.next

/-- The retried row reads back from the slot. -/
theorem RetryOut.row_eq (o : RetryOut s0 slot p row run)
    (hrow : s0.lookups.rows.val[slot.val]? = some p) :
    o.state.lookups.rows.val[slot.val]? = some o.next :=
  set_get s0.lookups.rows slot p o.next hrow

end RetryOutReads

/-- `retryTcp`: the lookup asks again over TCP, now, at server `server` while
it is eligible over TCP (`DnsEngineRetry.tcpPref`). -/
theorem retry_tcp_spec (self : Dns L S A C Q P X)
    (slot server : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    Nonempty (RetryOut self slot p
      (fun rem => { p with
        attempt_count := 0#usize, next := self.now, tcp := true,
        preferred := DnsEngineRetry.tcpPref p server self.config.retry_limit,
        remaining := rem })
      (retry.Dns.retry_tcp self slot server)) := by
  obtain ⟨q, ys, hrs, hq⟩ := restart_spec self slot p xs hrow hac hout
  have hsl : slot.val < L.val := (row_index self.lookups.rows slot p hrow).1
  let p1 : Pending S A := { p with attempt_count := 0#usize, next := self.now }
  let s1 : Dns L S A C Q P X := { self with
    output := q,
    lookups := { self.lookups with rows := Aeneas.Std.Array.set self.lookups.rows slot p1 } }
  have hread1 : Array.index_usize s1.lookups.rows slot = ok p1 := index_set _ slot p1 hsl
  have helig : lookup.eligible (DnsEffect.Retry.retryTcpSwitched p1) server
      self.config.retry_limit = ok (DnsEngineRetry.tcpOk p server self.config.retry_limit) :=
    DnsEngineRetry.eligible_tcp p1 server self.config.retry_limit
  let p2 : Pending S A := DnsEffect.Retry.retryTcpRow p1
    (DnsEffect.Retry.retryTcpPreferred (DnsEngineRetry.tcpOk p server self.config.retry_limit) server)
  have hrow2 : (DnsEffect.Lib.withRow s1 slot p2).lookups.rows.val[slot.val]? = some p2 :=
    set_get s1.lookups.rows slot p1 p2 (set_get _ slot p p1 hrow)
  obtain ⟨rem, cred, sp⟩ := spend_spec (DnsEffect.Lib.withRow s1 slot p2) slot p2 hrow2 hcred
  have hpref := DnsEngineRetry.tcpPref_eq p server self.config.retry_limit
  refine ⟨{
    q := q, ys := ys, rem := rem, cred := cred, ok_eq := ?_, holds := hq,
    spent := sp.spent, idle := sp.idle }⟩
  rw [(DnsEffect.Retry.retry_tcp_effect _ _ _ _).mpr (.run hrs hread1 helig sp.ok_eq)]
  simp only [retried, DnsEffect.Lib.withRow, s1, p2, p1, DnsEffect.Retry.retryTcpRow,
    DnsEffect.Retry.retryTcpSwitched, hpref, set_set]
  try rfl

/-- `retryClassic`: the lookup asks again without OPT, in a new round, now. -/
theorem retry_classic_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    Nonempty (RetryOut self slot p
      (fun rem => { p with
        attempt_count := 0#usize, next := self.now, round_count := 0#usize,
        edns := false, preferred := none, remaining := rem })
      (retry.Dns.retry_classic self slot)) := by
  obtain ⟨q, ys, hrs, hq⟩ := restart_spec self slot p xs hrow hac hout
  have hsl : slot.val < L.val := (row_index self.lookups.rows slot p hrow).1
  let p1 : Pending S A := { p with attempt_count := 0#usize, next := self.now }
  let s1 : Dns L S A C Q P X := { self with
    output := q,
    lookups := { self.lookups with rows := Aeneas.Std.Array.set self.lookups.rows slot p1 } }
  have hread1 : Array.index_usize s1.lookups.rows slot = ok p1 := index_set _ slot p1 hsl
  let p2 : Pending S A := DnsEffect.Retry.classic p1
  have hrow2 : (DnsEffect.Lib.withRow s1 slot p2).lookups.rows.val[slot.val]? = some p2 :=
    set_get s1.lookups.rows slot p1 p2 (set_get _ slot p p1 hrow)
  obtain ⟨rem, cred, sp⟩ := spend_spec (DnsEffect.Lib.withRow s1 slot p2) slot p2 hrow2 hcred
  refine ⟨{
    q := q, ys := ys, rem := rem, cred := cred, ok_eq := ?_, holds := hq,
    spent := sp.spent, idle := sp.idle }⟩
  rw [(DnsEffect.Retry.retry_classic_effect _ _ _).mpr (.run hrs hread1 sp.ok_eq)]
  simp only [retried, DnsEffect.Lib.withRow, s1, p2, p1, DnsEffect.Retry.classic, set_set]
  try rfl

/-- `finish` of the lookup at list position `at_` in slot `slot`: it leaves
the lookup list (the other positions keep their order), its credits go back,
and the rows and the rest of the engine stay. -/
structure FinishSpec (s0 : Dns L S A C Q P X) (at_ : Std.Usize) (why : Failure)
    (p : Pending S A) (s' : Dns L S A C Q P X) : Prop where
  ok_eq : tick.Dns.finish s0 at_ why = ok s'
  now : s'.now = s0.now
  config : s'.config = s0.config
  rtts : s'.rtts = s0.rtts
  connections : s'.connections = s0.connections
  connection_count : s'.connection_count = s0.connection_count
  rows_eq : s'.lookups.rows = s0.lookups.rows
  count_pred : s'.lookups.count.val = s0.lookups.count.val - 1
  order_erase : s'.lookups.order.val.take s'.lookups.count.val =
    (s0.lookups.order.val.take s0.lookups.count.val).eraseIdx at_.val
  credits_sub : s'.client_credits.val = s0.client_credits.val - (2 * p.remaining.val + 1)
  output_holds : ∃ ys, QueueProofs.Holds s'.output ys

theorem finish_spec (self : Dns L S A C Q P X)
    (at_ slot : Std.Usize) (why : Failure) (p : Pending S A) (xs : List Queued)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hat : at_.val < self.lookups.count.val) (hcnt : self.lookups.count.val ≤ L.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 2 * p.remaining.val + 1 ≤ self.client_credits.val) :
    ∃ self', FinishSpec self at_ why p self' := by
  obtain ⟨hsl, hidx⟩ := row_index self.lookups.rows slot p hrow
  have htest := fun x (_ : x ∈ xs) => DnsEngineCancel.queryOf_test p.request.handle x
  obtain ⟨q, w⟩ := DnsEffect.Table.DropWalk.total
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued p.request.handle hout htest
  have hdrop := (DnsEffect.Table.drop_where_effect _ self.output _ q).mpr w
  have hq := w.holds hout htest
  set ys := xs.filter fun x => !DnsEngineCancel.queryOf x p.request.handle
  have hslL : slot < L := by scalar_tac
  have hcast : (UScalar.cast .U64 p.remaining).val = p.remaining.val := by scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := UScalar.cast .U64 p.remaining) (by scalar_tac))
  obtain ⟨cr, hcr, hcrv⟩ := ok_of_spec
    (UScalar.add_spec (x := i1) (y := 1#u64) (by scalar_tac))
  have hcrval : cr.val = 2 * p.remaining.val + 1 := by
    simp at hi1v hcrv; omega
  obtain ⟨s, hrm⟩ := DnsEngineCancel.remove_at_spec
    (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ hat hcnt
  obtain ⟨c2, hc2, hc2v⟩ := ok_of_spec
    (UScalar.sub_spec (x := self.client_credits) (y := cr) (by scalar_tac))
  obtain ⟨po⟩ := DnsEffect.Dns.push_named q ys hq
    (Queued.Failed p.request.handle why)
  match po with
  | { r := r, q' := q2, run := hpush, pushed := hcase } =>
  have henq : Dns.enqueue { self with client_credits := c2, output := q, lookups := s }
      (Queued.Failed p.request.handle why) =
        ok { self with output := q2, client_credits := c2, lookups := s } :=
    (DnsEffect.Dns.enqueue_effect _ _ _).mpr ⟨r, q2, hpush, rfl⟩
  refine ⟨{ self with output := q2, client_credits := c2, lookups := s }, {
    ok_eq := (DnsEffect.Tick.finish_effect _ _ _ _).mpr
      (.failed hslot hslL hidx hcrval hrm.ok_eq hc2 hdrop henq),
    now := rfl, config := rfl, rtts := rfl, connections := rfl,
    connection_count := rfl, rows_eq := hrm.rows_eq, count_pred := hrm.count_pred,
    order_erase := hrm.order_erase, credits_sub := ?_, output_holds := ?_ }⟩
  · show c2.val = _
    rw [hc2v.1, hcrval]
  · cases hcase with
    | stored _ _ h => exact ⟨_, h⟩
    | full _ _ h => exact ⟨ys, by show QueueProofs.Holds q2 ys; rw [h]; exact hq⟩

end DnsEngineTakeReplyRetry
