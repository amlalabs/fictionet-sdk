import FictionetEngineDns
import Queue
import DnsEngine.Effect.Config
import DnsEngine.Effect.Retry.Route
import DnsEngine.Effect.Cancel

/-! # The rewrites of a lookup the reply step makes, one spec per function

Each `*_spec` below unfolds only its own function's translation and uses the
specs of the functions it calls. They describe exactly how the lookup row in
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
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test
  by_cases hid : a.id = t.id
  · obtain ⟨b, hb⟩ := DnsEngineRetry.route_same_total a.route t.route
    exact ⟨b, by simp [hid, hb]⟩
  · exact ⟨false, by simp [bne_iff_ne, hid]⟩

/-- The queued queries of a lookup's transmissions: the test is total. -/
theorem queued_test_total (p : Pending S A) (hac : p.attempt_count.val ≤ A.val)
    (x : Queued) : ∃ b, Pending.Insts.Fictionet_engine_dnsTableTestQueued.test p x = ok b := by
  -- Any transmission the query names: the search through the attempts ends.
  have hany : ∀ t : table.Transmission, ∃ r, table.any_loop
      table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count
      t 0#usize = ok r := by
    intro t
    obtain ⟨r, hr, -⟩ := DnsEngineConfig.table_any_loop_spec
      table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count t
      (fun a => table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test t a = ok true)
      (fun a => by
        obtain ⟨b, hb⟩ := transmission_test_total t a
        exact ⟨b, hb, by rw [hb]; simp⟩)
      hac p.attempt_count.val 0#usize (by simp)
    exact ⟨r, hr⟩
  cases x with
  | Query h route id q opt =>
    unfold Pending.Insts.Fictionet_engine_dnsTableTestQueued.test table.any
    exact hany _
  | Connect l r => exact ⟨false, rfl⟩
  | Close k => exact ⟨false, rfl⟩
  | Failed h w => exact ⟨false, rfl⟩

/-- `clearQueries`: only the output queue changes, and it stays a queue. -/
theorem clear_queries_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs) :
    ∃ q ys, tick.Dns.clear_queries self slot = ok { self with output := q } ∧
      QueueProofs.Holds q ys := by
  obtain ⟨-, hidx⟩ := row_index self.lookups.rows slot p hrow
  unfold tick.Dns.clear_queries
  by_cases hz : p.attempt_count = 0#usize
  · refine ⟨self.output, xs, ?_, hout⟩
    simp [hidx, hz]
  · have htot := queued_test_total p hac
    let pred : Queued → Bool := fun x => Classical.choose (htot x)
    have htest : ∀ x, (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A).test p x =
        ok (pred x) := fun x => Classical.choose_spec (htot x)
    obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_loop_spec
      (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A) p pred htest xs.length
      self.output.len self.output xs [] hout.1 rfl (by simpa using hout)
    have hdrop : table.drop_where (Pending.Insts.Fictionet_engine_dnsTableTestQueued S A)
        self.output p = ok q' := by
      unfold table.drop_where
      simpa [fictionet_core.queue.Queue.impl.len] using hq'
    refine ⟨q', _, ?_, hh'⟩
    have hne : (p.attempt_count != 0#usize) = true := by simp [bne_iff_ne, hz]
    simp only [hidx, bind_ok, bind_tc_ok, hne, ↓reduceIte, hdrop]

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
  refine ⟨q, ys, ?_, hq⟩
  unfold retry.Dns.restart
  have hidx := (row_index self.lookups.rows slot p hrow).2
  simp only [hclr, bind_ok, bind_tc_ok, Array.index_mut_usize, hidx]
  try rfl

/-- `spend`: one unit of the row's work and its two credits, when work is
left; nothing otherwise. -/
theorem spend_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ∃ rem cred, retry.Dns.spend self slot =
      ok { self with
            client_credits := cred,
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot { p with remaining := rem } } } ∧
      (0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
        cred.val = self.client_credits.val - 2) ∧
      (p.remaining.val = 0 → rem = p.remaining ∧ cred = self.client_credits) := by
  unfold retry.Dns.spend
  have hidx := (row_index self.lookups.rows slot p hrow).2
  have hmut : Array.index_mut_usize self.lookups.rows slot =
      ok (p, Aeneas.Std.Array.set self.lookups.rows slot) := by
    simp [Array.index_mut_usize, hidx]
  rw [hmut]
  simp only [bind_tc_ok, bind_ok]
  by_cases hpos : p.remaining > 0#u32
  · have hpv : 0 < p.remaining.val := by scalar_tac
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec
      (UScalar.sub_spec (x := p.remaining) (y := 1#u32) (by scalar_tac))
    obtain ⟨cred, hc, hcv⟩ := ok_of_spec
      (UScalar.sub_spec (x := self.client_credits) (y := 2#u64)
        (by have := hcred hpv; scalar_tac))
    refine ⟨rem, cred, ?_, ⟨fun _ => ⟨by simpa using hremv.1, by simpa using hcv.1⟩, fun h0 => absurd h0 (by omega)⟩⟩
    show (if p.remaining > 0#u32 then do
        let i ← p.remaining - 1#u32
        let i1 ← self.client_credits - 2#u64
        ok { self with
              client_credits := i1,
              lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot { p with remaining := i } } }
      else ok { self with
                lookups := { self.lookups with
                  rows := Aeneas.Std.Array.set self.lookups.rows slot p } }) = _
    simp only [hpos, ↓reduceIte, hrem, hc, bind_tc_ok, bind_ok]
  · have hz : p.remaining.val = 0 := by scalar_tac
    refine ⟨p.remaining, self.client_credits, ?_, ⟨fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩⟩⟩
    show (if p.remaining > 0#u32 then do
        let i ← p.remaining - 1#u32
        let i1 ← self.client_credits - 2#u64
        ok { self with
              client_credits := i1,
              lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot { p with remaining := i } } }
      else ok { self with
                lookups := { self.lookups with
                  rows := Aeneas.Std.Array.set self.lookups.rows slot p } }) = _
    simp only [hpos, ↓reduceIte]

/-- `retryTcp`: the lookup asks again over TCP, now, at server `server` while
it is eligible over TCP (`DnsEngineRetry.tcpPref`). -/
theorem retry_tcp_spec (self : Dns L S A C Q P X)
    (slot server : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ∃ q ys rem cred, retry.Dns.retry_tcp self slot server =
      ok { self with
            output := q,
            client_credits := cred,
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot
                { p with
                  attempt_count := 0#usize, next := self.now, tcp := true,
                  preferred := DnsEngineRetry.tcpPref p server self.config.retry_limit,
                  remaining := rem } } } ∧
      QueueProofs.Holds q ys ∧
      (0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
        cred.val = self.client_credits.val - 2) ∧
      (p.remaining.val = 0 → rem = p.remaining ∧ cred = self.client_credits) := by
  obtain ⟨q, ys, hrs, hq⟩ := restart_spec self slot p xs hrow hac hout
  let p1 : Pending S A := { p with attempt_count := 0#usize, next := self.now }
  let p2 : Pending S A := { p1 with tcp := true, preferred := DnsEngineRetry.tcpPref p server self.config.retry_limit }
  have hrow1 := set_get self.lookups.rows slot p p1 hrow
  have hrow2 := set_get (Aeneas.Std.Array.set self.lookups.rows slot p1) slot p1 p2 hrow1
  let self2 : Dns L S A C Q P X :=
    { self with
      output := q,
      lookups := { self.lookups with
        rows := Aeneas.Std.Array.set (Aeneas.Std.Array.set self.lookups.rows slot p1) slot p2 } }
  obtain ⟨rem, cred, hsp, _hr2⟩ := spend_spec self2 slot p2 hrow2 hcred; obtain ⟨h1, h2⟩ := _hr2
  refine ⟨q, ys, rem, ⟨cred, ?_, hq, ⟨h1, h2⟩⟩⟩
  have hsl : slot.val < L.val := (row_index self.lookups.rows slot p hrow).1
  rw [DnsEngineRetry.retry_tcp_eq self slot server hsl, hrs, bind_ok]
  have hget : (Aeneas.Std.Array.set self.lookups.rows slot p1).val[slot.val]'(by
      rw [(Aeneas.Std.Array.set self.lookups.rows slot p1).property]; exact hsl) = p1 := by
    simp [Aeneas.Std.Array.set_val_eq]
  refine (congrArg (fun s => retry.Dns.spend s slot) ?_).trans (hsp.trans ?_)
  · simp [Aeneas.Std.Array.set_val_eq, self2, p2, p1]
    rfl
  · simp only [self2, p2, p1, set_set]
    try rfl

/-- `retryClassic`: the lookup asks again without OPT, in a new round, now. -/
theorem retry_classic_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ∃ q ys rem cred, retry.Dns.retry_classic self slot =
      ok { self with
            output := q,
            client_credits := cred,
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot
                { p with
                  attempt_count := 0#usize, next := self.now, round_count := 0#usize,
                  edns := false, preferred := none, remaining := rem } } } ∧
      QueueProofs.Holds q ys ∧
      (0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
        cred.val = self.client_credits.val - 2) ∧
      (p.remaining.val = 0 → rem = p.remaining ∧ cred = self.client_credits) := by
  obtain ⟨q, ys, hrs, hq⟩ := restart_spec self slot p xs hrow hac hout
  let p1 : Pending S A := { p with attempt_count := 0#usize, next := self.now }
  let p2 : Pending S A := { p1 with round_count := 0#usize, edns := false, preferred := none }
  have hrow1 := set_get self.lookups.rows slot p p1 hrow
  have hrow2 := set_get (Aeneas.Std.Array.set self.lookups.rows slot p1) slot p1 p2 hrow1
  let self2 : Dns L S A C Q P X :=
    { self with
      output := q,
      lookups := { self.lookups with
        rows := Aeneas.Std.Array.set (Aeneas.Std.Array.set self.lookups.rows slot p1) slot p2 } }
  obtain ⟨rem, cred, hsp, _hr1⟩ := spend_spec self2 slot p2 hrow2 hcred; obtain ⟨h1, h2⟩ := _hr1
  refine ⟨q, ys, rem, ⟨cred, ?_, hq, ⟨h1, h2⟩⟩⟩
  unfold retry.Dns.retry_classic
  have hsl : slot.val < L.val := (row_index self.lookups.rows slot p hrow).1
  simp only [hrs, bind_ok, bind_tc_ok, Array.index_mut_usize, index_set _ slot _ hsl]
  refine (congrArg (fun s => retry.Dns.spend s slot) ?_).trans (hsp.trans ?_)
  · rfl
  · simp only [self2, p2, p1, set_set]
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
  obtain ⟨q, hdrop, hq⟩ := DnsEngineCancel.drop_where_spec
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued p.request.handle
    (fun x => DnsEngineCancel.queryOf x p.request.handle)
    (DnsEngineCancel.queryOf_test p.request.handle) self.output xs hout
  set ys := xs.filter fun x => !DnsEngineCancel.queryOf x p.request.handle
  have hslL : slot < L := by scalar_tac
  have hcast : (UScalar.cast .U64 p.remaining).val = p.remaining.val := by scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := UScalar.cast .U64 p.remaining) (by scalar_tac))
  obtain ⟨cr, hcr, hcrv⟩ := ok_of_spec
    (UScalar.add_spec (x := i1) (y := 1#u64) (by scalar_tac))
  have hcrval : cr.val = 2 * p.remaining.val + 1 := by
    simp at hi1v hcrv; omega
  obtain ⟨s, _hrm⟩ := DnsEngineCancel.remove_at_spec
    (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ hat hcnt
  have hs := _hrm.ok_eq; have hsrows := _hrm.rows_eq; have hscnt := _hrm.count_pred; have hsord := _hrm.order_erase
  obtain ⟨c2, hc2, hc2v⟩ := ok_of_spec
    (UScalar.sub_spec (x := self.client_credits) (y := cr) (by scalar_tac))
  obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q ys hq
    (Queued.Failed p.request.handle why)
  refine ⟨{ self with output := q2, client_credits := c2, lookups := s }, {
    ok_eq := ?_, now := rfl, config := rfl, rtts := rfl, connections := rfl,
    connection_count := rfl, rows_eq := hsrows, count_pred := hscnt, order_erase := hsord,
    credits_sub := ?_, output_holds := ?_ }⟩
  · unfold tick.Dns.finish Dns.enqueue
    simp only [hslot, bind_ok, bind_tc_ok, hslL, ↓reduceIte, hidx, lift, hi1, hcr, hs, hc2,
      hdrop, hpush]
    try rfl
  · show c2.val = _
    rw [hc2v.1, hcrval]
  · rcases hcase with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact ⟨_, h⟩
    · exact ⟨ys, by show QueueProofs.Holds q2 ys; rw [h]; exact hq⟩

end DnsEngineTakeReplyRetry
