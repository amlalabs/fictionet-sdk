import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.CloseRow
import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import Pool
import RttProofs
import TcpProtoSpec
import TcpSegmentRfc
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ReceiveMss
import TcpLayer.Effect.Arrive.SendMssFor
import TcpLayer.Effect.Icmp.IcmpErrorWithQuote
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Icmp.Reading
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.User.CloseRefusal
import TcpLayer.Lemmas.User.SeatIssShape
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.Conn.Derive.StateEq
import TcpLayer.Effect.Tcp.ConnectConflictsLoop
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.OweChallengeAck
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.SetHopLimit
import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.Conn.Unblocked
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Conn.UrgentRemaining
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Effect.Output.BackoffWaitingFirst
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Options
import Library
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.Arrive.SampleOwnClock
import TcpLayer.Effect.Conn.SendingFinAt
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.Reset

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)


namespace OfferWakeInternal

theorem ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = Result.ok b) : a = b := by
  have := congrArg Result.match h
  simpa using this

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = Result.ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = Result.ok b) : ∃ a, x = Result.ok a ∧ f a = Result.ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok b := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok b := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)


end OfferWakeInternal

open OfferWakeInternal

/-- The scan read exactly, from index `i` with every earlier active run
ending below the FIN: the row unchanged when no active run reaches `at_`;
else, at the first active run `run` reaching it, either that run starts
below `at_` and is cut at it (the FIN kept, the later runs dropped), or it
starts at or after `at_` and it and the later runs are dropped (no FIN kept,
the cold summary refreshed). -/
private theorem hold_fin_loop_exact {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∀ (fuel : Nat) (i : Usize), c.early.len.val - i.val ≤ fuel →
      (∀ k (h : k < (lwE.view c.early.rows).length), k < i.val →
        ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) →
      ∃ c', holdFinLoop iR iM eR eM c at_ i = ok c' ∧
        ((c' = c ∧ ∀ k (h : k < (lwE.view c.early.rows).length), k < c.early.len.val →
            ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∨
          ∃ (index : Usize) (run : assemble.Run),
            index.val < c.early.len.val ∧ (lwE.view c.early.rows).val[index.val]? = some run ∧
            at_.val ≤ run.end.val ∧
            (∀ k (h : k < (lwE.view c.early.rows).length), k < index.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∧
            ((run.start.val < at_.val ∧ ∃ (tbl : E) (n : Usize), n.val = index.val + 1 ∧
                (lwE.view tbl).val =
                  (lwE.view c.early.rows).val.set index.val { run with «end» := at_ } ∧
                c' = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n }) ∨
              (at_.val ≤ run.start.val ∧ ∃ mask : U8,
                conn.Conn.refresh_cold_mask iR iM eR eM
                  { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := index } =
                    ok c' ∧
                c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i left before
    have done : ¬ i < c.early.len := fun h => by
      have : i.val < c.early.len.val := h
      omega
    refine ⟨c, ?_, Or.inl ⟨rfl, fun k h hk => before k h (by omega)⟩⟩
    unfold holdFinLoop arrive.Conn.hold_fin_loop
    rw [ite_eq_right done]
  | succ fuel ih =>
    intro i left before
    by_cases live : i < c.early.len
    · have below : i.val < c.early.len.val := live
      obtain ⟨r, hr, selected⟩ := ok_of_spec
        (Slice.index_usize_spec (lwE.view c.early.rows) i (by omega))
      have hget : (lwE.view c.early.rows).val[i.val]? = some r := by
        rw [selected]
        exact List.getElem?_eq_getElem _
      have bound := c.early.len.hBounds
      have one : (1#usize : Usize).val = 1 := rfl
      obtain ⟨j, step, index⟩ := ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          rw [UScalar.max_def]
          omega))
      by_cases reach : r.end >= at_
      · have reach' : at_.val ≤ r.end.val := reach
        by_cases starts : r.start < at_
        · have starts' : r.start.val < at_.val := starts
          obtain ⟨back, hmut, hback⟩ := lwE.as_mut c.early.rows
          refine ⟨{ c with incarnation.recv_cold.early_fin := at_, early.rows := back (Slice.set (lwE.view c.early.rows) i { r with «end» := at_ }), early.len := j }, ?_,
            Or.inr ⟨i, r, below, hget, reach', before, Or.inl ⟨starts',
              back (Slice.set (lwE.view c.early.rows) i { r with «end» := at_ }), j, index, ?_, rfl⟩⟩⟩
          · unfold holdFinLoop arrive.Conn.hold_fin_loop
            simp only [live, reach, starts, ↓reduceIte, lwE.as_ref, bind_ok, hr, hmut,
              uncurry_apply_pair, Slice.index_mut_usize, bind_tc_ok, step]
          · rw [hback _ (Slice.set_length _ _ _), Slice.set_val_eq]
        · have starts' : at_.val ≤ r.start.val := by
            have : ¬ r.start.val < at_.val := starts
            omega
          obtain ⟨mask, refreshed⟩ := refresh_cold_mask_eq iR iM eR eM
            { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := i }
          refine ⟨_, ?_, Or.inr ⟨i, r, below, hget, reach', before, Or.inr ⟨starts', mask,
            refreshed, rfl⟩⟩⟩
          unfold holdFinLoop arrive.Conn.hold_fin_loop
          simp only [live, reach, starts, ↓reduceIte, lwE.as_ref, bind_ok, hr]
          exact refreshed
      · have short : r.end.val < at_.val := by
          have : ¬ at_.val ≤ r.end.val := reach
          omega
        obtain ⟨c', run, cases⟩ := ih j (by omega) (by
          intro k h hk
          by_cases earlier : k < i.val
          · exact before k h earlier
          · have same : k = i.val := by omega
            subst same
            rw [← selected]
            exact short)
        refine ⟨c', ?_, cases⟩
        unfold holdFinLoop arrive.Conn.hold_fin_loop
        simp only [live, reach, ↓reduceIte, lwE.as_ref, bind_ok, hr, step]
        exact run
    · have done : ¬ i.val < c.early.len.val := live
      refine ⟨c, ?_, Or.inl ⟨rfl, fun k h hk => before k h (by omega)⟩⟩
      unfold holdFinLoop arrive.Conn.hold_fin_loop
      rw [ite_eq_right live]

/-- `hold_fin` succeeds whenever the run table's length fits its storage,
and keeps the state. -/
theorem hold_fin_returns {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∃ next, arrive.Conn.hold_fin bR bM eR eM c at_ = ok next ∧ next.state = c.state := by
  unfold arrive.Conn.hold_fin
  split
  · exact ⟨_, rfl, rfl⟩
  · obtain ⟨c', run, cases⟩ := hold_fin_loop_exact bR bM lwE c at_ fits c.early.len.val 0#usize
      (Nat.sub_le _ _) (fun k _ hk => by have zero : (0#usize : Usize).val = 0 := rfl; omega)
    refine ⟨c', run, ?_⟩
    rcases cases with ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ <;> rfl

/-- **`hold_fin` read exactly.** A FIN at `at_` at or below RCV.NXT, at or past
the window's edge, at or after a kept FIN, or past every active held run
leaves the row unchanged. Otherwise, at the first active run `run` that
reaches `at_` (every earlier one ends below it): when `run` starts below
`at_`, it is cut at `at_`, the later runs dropped and the FIN kept at `at_`;
when it starts at or after `at_`, it and the later runs are dropped, no FIN
is kept (`FAR`) and the cold summary is refreshed. -/
theorem hold_fin_exact {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∃ final, arrive.Conn.hold_fin iR iM eR eM c at_ = ok final ∧
      ((final = c ∧
          (at_.val ≤ c.incarnation.recv.next.val ∨ c.incarnation.recv.edge.val ≤ at_.val ∨
            (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
              c.incarnation.recv_cold.early_fin.val ≤ at_.val) ∨
            ∀ k (h : k < (lwE.view c.early.rows).length), k < c.early.len.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val)) ∨
        (c.incarnation.recv.next.val < at_.val ∧ at_.val < c.incarnation.recv.edge.val ∧
          ¬ (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
              c.incarnation.recv_cold.early_fin.val ≤ at_.val) ∧
          ∃ (index : Usize) (run : assemble.Run),
            index.val < c.early.len.val ∧ (lwE.view c.early.rows).val[index.val]? = some run ∧
            at_.val ≤ run.end.val ∧
            (∀ k (h : k < (lwE.view c.early.rows).length), k < index.val →
              ((lwE.view c.early.rows).val[k]'h).end.val < at_.val) ∧
            ((run.start.val < at_.val ∧ ∃ (tbl : E) (n : Usize), n.val = index.val + 1 ∧
                (lwE.view tbl).val =
                  (lwE.view c.early.rows).val.set index.val { run with «end» := at_ } ∧
                final = { c with incarnation.recv_cold.early_fin := at_, early.rows := tbl, early.len := n }) ∨
              (at_.val ≤ run.start.val ∧ ∃ mask : U8,
                conn.Conn.refresh_cold_mask iR iM eR eM
                  { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := index } =
                    ok final ∧
                final = { c with incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index })))) := by
  obtain ⟨final, run, _⟩ := hold_fin_returns iR iM lwE c at_ fits
  refine ⟨final, run, ?_⟩
  unfold arrive.Conn.hold_fin at run
  split at run
  · rename_i cond
    obtain rfl := ok_inj run
    left
    refine ⟨rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cond
    rcases cond with (low | high) | ⟨above, below⟩
    · exact Or.inl low
    · exact Or.inr (Or.inl high)
    · exact Or.inr (Or.inr (Or.inl ⟨above, below⟩))
  · rename_i cond
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or] at cond
    obtain ⟨⟨low, high⟩, notKept⟩ := cond
    have low' : c.incarnation.recv.next.val < at_.val := by
      have : ¬ at_.val ≤ c.incarnation.recv.next.val := low
      omega
    have high' : at_.val < c.incarnation.recv.edge.val := by
      have : ¬ c.incarnation.recv.edge.val ≤ at_.val := high
      omega
    have notKept' : ¬ (c.incarnation.recv.next.val ≤ c.incarnation.recv_cold.early_fin.val ∧
        c.incarnation.recv_cold.early_fin.val ≤ at_.val) := fun ⟨a, b⟩ => notKept ⟨a, b⟩
    obtain ⟨c', run', cases⟩ := hold_fin_loop_exact iR iM lwE c at_ fits c.early.len.val 0#usize
      (Nat.sub_le _ _) (fun k _ hk => by have zero : (0#usize : Usize).val = 0 := rfl; omega)
    have run'' : holdFinLoop iR iM eR eM c at_ 0#usize = ok final := run
    rw [run'] at run''
    obtain rfl := ok_inj run''
    rcases cases with ⟨same, absent⟩ | scanned
    · exact Or.inl ⟨same, Or.inr (Or.inr (Or.inr absent))⟩
    · exact Or.inr ⟨low', high', notKept', scanned⟩

#print axioms hold_fin_cases
#print axioms hold_fin_returns
#print axioms hold_fin_exact

/-- A successful cold-mask refresh changes only its summary byte. -/
theorem refresh_cold_mask_result {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (run : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    ∃ mask : U8, c' = { c with incarnation.cold_mask := mask } := by
  obtain ⟨mask, selected⟩ := refresh_cold_mask_eq iR iM eR eM c
  rw [selected] at run
  exact ⟨mask, (ok_inj run).symm⟩

private theorem refresh_has_report_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.refresh_has_report iR iM eR eM c =
      ok { c with reports :=
        { c.reports with pending :=
            ((((!(match c.reports.close with | .None => true | _ => false) ||
              c.reports.urgent) || c.reports.icmp.active) || c.reports.r1) ||
              decide (c.reports.abandoned > 0#u64)) } } := by
  simp only [conn.Conn.refresh_has_report_eq]
  cases c.reports.close <;> simp

theorem close_row_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM c = ok c') :
    c'.incarnation.state = .Closed ∧
    c'.incarnation.retrans = { c.incarnation.retrans with first_handoff := .None } ∧
    c'.reports = c.reports := by
  rw [TcpEffect.close_row_eq] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

/-- `owe_keep_alive` updates only the keep-alive flag and its clock, the ACK flag
and the timers (a delayed ACK owed now). -/
theorem owe_keep_alive_update {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (run : alive.Conn.owe_keep_alive iR iM eR eM row now = ok after) :
    ∃ owed kaFrom ackOwed timers,
      after = { row with incarnation := { row.incarnation with
        keep_alive_owed := owed, keep_alive_from := kaFrom, ack_owed := ackOwed,
        timers := timers } } := by
  cases (TcpEffect.owe_keep_alive_effect iR iM eR eM row now after).mp run with
  | owed => exact ⟨.Owed, row.incarnation.keep_alive_from, row.incarnation.ack_owed,
      row.incarnation.timers, rfl⟩
  | owedAck => exact ⟨.Owed, row.incarnation.keep_alive_from, true, _, rfl⟩
  | restart => exact ⟨row.incarnation.keep_alive_owed, now, row.incarnation.ack_owed,
      row.incarnation.timers, rfl⟩

/-- Rearming idle updates only the timer bundle and the two idle deadlines. -/
theorem arm_idle_update {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E)
    (run : alive.Conn.arm_idle iR iM eR eM row = ok after) :
    ∃ timers keepAlive userTimeout,
      after = { row with incarnation := { row.incarnation with
        timers := timers, keep_alive_at := keepAlive, user_timeout_at := userTimeout } } := by
  rw [TcpEffect.arm_idle_eq] at run
  exact ⟨_, _, _, (ok_inj run).symm⟩

/-- RFC 6298 §3 and RFC 9293 §3.8.1 (MUST-18, `RttSamplesOk`):
- `sent_karn`: clears `karn.active` on any retransmission (`seq < prev_max`);
  arms it (`seq := end`, `sent_at := now`) on a fresh segment when
  no Karn measurement is active and Timestamps are `Off`.
- `sample_karn`: clears `karn.active`; when `now ≥ sent_at`, passes a
  non-retransmitted, non-timestamp-disambiguated `TcpSample` (with RTT
  `now - sent_at`, matching `TcpProtoSpec.Entry.rtt`) to `rtt.Tcp.observe`, and
  leaves `rtt` unchanged when `now < sent_at`.
- `sample_from_ack`: when `agreed.stamps = .Off` and `karn.active = true` and
  `ack ≥ karn.seq`, invokes `sample_karn` and clears `karn.active`; when
  `agreed.stamps = .Off` and no timed segment is covered (e.g. after a
  retransmission cleared `karn.active`), samples the segment that the packet
  table shows to have gone once (`flight.sent_once`). It takes no sample only
  when the ACK does not pass what was sent by the last sample, when
  `flight.sent_once` gives no time, or when that time is ahead of `now`.
  `TcpLayerFlight.sent_once_rfc` says exactly when it gives a time, and
  `TcpLayerFlight.sent_once_history_rfc` that the time is that of a segment
  sent once. So retransmitted segments never produce RTT samples. A segment
  sent once may give none: a full table lets small packets go. The congestion state may
  differ too: HyStart++ ends its round when the ACK passes it (RFC 9406 §4.2). -/
theorem karn_rtt_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_sent c_karn c_ack : conn.Conn B E)
    (s e prev_max now una ack rtt : U64) (stamps : Option (U32 × U32))
    (h_sent : output.Conn.sent_karn iR iM eR eM c s e prev_max now = ok c_sent)
    (h_karn : arrive.Conn.sample_karn iR iM eR eM c = ok (rtt, c_karn))
    (h_ack : arrive.Conn.sample_from_ack iR iM eR eM c stamps una ack = ok c_ack) :
    (s.val < prev_max.val → c_sent.incarnation.karn.active = false) ∧
    (prev_max.val ≤ s.val → c.incarnation.karn.active = false → c.incarnation.agreed.stamps = .Off →
      c_sent.incarnation.karn =
        { c.incarnation.karn with seq := e, sent_at := now, active := true }) ∧
    (c_karn.incarnation.karn.active = false ∧
      (c.now.val < c.incarnation.karn.sent_at.val → c_karn.incarnation.rtt = c.incarnation.rtt) ∧
      (c.incarnation.karn.sent_at.val ≤ c.now.val →
        fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt
          { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
            retransmitted := false, timestamp_disambiguated := false } = ok c_karn.incarnation.rtt ∧
        (TcpProtoSpec.Entry.rtt (Message := Message) c.now.val
          (c.now.val - c.incarnation.karn.sent_at.val)).time = c.now.val)) ∧
    (c.incarnation.agreed.stamps = .Off → c.incarnation.karn.active = true → c.incarnation.karn.seq.val ≤ ack.val →
      c_ack = { c_karn with incarnation.congestion := c_ack.incarnation.congestion } ∧
        c_ack.incarnation.karn.active = false) ∧
    (c.incarnation.agreed.stamps = .Off → (c.incarnation.karn.active = false ∨ ack.val < c.incarnation.karn.seq.val) →
      ∃ fin_at, conn.Sending.fin_at c.incarnation.send = ok fin_at ∧
      ((ack.val ≤ c.incarnation.karn.measured.val ∨
          (∃ sent_at, flight.Flight.sent_once eR eM c.flight una ack fin_at = ok sent_at ∧
            (sent_at = flight.RESENT ∨ c.now.val < sent_at.val))) ∧
        c_ack = { c with incarnation.congestion := c_ack.incarnation.congestion } ∨
      ∃ sent_at, c.incarnation.karn.measured.val < ack.val ∧
        flight.Flight.sent_once eR eM c.flight una ack fin_at = ok sent_at ∧
        sent_at ≠ flight.RESENT ∧ sent_at.val ≤ c.now.val ∧
        fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt
          { sent_at, acknowledged_at := c.now, retransmitted := false,
            timestamp_disambiguated := false } = ok c_ack.incarnation.rtt ∧
        c_ack = { c with
          incarnation.congestion := c_ack.incarnation.congestion,
          incarnation.rtt := c_ack.incarnation.rtt,
          incarnation.min_rtt_sample := c_ack.incarnation.min_rtt_sample,
          incarnation.karn.measured := c.incarnation.send.max })) := by
  have asked (hoff : c.incarnation.agreed.stamps = .Off) : ∃ pass r y,
      arrive.Conn.sample_own_clock iR iM eR eM (TcpEffect.rounded c ack pass) una ack = ok (r, y) ∧
      c_ack = TcpEffect.sampled y pass r := by
    cases (TcpEffect.sample_from_ack_effect iR iM eR eM c c_ack stamps una ack).mp h_ack with
    | own _ sample => exact ⟨_, _, _, sample, rfl⟩
    | echoed _ _ on => rw [hoff] at on; cases on
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [TcpEffect.sent_karn_retransmit_eq iR iM eR eM c s e prev_max now hlt] at h_sent
    have hc := ok_inj h_sent
    subst hc; rfl
  · intro hge hinact hoff
    rw [TcpEffect.sent_karn_arm_eq iR iM eR eM c s e prev_max now hge hoff hinact] at h_sent
    have hc := ok_inj h_sent
    subst hc; rfl
  · cases (TcpEffect.sample_karn_effect iR iM eR eM c c_karn rtt).mp h_karn with
    | early before =>
      have hlt_v : c.now.val < c.incarnation.karn.sent_at.val := before
      exact ⟨rfl, fun _ => rfl, fun hge => by omega⟩
    | observed after observe =>
      have hge_v : c.incarnation.karn.sent_at.val ≤ c.now.val := by
        have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := after; omega
      cases (TcpEffect.observe_rtt_effect iR iM eR eM _ _ _ _).mp observe with
      | run _ ht => exact ⟨rfl, fun hlt' => by omega, fun _ => ⟨ht, rfl⟩⟩
  · intro hoff hact hge
    obtain ⟨_, _, _, own, rfl⟩ := asked hoff
    cases (TcpEffect.sample_own_clock_effect iR iM eR eM _ _ una ack _).mp own with
    | passed skip | resent skip | fresh skip =>
      rcases skip with idle | short
      · exact absurd (hact.symm.trans idle) (by decide)
      · exact absurd hge (Nat.not_le.mpr short)
    | timed _ _ sample =>
      cases (TcpEffect.sample_karn_effect iR iM eR eM _ _ _).mp sample with
      | early before =>
        cases (TcpEffect.sample_karn_effect iR iM eR eM c c_karn rtt).mp h_karn with
        | early =>
          unfold TcpEffect.sampled TcpEffect.rounded
          split <;> split <;> exact ⟨rfl, rfl⟩
        | observed after => exact absurd before after
      | observed after observe =>
        cases (TcpEffect.sample_karn_effect iR iM eR eM c c_karn rtt).mp h_karn with
        | early before => exact absurd before after
        | observed _ observe' =>
          cases (TcpEffect.observe_rtt_effect iR iM eR eM _ _ _ _).mp observe with
          | run e1 t1 =>
            cases (TcpEffect.observe_rtt_effect iR iM eR eM _ _ _ _).mp observe' with
            | run e2 t2 =>
              have ee := e1.symm.trans e2
              obtain rfl := Library.ok_inj ee
              have tt := t1.symm.trans t2
              obtain rfl := Library.ok_inj tt
              unfold TcpEffect.sampled TcpEffect.rounded
              split <;> split <;> exact ⟨rfl, rfl⟩
  · intro hoff hor
    obtain ⟨_, _, _, own, rfl⟩ := asked hoff
    refine ⟨_, TcpEffect.sending_fin_at_eq _, ?_⟩
    cases (TcpEffect.sample_own_clock_effect iR iM eR eM _ _ una ack _).mp own with
    | timed active reached =>
      rcases hor with idle | short
      · exact absurd (active.symm.trans idle) (by decide)
      · exact absurd reached (Nat.not_le.mpr short)
    | passed _ old => exact .inl ⟨.inl old, by unfold TcpEffect.sampled; split <;> rfl⟩
    | resent _ _ once =>
      exact .inl ⟨.inr ⟨_, once, .inl rfl⟩, by unfold TcpEffect.sampled; split <;> rfl⟩
    | fresh _ new once known sample =>
      cases (TcpEffect.sample_sent_effect iR iM eR eM _ _ _ _).mp sample with
      | early before =>
        exact .inl ⟨.inr ⟨_, once, .inr before⟩, by unfold TcpEffect.sampled; split <;> rfl⟩
      | observed after observe =>
        cases (TcpEffect.observe_rtt_effect iR iM eR eM _ _ _ _).mp observe with
        | run _ taken =>
          refine .inr ⟨_, Nat.not_le.mp new, once, known,
            Nat.not_lt.mp after, ?_, ?_⟩ <;> unfold TcpEffect.sampled <;> split
          · exact taken
          · exact taken
          · rfl
          · rfl

/-! ## Gap 3: IP fields — Diffserv/TOS and TTL/Hop Limit -/

/-- RFC 9293 §3.9.1.9 (MUST-48), §3.9.2 (MUST-49, `IpFieldsOk`), and RFC 1122
§3.2.1.7:
- `set_hop_limit` rejects `some 0#u8` (returning `false` and leaving
  `hop_limit` unchanged) and accepts `none` or `some v` with `v ≠ 0#u8`
  (returning `true` and setting `c'.settings.hop_limit = hop_limit`).
- `set_tos` sets `c'.settings.tos = tos`.
- `send_of_with` populates `IpSend.tos = tos`, `IpSend.hop_limit = hop_limit`,
  `IpSend.protocol = 6#u8` (`TcpProtoSpec.protocolTcp`), and
  `df_mode = .Want` (RFC 7323 §5.7). -/
theorem ip_fields_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_hl c_tos : conn.Conn B E) (accepted : Bool)
    (hop_limit : Option U8) (tos : U8)
    (network : fictionet_proto_tcp.segment.Network) (len : Usize)
    (ip : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (h_hl : conn.Conn.set_hop_limit iR iM eR eM c hop_limit = ok (accepted, c_hl))
    (h_tos : conn.Conn.set_tos iR iM eR eM c tos = ok c_tos)
    (h_send : send_of_with network len tos hop_limit = ok ip) :
    (hop_limit = some 0#u8 → accepted = false ∧ c_hl = c) ∧
    ((hop_limit = none ∨ ∃ v, hop_limit = some v ∧ v ≠ 0#u8) →
      accepted = true ∧ c_hl.settings.hop_limit = hop_limit) ∧
    (c_tos.settings.tos = (tos &&& 252#u8)) ∧
    (ip.tos = tos ∧ ip.hop_limit = hop_limit ∧
      ip.protocol = 6#u8 ∧ ip.protocol.val = TcpProtoSpec.protocolTcp.toNat ∧
      ip.df_mode = .Want) ∧
    (∀ (cfg : TcpProtoSpec.EndpointConfig) (t : Nat) (v : U8),
      hop_limit = some v → v ≠ 0#u8 →
      TcpProtoSpec.ttlNow (Message := Message) cfg [.user t (.setTtl v.val)] = v.val ∧
      TcpProtoSpec.diffservNow (Message := Message) cfg [.user t (.setDiffserv tos.val)] = tos.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    rewrite [conn.Conn.set_hop_limit_eq] at h_hl
    simp only [↓reduceIte] at h_hl
    have hp := Prod.mk.inj (ok_inj h_hl)
    exact ⟨hp.1.symm, hp.2.symm⟩
  · intro hok
    rewrite [conn.Conn.set_hop_limit_eq] at h_hl
    rcases hok with rfl | ⟨v, rfl, hne⟩
    · dsimp only at h_hl
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM { c with settings.hop_limit := none }
      rw [hmask, bind_ok] at h_hl
      have hp := Prod.mk.inj (ok_inj h_hl)
      exact ⟨hp.1.symm, by rw [← hp.2]⟩
    · dsimp only at h_hl
      rw [ite_eq_right hne] at h_hl
      obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM { c with settings.hop_limit := some v }
      rw [hmask, bind_ok] at h_hl
      have hp := Prod.mk.inj (ok_inj h_hl)
      exact ⟨hp.1.symm, by rw [← hp.2]⟩
  · rewrite [conn.Conn.set_tos_eq] at h_tos
    obtain ⟨mask, hmask⟩ := refresh_cold_mask_eq iR iM eR eM
      { c with settings.tos := tos &&& 252#u8, settings.listener_tos := TcpEffect.listenerTos c tos }
    rw [hmask, bind_ok] at h_tos
    obtain ⟨_, _, frame⟩ := TcpEffect.clearDeferredRow_frame
      { c with
        settings.tos := tos &&& 252#u8, settings.listener_tos := TcpEffect.listenerTos c tos
        incarnation.cold_mask := mask }
    rw [← ok_inj h_tos, frame]
  · simp only [TcpEffect.send_of_with_eq] at h_send
    obtain ⟨⟨src, dst⟩, _, h_send⟩ := bind_ok_inv h_send
    obtain ⟨plen, _, h_send⟩ := bind_ok_inv h_send
    have hip := ok_inj h_send
    subst hip
    exact ⟨rfl, rfl, by simp [PROTOCOL_eq], by simp [PROTOCOL_eq, TcpProtoSpec.protocolTcp], rfl⟩
  · intro cfg t v _ _
    simp [TcpProtoSpec.ttlNow, TcpProtoSpec.diffservNow, TcpProtoSpec.lastCall]

/-- RFC 9293 §§3.6, 3.8.3, 3.8.5, 3.9.1.8, 3.10.4 (MUST-12/32/33/47):
`conn.Conn.take_report` maps each pending report flag to its corresponding
`conn.Report` (matching `TcpProtoSpec.Report`) and clears the delivered flag. -/
theorem take_report_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (rep : Option conn.Report)
    (h : conn.Conn.take_report iR iM eR eM c = ok (rep, c')) :
    (c.reports.pending = false → rep = none ∧ c' = c) ∧
    (c.reports.pending = true → c.reports.close = .Normal →
      rep = some .ClosedNormally ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .Aborted →
      if c.reports.r1 then
        rep = some .ExcessiveRetransmission ∧ c'.reports.close = .Aborted ∧
          c'.reports.r1 = false ∧ c'.reports.pending = true
      else rep = some .Aborted ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .Closing →
      rep = some .Closing ∧ c'.reports.close = .None) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = true →
      rep = some (.Urgent c.reports.urgent_remaining) ∧ c'.reports.urgent = false) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
      c.reports.icmp.active = true →
      rep = some (.Icmp c.reports.icmp.ipv6 c.reports.icmp.kind c.reports.icmp.code) ∧
      c'.reports.icmp = conn.IcmpReport.NONE) ∧
    (c.reports.pending = true → c.reports.close = .None → c.reports.urgent = false →
      c.reports.icmp.active = false → c.reports.r1 = true →
      rep = some .ExcessiveRetransmission ∧ c'.reports.r1 = false) := by
  have run := (conn.Conn.take_report_effect iR iM eR eM c rep c').mp h
  clear h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    cases run <;> simp_all [reportNext]
  · intro hp hcl
    cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)
  · intro hp hcl
    cases hr : c.reports.r1 <;> cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)
  · intro hp hcl
    cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)
  · intro hp hcl hurg
    cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)
  · intro hp hcl hurg hicmp
    cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)
  · intro hp hcl hurg hicmp hr1
    cases run <;> simp_all [reportNext, refresh_has_report_eq]
    all_goals (subst_vars; simp_all)

/-- RFC 9293 §3.6 (MUST-12, `CloseReportOk`) and §3.10.4 (`CloseCallOk`):
- `arrive.Conn.after_ack` in `LastAck` with FIN acknowledged closes the row and
  queues `CloseReport.Normal` (`TcpProtoSpec.Report.closedNormally`).
- `user.Conn.close` in `SynSent` with queued send data closes the row and
  queues `CloseReport.Closing` (`TcpProtoSpec.Report.closing`). -/
theorem close_report_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_ack c_close : conn.Conn B E) (step : arrive.Step)
    (cres : core.result.Result Unit user.CallError)
    (h_ack : arrive.Conn.after_ack iR iM eR eM c = ok (step, c_ack))
    (h_close : user.Conn.close iR iM eR eM c = ok (cres, c_close)) :
    (∀ finAt : U64, c.incarnation.state = .LastAck → c.incarnation.send.fin = .Sent finAt → finAt.val < c.incarnation.send.una.val →
      step = .Drop ∧ c_ack.state = .Closed ∧
      c_ack.reports.close = .Normal ∧ c_ack.reports.pending = true) ∧
    (c.incarnation.state = .SynSent → c.incarnation.send.fin = .None → 0 < c.send_buffer.len.val →
      cres = .Ok () ∧ c_close.state = .Closed ∧
      c_close.reports.close = .Closing ∧ c_close.reports.pending = true) := by
  refine ⟨?_, ?_⟩
  · intro finAt hst hfin hlt
    unfold arrive.Conn.after_ack at h_ack
    rw [hfin] at h_ack
    have hgt : c.incarnation.send.una > finAt := hlt
    simp only [bind_ok, uncurry_apply_pair, hgt, decide_true, ↓reduceIte, hst] at h_ack
    obtain ⟨self1, hcr, h_ack⟩ := bind_ok_inv h_ack
    rw [TcpEffect.close_row_eq] at hcr
    have hc1 := ok_inj hcr
    have e := Prod.mk.inj (ok_inj h_ack)
    rw [← e.2, ← hc1]
    exact ⟨e.1.symm, rfl, rfl, rfl⟩
  · intro hst hfin hpos
    simp only [TcpEffect.close_eq, TcpEffect.closePrepared, TcpEffect.finQueued, TcpEffect.closeFinish] at h_close; simp only [TcpEffect.close_refusal_eq, TcpEffect.closeRefusal] at h_close
    rw [hfin, hst] at h_close
    have hgt : c.send_buffer.len > 0#usize := hpos
    simp only [bind_ok, hgt, ↓reduceIte, TcpEffect.ring_clear_eq] at h_close
    obtain ⟨self1, hcr, h_close⟩ := bind_ok_inv h_close
    obtain ⟨_, -, h_close⟩ := bind_ok_inv h_close
    rw [TcpEffect.close_row_eq] at hcr
    have hc1 := ok_inj hcr
    split at h_close
    all_goals
      try simp only [lift, bind_ok] at h_close
      have e := Prod.mk.inj (ok_inj h_close)
      rw [← e.2, ← hc1]
      exact ⟨e.1.symm, rfl, rfl, rfl⟩

/-- RFC 9293 §3.8.5 (MUST-32, MUST-33, `UrgentReportOk`) and §3.10.7.4 Sixth
Check: `arrive.Conn.note_urgent` advances `recv.urgent = max recv.urgent up`,
updates `recv_cold.consumed`, and whenever `up > consumed` and either
`¬urgent_signaled` or `up > prev`, sets `urgent_signaled = true`,
`reports.urgent = true`, `reports.pending = true`, and
`reports.urgent_remaining = recv.urgent - consumed` (matching
`conn.Conn.urgent_remaining`). -/
theorem note_urgent_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (seg : arrive.Seg) (base up rem : U64)
    (h_up : seq.lift_seq base
      (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) = ok up)
    (h_note : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c')
    (h_rem : conn.Conn.urgent_remaining iR iM eR eM c' = ok rem) :
    c'.incarnation.recv.urgent.val = max c.incarnation.recv.urgent.val up.val ∧
    rem.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val ∧
    (c'.incarnation.recv_cold.consumed.val < up.val →
      (c.incarnation.recv_cold.urgent_signaled = false ∨ c.incarnation.recv.urgent.val < up.val) →
      c'.incarnation.recv_cold.urgent_signaled = true ∧
      c'.reports.urgent = true ∧
      c'.reports.pending = true ∧
      c'.reports.urgent_remaining.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val ∧
      c'.reports.urgent_remaining = rem) := by
  have pointer (u : U64) (same : u = up) :
      (TcpEffect.urgentPointer c u).val = max c.incarnation.recv.urgent.val up.val := by
    subst same
    unfold TcpEffect.urgentPointer
    split
    · rename_i past; have : c.incarnation.recv.urgent.val < u.val := past; omega
    · rename_i past; have : ¬ c.incarnation.recv.urgent.val < u.val := past; omega
  have hrem_val : rem.val = c'.incarnation.recv.urgent.val - c'.incarnation.recv_cold.consumed.val := by
    rewrite [conn.Conn.urgent_remaining_eq] at h_rem
    obtain ⟨r, hr, hrv⟩ := sub0_eq c'.incarnation.recv.urgent c'.incarnation.recv_cold.consumed
    rw [hr] at h_rem
    rw [← ok_inj h_rem, hrv]
  cases (TcpEffect.note_urgent_effect iR iM eR eM c seg base c').mp h_note with
  | within heldOk consumedOk upOk notPast =>
    obtain rfl := ok_inj (upOk.symm.trans h_up)
    exact ⟨pointer _ rfl, hrem_val, fun lt _ => absurd lt notPast⟩
  | known heldOk consumedOk upOk past stale =>
    obtain rfl := ok_inj (upOk.symm.trans h_up)
    refine ⟨pointer _ rfl, hrem_val, fun _ news => absurd stale ?_⟩
    rcases news with quiet | later
    · simp [TcpEffect.urgentFresh, quiet]
    · have : _ > c.incarnation.recv.urgent := later
      simp [TcpEffect.urgentFresh, this]
  | signal heldOk consumedOk upOk past fresh remainingOk refresh =>
    obtain rfl := ok_inj (upOk.symm.trans h_up)
    obtain ⟨mask, refreshed⟩ := refresh_cold_mask_eq iR iM eR eM _
    rw [refreshed] at refresh
    obtain rfl := ok_inj refresh
    have left := (sub_ok_val remainingOk).2
    exact ⟨pointer _ rfl, hrem_val, fun _ _ =>
      ⟨rfl, rfl, rfl, left, UScalar.eq_of_val_eq (left.trans hrem_val.symm)⟩⟩

/-- RFC 9293 §3.8.5 (MUST-30, MUST-31), §3.10.2 (`SendUrgentOk`):
- `user.Conn.send_written_urgent` with `urgent = true` sets
  `send_cold.urgent_active = true` and `send_cold.urgent = saturating_add una
  buffer.len`.
- `output.Conn.outgoing` sets the `URG` control bit (`Flags.ofNat.urg = true`)
  and `urgent = min (snd_up - seq) 65535` whenever `urgent_active ∧ ¬syn ∧
  una ≤ seq < snd_up`, and clears `URG` (with `urgent = 0`) otherwise (for
  plans without `URG` pre-set). -/
theorem send_urgent_rfc {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_wr : conn.Conn B E) (count : Usize)
    (plan : output.Plan) (window : U16) (out : fictionet_proto_tcp.segment.Outgoing)
    (h_wr : user.Conn.send_written_urgent iR iM eR eM c count true = ok (.Ok (), c_wr))
    (h_out : output.Conn.outgoing iR iM eR eM c plan window = ok out) :
    (c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val)) ∧
    ((c.incarnation.send_cold.urgent_active = true ∧
      (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
      c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) →
      (TcpProtoSpec.Flags.ofNat out.flags.val).urg = true ∧
      out.urgent.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535) ∧
    ((¬ (c.incarnation.send_cold.urgent_active = true ∧
      (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
      c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val)) →
      (TcpProtoSpec.Flags.ofNat plan.flags.val).urg = false →
      (TcpProtoSpec.Flags.ofNat out.flags.val).urg = false ∧ out.urgent = 0#u16) := by
  have hwr_post : c_wr.incarnation.send_cold.urgent_active = decide (0 < c_wr.send_buffer.len.val) ∧
      c_wr.incarnation.send_cold.urgent.val =
        min (UScalar.max .U64)
          (max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) +
            c_wr.send_buffer.len.val) := by
    cases (TcpEffect.send_written_urgent_effect iR iM eR eM c count true _).mp h_wr with
    | @takenUrgent _ r ts _ _ _ _ _ _ hts refreshColdMask =>
      obtain ⟨mask, rfl⟩ := refresh_cold_mask_result iR iM eR eM _ _ refreshColdMask
      have hts_val : ts.val = max c.incarnation.send.una.val (min (UScalar.max .U64) (c.incarnation.send.iss.val + 1)) := by
        have h1 : (1#u64 : U64).val = 1 := rfl
        simp only [TcpEffect.max64_eq, TcpEffect.greater] at hts
        split at hts <;> rename_i hcmp
        · rw [← ok_inj hts, core.num.U64.saturating_add_val_eq]
          have : c.incarnation.send.una.val < (core.num.U64.saturating_add c.incarnation.send.iss 1#u64).val := hcmp
          rw [core.num.U64.saturating_add_val_eq, h1] at this
          rw [h1]
          omega
        · rw [← ok_inj hts]
          have : ¬ (c.incarnation.send.una.val < (core.num.U64.saturating_add c.incarnation.send.iss 1#u64).val) := hcmp
          rw [core.num.U64.saturating_add_val_eq, h1] at this
          omega
      refine ⟨?_, ?_⟩
      · show decide (r.len > 0#usize) = decide (0 < r.len.val)
        simp only [GT.gt, LT.lt]
        rfl
      · show (core.num.U64.saturating_add ts (UScalar.cast .U64 r.len)).val = _
        rw [core.num.U64.saturating_add_val_eq, hts_val]
        have hcast : (UScalar.cast UScalarTy.U64 r.len).val = r.len.val := by
          rw [UScalar.cast_val_eq]
          simp only [UScalarTy.numBits]
          have hlt : r.len.val < 2 ^ System.Platform.numBits := r.len.hBounds
          have hle : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
            rcases System.Platform.numBits_eq with e | e <;> simp [e]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle)
        rw [hcast]
  match (TcpEffect.outgoing_effect iR iM eR eM c plan window out).mp h_out with
  | .mk (urgent_run := hurg) .. =>
    have hfl_b5 : (TcpEffect.outgoingBaseFlags c plan).val.testBit 5 = plan.flags.val.testBit 5 := by
      have hbit5_or : ∀ (a b : U8), b.val.testBit 5 = false →
          (a ||| b).val.testBit 5 = a.val.testBit 5 := by
        intro a b hb
        rw [UScalar.val_or, Nat.testBit_or, hb, Bool.or_false]
      have hece5 : arrive.ECE.val.testBit 5 = false := by simp [arrive.ECE_eq]; decide
      have hcwr5 : arrive.CWR.val.testBit 5 = false := by simp [arrive.CWR_eq]; decide
      have hececwr5 : (arrive.ECE ||| arrive.CWR).val.testBit 5 = false := by
        rw [UScalar.val_or, Nat.testBit_or, hece5, hcwr5]; rfl
      unfold TcpEffect.outgoingBaseFlags
      split
      · split
        · exact hbit5_or _ _ hececwr5
        · split
          · exact hbit5_or _ _ hece5
          · rfl
      · split
        · dsimp only
          have hfl1_b5 : (if c.incarnation.ecn.ece_owed && ((plan.flags &&& arrive.ACK) != 0#u8)
              then plan.flags ||| arrive.ECE else plan.flags).val.testBit 5 =
              plan.flags.val.testBit 5 := by
            split
            · exact hbit5_or _ _ hece5
            · rfl
          split
          · rw [hbit5_or _ _ hcwr5, hfl1_b5]
          · exact hfl1_b5
        · rfl
    have hsyn_bit : ((plan.flags &&& arrive.SYN) != 0#u8) =
        (TcpProtoSpec.Flags.ofNat plan.flags.val).syn := by
      have hh := has_syn plan.flags
      rw [TcpLayerHas.has_eq] at hh
      exact ok_inj hh
    have hucond_iff :
        TcpEffect.outgoingUrgentCond c plan = true ↔
        (c.incarnation.send_cold.urgent_active = true ∧
          (TcpProtoSpec.Flags.ofNat plan.flags.val).syn = false ∧
          c.incarnation.send.una.val ≤ plan.seq.val ∧ plan.seq.val < c.incarnation.send_cold.urgent.val) := by
      unfold TcpEffect.outgoingUrgentCond
      rw [hsyn_bit]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hge : (plan.seq ≥ c.incarnation.send.una) ↔ c.incarnation.send.una.val ≤ plan.seq.val := Iff.rfl
      have hgt : (c.incarnation.send_cold.urgent > plan.seq) ↔ plan.seq.val < c.incarnation.send_cold.urgent.val := Iff.rfl
      rw [hge, hgt]
      cases (TcpProtoSpec.Flags.ofNat plan.flags.val).syn <;> simp [and_assoc]
    refine ⟨hwr_post, ?_, ?_⟩
    · intro hp
      have hu := hucond_iff.mpr hp
      match hurg with
      | .off (cond_false := hfc) =>
        rw [hu] at hfc; cases hfc
      | .on (sub_ok := hd) (min_ok := hm) .. =>
        have hurg_bit : (TcpProtoSpec.Flags.ofNat (TcpEffect.outgoingBaseFlags c plan ||| arrive.URG).val).urg = true := by
          simp only [TcpProtoSpec.Flags.ofNat, UScalar.val_or, Nat.testBit_or]
          have : arrive.URG.val.testBit 5 = true := by simp [arrive.URG_eq]; decide
          rw [this, Bool.or_true]
        have hd_val := (sub_ok_val hd).2
        obtain ⟨m', hm', hm'_val⟩ := TcpEffect.min64_exists _ 65535#u64
        rw [hm'] at hm
        have hmeq := ok_inj hm
        subst hmeq
        have hm_val : m'.val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535 := by
          rw [hm'_val, hd_val]; rfl
        have hurg_val : (UScalar.cast .U16 m' : U16).val = min (c.incarnation.send_cold.urgent.val - plan.seq.val) 65535 := by
          rw [UScalar.cast_val_eq]
          simp only [UScalarTy.numBits]
          rw [hm_val]
          exact Nat.mod_eq_of_lt (by omega)
        exact ⟨hurg_bit, hurg_val⟩
    · intro hnp hno_urg
      have hu : TcpEffect.outgoingUrgentCond c plan = false :=
        Bool.eq_false_iff.mpr (fun ht => hnp (hucond_iff.mp ht))
      match hurg with
      | .on (cond_true := hc) .. =>
        rw [hu] at hc; cases hc
      | .off .. =>
        refine ⟨?_, rfl⟩
        simp only [TcpProtoSpec.Flags.ofNat] at hno_urg ⊢
        rw [hfl_b5, hno_urg]

/-- RFC 9293 §3.9.1.8 (MUST-47, `IcmpOk`) and §3.9.2.2 (MUST-56): a soft ICMP
error whose lifted quoted sequence lies in `[SND.UNA, SND.MAX)` returns
`Effect.Kept` (never aborts), and when `reports.enabled = .On`, populates
`reports.icmp` and sets `reports.pending = true`. -/
theorem icmp_soft_report_rfc {B E : Type} {Message : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (m : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (q : U32) (total ihl : U16) (pos : U64) (eff : icmp.Effect)
    (e : TcpProtoSpec.IcmpError Message)
    (hv : e.ipv6 = v6) (ht : e.type = m.kind.val) (hc : e.code = m.code.val)
    (hsoft : e.soft = true)
    (hpos : seq.lift_seq c.incarnation.send.una q = ok pos)
    (hin : c.incarnation.send.una.val ≤ pos.val ∧ pos.val < c.incarnation.send.max.val)
    (h : icmp.Conn.icmp_error_with_quote iR iM eR eM c m v6 q total ihl = ok (eff, c')) :
    eff = .Kept ∧
    (c.settings.reports = .On →
      c'.reports.icmp = { active := true, ipv6 := v6, kind := m.kind, code := m.code } ∧
      c'.reports.pending = true) := by
  have hread : icmp.reading m v6 = ok .Soft := by
    unfold TcpProtoSpec.IcmpError.soft at hsoft
    rw [hv, ht, hc] at hsoft
    apply (TcpEffect.reading_effect m v6 .Soft).mpr
    cases v6
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsoft
      refine .softV4 (notQuench := ?_) (notUnreachable := ?_)
      · intro kind
        simp [kind] at hsoft
      · intro kind
        exact ⟨fun code => by simp [kind, code] at hsoft,
          fun code => by simp [kind, code] at hsoft, fun code => by simp [kind, code] at hsoft⟩
    · simp only [↓reduceIte] at hsoft
      refine .softV6 (notTooBig := ?_) (notHard := ?_)
      · intro kind
        simp [kind] at hsoft
      · intro kind
        exact ⟨fun code => by simp [kind, code] at hsoft, fun code => by simp [kind, code] at hsoft⟩
  rw [(TcpEffect.icmp_error_with_quote_effect iR iM eR eM c m v6 q total ihl _).mpr
      (.ordinary hread (Or.inr rfl) hpos ⟨hin.1, hin.2⟩)] at h
  have reply := Result.ok_injective h
  have effect := congrArg Prod.fst reply
  have row := congrArg Prod.snd reply
  simp only [TcpEffect.icmpDisposition] at effect row
  refine ⟨effect.symm, fun enabled => ?_⟩
  rw [← row]
  simp [enabled]


end TcpLayerTier1
