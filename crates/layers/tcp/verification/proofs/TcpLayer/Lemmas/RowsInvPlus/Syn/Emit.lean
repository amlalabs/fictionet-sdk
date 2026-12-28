import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.SynOnly
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # `SynSentFresh` across a segment the SYN-SENT row sends

A SYN-SENT row sends only its SYN (RFC 9293 section 3.10.1: OPEN in CLOSED sends
the SYN and enters SYN-SENT; section 3.8.1: a SYN is retransmitted when its timer
fires). `synSentFresh_after_sent` gives the `SynSentFresh` clause of the row
reads after `Layer.emit` (`output.Conn.sent`) appends that SYN to the log:

* the log reads: a segment without RST owes no new reply (`owedReplies` of the
  log stays empty), and a segment without text adds no data octet
  (`bytesSent` stays zero);
* the row: `SentCorePreserved` keeps the receive side's cold fields, RCV.NXT,
  the agreement, the open, the clock and the state; the other fields the clause
  reads are the step's named equalities;
* our SYN: `ourSyn` (`TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_firstSyn` for
  the first SYN, `ourSynIss_snoc_resent` for a retransmitted one).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
open TcpLayerTopRowReads (SynSentFresh OurSynIss)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusSynEmit

section
variable {Bf Rn : Type}

/-- The protocol log after one sent segment. -/
theorem appendOwn_sent_proto (inc : Inc Msg) (tx : Tx) (more : SendMore) :
    (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
  show proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = _
  rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  exact TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent _ tx more

/-- A segment without RST sent on a log that owes nothing owes nothing. -/
theorem owedReplies_snoc_sent_nil {a : Agreed} {p : List Event} {tx : Tx}
    (noRst : tx.seg.header.flags.rst = false) (owed : owedReplies a p = []) :
    owedReplies a (p ++ [.sent tx]) = [] := by
  rw [TcpLayerTopTimersSendRfc.owedReplies_snoc_sent, owed]
  simp [TcpProtoSpec.owedStep, noRst]

/-- A segment without text adds no data octet. -/
theorem bytesSent_snoc_sent_zero {p : List Event} {tx : Tx} (noText : tx.seg.data = [])
    (zero : ∀ t, bytesSent p t = 0) : ∀ t, bytesSent (p ++ [.sent tx]) t = 0 := by
  intro t
  have h := zero t
  unfold bytesSent at h ⊢
  rw [TcpLayerTopRowReadsAwaited.txs_append, List.filter_append, List.map_append,
    List.sum_append, h, Nat.zero_add]
  by_cases hle : tx.t ≤ t <;> simp [txs, Event.tx?, hle, noText]

/-- **`SynSentFresh` after the SYN-SENT row sends.** The row after
`output.Conn.sent` (`hcore`) with the log grown by the sent segment `tx` (no RST,
no text) keeps `SynSentFresh`, given the fields `SentCorePreserved` does not name
(the delayed-ACK timer, the unacknowledged count, RCV.WND's edge, the timestamp
byte count and its clock, the previous loss end, the ECN echo and timer hold, the
zero-window probe clock), our SYN, the recover point, the first-segment handoff,
and the recovery phase. -/
theorem synSentFresh_after_sent {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx}
    {more : SendMore}
    (old : row.state = .SynSent → SynSentFresh row inc)
    (hcore : SentCorePreserved row row')
    (credit : row'.send_cold.limited_credit = row.send_cold.limited_credit)
    (noRst : tx.seg.header.flags.rst = false) (noText : tx.seg.data = [])
    (ack : row'.timers.ack = row.timers.ack)
    (unack : row'.recv.unacknowledged = row.recv.unacknowledged)
    (edge : row'.recv.edge = row.recv.edge)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since)
    (ourSyn : OurSynIss row inc.proto → OurSynIss row' (inc.proto ++ [.sent tx]))
    (recover : row.congestion.recover = row.send.iss → row'.congestion.recover = row'.send.iss)
    (handoff : (row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None) →
      row'.send.iss.val < row'.send.max.val → row'.retrans.first_handoff = .None)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (issLeMax : row.send.iss.val ≤ row.send.max.val)
    (maxForward : row.send.max.val ≤ row'.send.max.val)
    (rewound : (row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
        row.congestion.recovery = .Timeout) →
      row'.send.iss.val < row'.send.max.val → row'.send.next = row'.send.iss →
        row'.congestion.recovery = .Timeout) :
    row'.state = .SynSent →
      SynSentFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro st
  have st0 : row.state = .SynSent := by
    have st' : row'.incarnation.state = .SynSent := st
    rcases hcore.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st'
    · exact absurd (h.symm.trans st') (by intro e; cases e)
    · exact absurd (h.symm.trans st') (by intro e; cases e)
    · exact absurd (h.symm.trans st') (by intro e; cases e)
  have proto := appendOwn_sent_proto inc tx more
  refine TcpLayerTopRowReads.synSent_of_same old (credit.trans ·) rewound (st.trans st0.symm) ack unack
    (by show row'.incarnation.recv_cold.urgent_signaled = row.incarnation.recv_cold.urgent_signaled
        rw [hcore.recv_cold_eq])
    (by show row'.incarnation.recv.next = row.incarnation.recv.next; exact hcore.recv_next_eq)
    edge
    (by show row'.incarnation.recv_cold.early_fin = row.incarnation.recv_cold.early_fin
        rw [hcore.recv_cold_eq])
    (fun o => by rw [proto]; exact owedReplies_snoc_sent_nil noRst o)
    tsBytes tsAt (Nat.le_of_eq (congrArg (fun x : U64 => x.val) hcore.now_eq.symm))
    prevLoss ece hold
    (fun z => by rw [proto]; exact bytesSent_snoc_sent_zero noText z)
    (by show row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps
        rw [hcore.agreed_eq])
    probeSince
    (fun o => by rw [proto]; exact ourSyn o)
    (by show row'.incarnation.agreed.ecn = row.incarnation.agreed.ecn; rw [hcore.agreed_eq])
    (by show row'.incarnation.opened = row.incarnation.opened; exact hcore.opened_eq)
    recover handoff (fun x => by rw [recovery]; exact x)
    (fun _ before heq => by
      have hmax := congrArg UScalar.val heq
      have hiss : row'.send.iss.val = row.send.iss.val := congrArg UScalar.val hcore.send_iss_eq
      have hsame : row.send.max = row.send.iss := UScalar.eq_of_val_eq (by omega)
      exact hcore.send_cold_active_ts_offer_eq.trans (before hsame)) st

/-- `synSentFresh_after_sent` with its ten row fields from the native send: the
segment is our SYN alone (`output.Conn.sent` of a plan with a SYN, no ACK and no
text), so `sent_noText` and `sent_synOnly` keep every one of them
(the row had no previous loss end, `SynSentFresh.prev_loss_zero`) and the recovery phase.
The native send also carries the recover point and handoff. -/
theorem synSentFresh_after_sent_syn
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    {built : output.Built} {now : U64}
    (old : row.state = .SynSent → SynSentFresh row inc)
    (hcore : SentCorePreserved row row')
    (hsent : output.Conn.sent bR bM eR eM row built now = ok row')
    (syn : (built.plan.flags &&& arrive.SYN) ≠ 0#u8)
    (planNoAck : (built.plan.flags &&& arrive.ACK) = 0#u8)
    (planNoText : built.plan.text = 0#u64)
    (above : row.send.una.val ≤ built.plan.seq.val)
    (noRst : tx.seg.header.flags.rst = false) (noText : tx.seg.data = [])
    (issLeMax : row.send.iss.val ≤ row.send.max.val)
    (ourSyn : OurSynIss row inc.proto → OurSynIss row' (inc.proto ++ [.sent tx]))
    (recover : row.congestion.recover = row.send.iss → row'.congestion.recover = row'.send.iss)
    (handoff : (row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None) →
      row'.send.iss.val < row'.send.max.val → row'.retrans.first_handoff = .None)
    (rewound : (row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
        row.congestion.recovery = .Timeout) →
      row'.send.iss.val < row'.send.max.val → row'.send.next = row'.send.iss →
        row'.congestion.recovery = .Timeout) :
    row'.state = .SynSent →
      SynSentFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro st
  have st0 : row.state = .SynSent := by
    have st' : row'.incarnation.state = .SynSent := st
    rcases hcore.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st'
    · exact absurd (h.symm.trans st') (by intro e; cases e)
    · exact absurd (h.symm.trans st') (by intro e; cases e)
    · exact absurd (h.symm.trans st') (by intro e; cases e)
  have kept := TcpLayerTopTimersBurstSent.sent_noText now built planNoText (old st0).prev_loss_zero hsent
  obtain ⟨ack, recv, probeSince⟩ :=
    TcpLayerTopTimersBurstSent.sent_synOnly bR bM eR eM now row row' built syn planNoAck planNoText
      above hsent
  obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor bR bM eR eM now row row' built hsent
  exact synSentFresh_after_sent old hcore kept.credit noRst noText ack
    (congrArg conn.Receiving.unacknowledged recv) (congrArg conn.Receiving.edge recv)
    kept.ts_bytes kept.ts_bytes_at kept.prev_loss_end kept.ece_owed kept.timer_hold probeSince ourSyn recover handoff cursor.recovery issLeMax (by
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
      rw [cursor.max_val]
      exact Nat.le_max_right _ _) rewound st

end

#print axioms appendOwn_sent_proto
#print axioms owedReplies_snoc_sent_nil
#print axioms bytesSent_snoc_sent_zero
#print axioms synSentFresh_after_sent
#print axioms synSentFresh_after_sent_syn

end TcpLayerTopRowsInvPlusSynEmit
