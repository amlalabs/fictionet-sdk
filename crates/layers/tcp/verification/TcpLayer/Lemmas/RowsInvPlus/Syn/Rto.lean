import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

/-! # `SynSentFresh` across the retransmission timeout of a SYN-SENT row

A SYN-SENT row whose retransmission timer expires backs off (RFC 6298 section 5.5,
RFC 9293 section 3.8.1) and stays in SYN-SENT: `output.Conn.tick` in the branch
`TickRtoBackoff`, whose run `TcpLayerTopTimersTickRtoShape.tick_rto_shape_with_estimate`
describes, and the log takes the backoff's entries (`rtoEntries`). The retransmitted SYN
goes out later through `Layer.emit` (`TcpLayerTopRowsInvPlusSynEmit`).
`synSentFresh_after_rto` gives the `SynSentFresh` clause of the row reads after the tick:

* the log reads: the backoff's entries project to at most a `.cwndReduced` event
  (`TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff`), which owes no reply, sends no
  octet and leaves the sent segments alone;
* the row: the parts outside `backoffChangedParts` are kept; the delayed-ACK timer
  stays at FAR (it was FAR, and the tick leaves it or sets FAR); the ECN echo is kept
  and the timer hold cleared (it was clear); the probe clock is kept; and the previous
  loss end is kept when the row was not in fast recovery (`LossWindowBackoff`);
  `recover` is SND.MAX - 1 (`CongestionBackoff`), the ISS, and the first-segment
  handoff is kept (`BackoffHostFields`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersTickSlot (SlotInv)
open TcpLayerTopTimersTickRtoCond (rtoEntries)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff tick_rto_shape_with_estimate)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopRowReads (SynSentFresh OurSynIss)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusSynRto

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The protocol log after an RTO backoff's entries: the old one, with a
`.cwndReduced` event when the backoff records a congestion reduction. -/
theorem rtoEntries_proto (inc : Inc Msg) (r : conn.Conn Bf Rn) (c' : congestion.Congestion)
    (now : U64) :
    (Inc.appendOwn inc ((rtoEntries inc r c' now).map Ev.entry)).proto =
      cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) now.val inc.proto := by
  unfold rtoEntries
  change proj (entries (Inc.appendOwn inc _).log) = _
  rw [appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  exact proj_backoff (entries inc.log) _ _ _ _ _

/-- **`SynSentFresh` after the RTO backoff of a SYN-SENT row.** The row after
`output.Conn.tick` in the branch `TickRtoBackoff`, with the log grown by the
backoff's entries, keeps `SynSentFresh`: the row was not in fast recovery
(`SynSentFresh.not_fast`; with a loss episode, the timeout would record its end as
the previous loss end, RFC 6582 section 4), and the backoff leaves it in timeout
recovery or none. -/
theorem synSentFresh_after_rto
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i r)
    (branch : TickRtoBackoff r clk)
    (run : output.Conn.tick bR bM eR eM r clk = ok row)
    (old : r.state = .SynSent → SynSentFresh r inc) :
    row.state = .SynSent →
      SynSentFresh row (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)) := by
  obtain ⟨_, ⟨_, backoffRun⟩⟩ := tick_rto_shape_with_estimate bR bM eR eM slot rfl branch run
  have probeSince := backoffRun.effects.probe_since
  have ackTimer := backoffRun.effects.ack_deadline
  have ecn := backoffRun.effects.ecn
  have cong := backoffRun.effects.congestion
  have loss := backoffRun.effects.loss_window
  have host := backoffRun.effects.host
  have unchanged := backoffRun.effects.preserved
  have state : row.state = r.state := unchanged .state (by decide)
  intro st
  have st0 : r.state = .SynSent := state.symm.trans st
  have fresh := old st0
  unfold TcpLayerTopTimersTickRtoShape.EcnBackoff at ecn
  obtain ⟨eceSame, holdOff, _, _⟩ := ecn
  unfold TcpLayerTopTimersTickRtoShape.LossWindowBackoff at loss
  obtain ⟨_, _, notFastLoss⟩ := loss
  have proto := rtoEntries_proto inc r row.congestion clk
  have tsKept : row.send_cold.ts_bytes = r.send_cold.ts_bytes ∧
      row.send_cold.ts_bytes_at = r.send_cold.ts_bytes_at := unchanged .sendColdTs (by decide)
  have ack : row.timers.ack = r.timers.ack := by
    rcases ackTimer with far | same
    · exact far.trans fresh.ack_far.symm
    · exact same
  have ourSyn : OurSynIss r inc.proto →
      OurSynIss row (Inc.appendOwn inc ((rtoEntries inc r row.congestion clk).map Ev.entry)).proto := by
    intro ours
    have iss : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
    have max : row.send.max = r.send.max := unchanged .sendMax (by decide)
    unfold OurSynIss at ours ⊢
    rw [proto, txs_cw, iss, max]
    exact ours
  refine TcpLayerTopRowReads.synSent_of_same old
    (fun credit => host.limited_zero (fun nonzero => (nonzero credit).elim))
    (fun _ _ _ => by
      -- in SYN-SENT SND.UNA = ISS, so the backoff is no zero-window probe: timeout recovery
      have h0 := cong.2.2.2.1
      have hi := (slot.syn_una_iss_sync (by rw [st0]; trivial)).1 (Or.inl st0)
      simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h0
      exact h0)
    state ack
    (unchanged .recvUnack (by decide)) (unchanged .recvColdUrgent (by decide)).1
    (unchanged .recvNext (by decide)) (unchanged .recvEdge (by decide))
    (unchanged .recvColdFin (by decide))
    (fun owed => by rw [proto, appendOwn_agreed, owedReplies_cw]; exact owed)
    tsKept.1 tsKept.2
    (by rw [host.clock_eq]; exact slot.row_now_le)
    (notFastLoss fresh.not_fast).2 eceSame (holdOff.trans fresh.hold_clear.symm)
    (fun zero => by rw [proto, bytesSent_cw]; exact zero)
    (congrArg conn.Agreed.stamps (unchanged .agreed (by decide)))
    probeSince ourSyn
    (congrArg conn.Agreed.ecn (unchanged .agreed (by decide)))
    (unchanged .opened (by decide))
    (fun _ => by
      -- the RTO sets `recover` to SND.MAX - 1; SYN-SENT has SND.UNA = ISS < SND.MAX ≤ ISS + 1
      have h0 := cong.2.2.1
      have hmax1 := ((slot.pre_sync_clean).2.2 st0).2.2.1
      have four : HasFourTuple r.state := by rw [st0]; trivial
      have hiv := congrArg UScalar.val ((slot.syn_una_iss_sync four).1 (Or.inl st0))
      have hout := branch.outstanding
      have iss : row.send.iss = r.send.iss := unchanged .sendIss (by decide)
      rw [iss]
      apply UScalar.eq_of_val_eq
      omega)
    (TcpLayerTopRowReads.handoffSent_of_same (unchanged .sendIss (by decide))
      (unchanged .sendMax (by decide)) host.handoff_eq)
    (fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast cong)
    (fun _ _ heq => by
      have hi := (slot.syn_una_iss_sync (by rw [st0]; trivial)).1 (Or.inl st0)
      rw [unchanged .sendMax (by decide), unchanged .sendIss (by decide), ← hi] at heq
      have hout := branch.outstanding
      rw [heq] at hout
      exact (Nat.lt_irrefl _ hout).elim) st

end

end TcpLayerTopRowsInvPlusSynRto

#print axioms TcpLayerTopRowsInvPlusSynRto.rtoEntries_proto
#print axioms TcpLayerTopRowsInvPlusSynRto.synSentFresh_after_rto
