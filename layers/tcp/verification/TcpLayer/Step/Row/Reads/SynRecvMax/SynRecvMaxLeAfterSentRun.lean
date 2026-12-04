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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.SynRecvMax.SynRecvMaxLeAfterSent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowReadsSynRecvMax

section entries
variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # Producers of `RowReads.synrecv_max` (`TcpLayerTopRowReadsSynRecvMax`)

`RowReads.synrecv_max` (`SynRecvMaxLe`): a SYN-RECEIVED row has sent at most
its SYN,ACK, SND.MAX <= ISS + 1 (RFC 9293 section 3.10.7.4: in SYN-RECEIVED
only the SYN,ACK occupies sequence space).

Producers at every entry into SYN-RECEIVED:

* `accept_syn` (the LISTEN accept and, inside it, the TIME-WAIT reopen):
  `start_sending` sets SND.UNA = SND.NXT = SND.MAX = ISS (`synRecvMaxLe_of_accept`);
* the TIME-WAIT reopen (`reopen_from_time_wait`, `synRecvMaxLe_of_reopen`);
* the SYN-SENT crossing SYN: ISS and SND.MAX kept from the SYN-SENT row, whose
  SND.MAX <= ISS + 1 (`RowsInv.pre_sync_clean`; `synRecvMaxLe_of_crossing`).

Frames over the steps a SYN-RECEIVED row takes: a step keeping the state, ISS and
SND.MAX (`synRecvMaxLe_of_same`), and the send (`synRecvMaxLe_after_sent`):
`plan_syn_received` plans no text, its SYN,ACK goes at ISS (`plan_synRecv_shape`),
so `Conn::sent` raises SND.MAX only to ISS + 1; its FIN,ACK moves the row to
FIN-WAIT-1 in the same step (`after_fin_sent`).
-/

/-- **The LISTEN accept.** The row `accept_syn` makes has SND.MAX = ISS. -/
theorem synRecvMaxLe_of_accept (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    SynRecvMaxLe c' := by
  obtain ⟨actual, ⟨selected, -, -, -, -, -, -, -, -, -, -, -, -, iss, -, -, smax, -⟩, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  rw [run] at selected
  have same : c' = actual := Result.ok_injective selected
  subst same
  refine synRecvMaxLe_of_le ?_
  show c'.incarnation.send.max.val ≤ c'.incarnation.send.iss.val + 1
  rw [iss, smax]
  omega

/-- **The TIME-WAIT reopen.** The row `reopen_from_time_wait` makes has SND.MAX = ISS. -/
theorem synRecvMaxLe_of_reopen (lwB : PoolProofs.Lawful bR bM) (c c' : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (h : arrive.Conn.reopen_from_time_wait bR bM eR eM c decoded seg ends now = ok c') :
    SynRecvMaxLe c' := by
  obtain ⟨d, hd, facts⟩ :=
    TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec bR bM eR eM lwB c decoded seg ends now
  rw [h] at hd
  obtain rfl := TcpLayerArrive.ok_inj hd
  refine synRecvMaxLe_of_le ?_
  rw [facts.send_max, facts.send_iss]
  omega

end entries

/-- **The SYN-SENT crossing SYN.** The SYN-RECEIVED row `after` keeps the ISS and
SND.MAX of the SYN-SENT row `row`, whose SND.MAX <= ISS + 1 (`pre`,
`RowsInv.pre_sync_clean`'s SYN-SENT conjunct). -/
theorem synRecvMaxLe_of_crossing {Bf Rn : Type} {row after : conn.Conn Bf Rn}
    (pre : row.send.max.val ≤ row.send.iss.val + 1)
    (hiss : after.incarnation.send.iss = row.incarnation.send.iss)
    (hmax : after.incarnation.send.max = row.incarnation.send.max) : SynRecvMaxLe after := by
  refine synRecvMaxLe_of_le ?_
  show after.incarnation.send.max.val ≤ after.incarnation.send.iss.val + 1
  rw [hiss, hmax]
  exact pre

section send
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`synrecv_max` over a run of `output.Conn.sent`**: `synRecvMaxLe_after_sent` with
its `leaves` premise read from the run (`TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived`:
a FIN sent from SYN-RECEIVED moves the row to FIN-WAIT-1 in the same step). -/
theorem synRecvMaxLe_after_sent_run
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c c1 : conn.Conn B E} {built : output.Built} {now endSeq : U64}
    (old : SynRecvMaxLe c)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor c built.plan c1 endSeq)
    (core : TcpLayerTopTimersRowEmit.SentCorePreserved c c1)
    (text : built.plan.text = 0#u64)
    (syn : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      built.plan.seq = c.incarnation.send.iss)
    (seqLe : built.plan.seq.val ≤ c.incarnation.send.max.val) :
    SynRecvMaxLe c1 := by
  refine synRecvMaxLe_after_sent old cursor core text syn seqLe (fun finBit st1 => ?_)
  have st0 : c.incarnation.state = .SynReceived := by
    rcases core.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st1
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
    · exact absurd (h.symm.trans st1) (by intro e; cases e)
  rw [TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived iR iM eR eM now c c1 built run rtoLower
    st0 finBit] at st1
  cases st1

end send

end TcpLayerTopRowReadsSynRecvMax

#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_accept
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_reopen
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_of_crossing
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent_run
