import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.ResendIdle
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopDataGeneralGoAckDataKept: the ACK check and the `Go` run keep an owed `.ackData`'s send facts

`RowMatchesInc.owed_sync` owes `.ackData` only with SND.NXT = SND.MAX = SND.UNA past ISS and no
resend owed. With nothing outstanding an in-range ACK advances nothing, so the ACK check keeps
ISS, SND.UNA, SND.NXT and SND.MAX (`arrive_ack_with_sync_total_detail_spec`) and the resend
(`arrive_ack_with_resend_idle`); the `Go` tail after it writes neither
(`go_slice_ack_view_with_retransmit`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerSackInv (RunsInv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAckDataKept

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The facts an owed `.ackData` needs: SND.NXT = SND.MAX = SND.UNA past ISS, no resend owed. -/
def AckDataSend (c : conn.Conn B E) : Prop :=
  c.send.next = c.send.max ∧ c.send.una = c.send.max ∧
    c.incarnation.resend = conn.Resend.No ∧ c.send.iss.val < c.send.una.val

/-- The ACK check that lets a row with nothing outstanding go on keeps `AckDataSend`. -/
theorem ack_ackData_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (owed : AckDataSend c) : AckDataSend c2 := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have issLimit : c.send.iss.val < seq.LIMIT.val := by
    have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega
  have unaLimit : c.send.una.val < seq.LIMIT.val := by
    have := env.una_le_max; have := env.max_lim; omega
  have resendAck := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_resend_idle iR iM eR eM
    lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo issLimit
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded flight owed.2.1 hgo
  obtain ⟨ack, step, actual, selected, -, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo issLimit env.iss_le_una env.una_le_max (le_of_lt env.max_lim) unaLimit
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have rangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    rangeInside.window_range
  have inRangeFacts := inside rangeInside
  have iss2 := inRangeFacts.iss_kept
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have next2 := inRangeFacts.next_after
  have unadvanced : ¬ c.send.una.val < ack.val := by
    rw [owed.2.1]; exact Nat.not_lt.mpr range.2
  simp only [unadvanced, ↓reduceIte] at una2
  obtain ⟨next, una, none, iss⟩ := owed
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine UScalar.eq_of_val_eq (Nat.le_antisymm (next2.within.trans ?_) ?_)
    · rw [next, max2, Nat.max_self]
    · rw [max2, ← next]; exact next2.from_
  · rw [una2, max2]; exact una
  · rw [resendAck]; exact none
  · rw [iss2, una2]; exact iss

/-- The `Go` run of a row that owes `.ackData` keeps `AckDataSend`. -/
theorem go_slice_ackData_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (owed : AckDataSend c) : AckDataSend c' := by
  obtain ⟨view, -, -, -, -, -, -, -, resendTail⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  obtain ⟨-, sendTail, -⟩ := view
  obtain ⟨next, una, none, iss⟩ := ack_ackData_kept lwB lwE env hgo owed
  exact ⟨by rw [sendTail]; exact next, by rw [sendTail]; exact una,
    by rw [resendTail]; exact none, by rw [sendTail]; exact iss⟩

end TcpLayerTopDataGeneralGoAckDataKept
