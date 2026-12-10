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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
/-- A full ECE ACK that keeps the ECN hold supplies the actual receive
row's timeout floor using its post-sample timeout, without retaining an old
estimator equality. -/
theorem go_slice_full_ece_rto_floor {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000)
    (lifted : seq.lift_seq c.send.una sg.ack = ok c.send.max)
    (outstanding : c.send.una.val < c.send.max.val)
    (ece : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((sg.flags &&& arrive.ECE) != 0#u8)) = true)
    (held : c'.ecn.timer_hold = true) :
    ∃ t, t ≤ c'.now.val ∧
      min (t + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val := by
  obtain ⟨view, sameRtt, sameNow, sameTimer, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold, _⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have native := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_full_ece_deadline
    iR iM eR eM lwB lwE c sg sack sack_len c.send.max
    (by have := env.una_le_max; omega) env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded flight c2 hest synAcked outstanding rfl lifted hgo ece
    (sameHold.symm.trans held)
  have rtoSame : TcpEffect.rtoMs c' = TcpEffect.rtoMs c2 := by
    unfold TcpEffect.rtoMs
    rw [show c'.incarnation.rtt = c2.incarnation.rtt from sameRtt]
  have bound : (core.num.U64.saturating_add c'.now (TcpEffect.rtoMs c')).val ≤ c'.timers.retransmit.val := by
    rw [sameNow, rtoSame, sameTimer]
    exact native
  have range := go_slice_rto_range lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes synAcked config floor cap
  have far : 60000 ≤ seq.FAR.val := by
    rewrite [seq.FAR_eq]
    decide
  have clamp : min c'.rtt.rto.val seq.FAR.val = c'.rtt.rto.val := Nat.min_eq_left (by omega)
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, TcpEffect.rtoMs_val, clamp] at bound
  refine ⟨c'.now.val, le_rfl, ?_⟩
  simpa only [Nat.max_eq_right range.1] using bound

#print axioms go_slice_full_ece_rto_floor

end C2Keep
end TcpLayerTopDataGeneralGoHost
