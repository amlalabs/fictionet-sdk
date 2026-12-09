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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopCloseArriveAckSpec (ackRttSample)
open TcpLayerTopDataProcBurst (ReceiveRttWitness)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoRttInputs

section Witnesses

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`goStep_adv`'s `w_karn_covered`** (RFC 6298 section 3, Karn's algorithm): on the
ESTABLISHED pre-FIN receive whose ACK advances SND.UNA, a Karn marker the run leaves
inactive with Timestamps off was covered by this ACK. The ACK stage keeps a marker it does
not cover (`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept`) and the receive
tail keeps the marker (`TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit`). -/
theorem karn_covered_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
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
    {ack : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (synAcked : c.send.iss.val < c.send.una.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
  intro off cleared wasActive
  obtain ⟨frame, -, -, -, -, marker, stamps, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom
      hle hedge hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  obtain ⟨ackMax, -, -, -, -, -, -, -, agreed, -⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback lwB lwE env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv frame
  have offBefore : c.agreed.stamps = .Off := by rw [← agreed, ← stamps]; exact off
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have unaLimit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept iR iM eR eM lwB lwE
    c sg sack sack_len ack env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
    (Nat.lt_of_le_of_lt env.iss_le_una unaLimit) env.iss_le_una env.una_le_max
    (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong env.rtt_valid
    env.rtt_bounded flight c2 (Or.inl hest) synAcked hadv ackMax hlift hgo
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← marker, cleared] at active
  cases active

#print axioms karn_covered_open

end Witnesses
end TcpLayerTopDataGeneralGoRttInputs
