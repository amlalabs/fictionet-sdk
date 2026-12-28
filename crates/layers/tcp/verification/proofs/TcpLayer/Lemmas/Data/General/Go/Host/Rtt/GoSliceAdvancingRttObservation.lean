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
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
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
/-! # TcpLayerTopDataGeneralGoHost: the Timestamps clock, the RTT measurement and the RTT observation on the slice -/

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog in
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst in

/-- The native row clock agrees with the timestamp clock configured for its pair. -/
theorem tx_tsval_config_clock {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (src dst : UInt16)
    {c : conn.Conn B E} {tv : U32}
    (offset : c.send_cold.ts_offset.val = tcpTsOffset key net src dst % 4294967296)
    (read : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    UInt32.ofNat tv.val = (tcpLocalConfigOf rb deviceMtu key).tsValue net src dst c.now.val := by
  obtain ⟨native, nativeRun, nativeClock⟩ :=
    TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  rw [read] at nativeRun
  obtain rfl := Result.ok_injective nativeRun
  rw [nativeClock, offset]
  exact tcpLocalConfigOf_tsValue rb deviceMtu key net src dst c.now.val

open TcpLayerTopCloseArriveAckSpec in
/-- Record the native modular timestamp measurement in the processed receive
decision using the actual decoded option and connection clock. -/
theorem rttm_ok_open_native_timestamp {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {sg : arrive.Seg} {arv : Arrival} {bytes : Bytes} {ce : Bool} {queued : List UInt32}
    {tv value echo : U32}
    (decode : SegRel sg arv.segment) (stamps : sg.stamps = some (value, echo))
    (enabled : c.agreed.stamps = .On) (negotiated : tsOkNow a p = true)
    (kept : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      tsOkNow a (p ++ [.received x]) = tsOkNow a p)
    (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (advancing : acksNew a p (openRx c c.now.val bytes arv .process ce queued
      (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) = true) :
    RttmOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (openRx c c.now.val bytes arv .process ce queued
        (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) := by
  let ticks := UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val
  let rx := openRx c c.now.val bytes arv .process ce queued (some ticks)
  have optionHead : arv.segment.tsValues.head? =
      some (UInt32.ofNat value.val, UInt32.ofNat echo.val) := by
    simpa only [stamps, Option.map_some] using decode.stamps.symm
  have inStamps := List.mem_of_head? optionHead
  have chosen : rx.d.tsVal = some (UInt32.ofNat value.val) := by
    change rxTsVal c arv.segment = _
    unfold rxTsVal rxTsOn
    simp only [enabled, Bool.true_eq, ↓reduceIte, List.head?_map, optionHead, Option.map_some]
  have clock := tx_tsval_config_clock (deviceMtu := deviceMtu) rb key net
    arv.segment.header.dstPort arv.segment.header.srcPort offset tsval
  have measured : ticks =
      UInt32.ofNat tv.val - UInt32.ofNat echo.val := by
    apply UInt32.toNat_inj.mp
    have period : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      rfl
    have tvBound : tv.val < 4294967296 := tv.hBounds
    have echoBound : echo.val < 4294967296 := echo.hBounds
    have ticksBound : (core.num.U32.wrapping_sub tv echo).val < 4294967296 :=
      (core.num.U32.wrapping_sub tv echo).hBounds
    dsimp only [ticks]
    rw [UInt32.toNat_ofNat_of_lt' ticksBound, UInt32.toNat_sub,
      UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_ofNat_of_lt' echoBound,
      core.num.U32.wrapping_sub_val_eq, period]
    omega
  refine TcpLayerTopDataProcRecvOk.rttmOk_open net (tcpLocalConfigOf rb deviceMtu key) a p rx
    (kept _ rfl rfl) ?_
  intro result observed
  change some ticks = some result at observed
  obtain rfl := Option.some.inj observed
  exact ⟨rfl, isAck, noRst, negotiated, advancing, _, inStamps, chosen, measured.trans (by rw [clock]; rfl)⟩

#print axioms rttm_ok_open_native_timestamp

open TcpLayerTopCloseArriveAckSpec in
/-- The advancing ACK's actual sample through a receive tail that keeps its estimator. -/
theorem go_ack_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (synAcked : c.send.iss.val < c.send.una.val)
    (frame : ackView row = ackView c2) (sameRtt : row.rtt = c2.rtt) :
    AckRttObservation iR iM eR eM c sg.stamps c.incarnation.send.una ack row.rtt env.rtt_valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observations⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  rw [sameRtt]
  exact (observations synAcked).2

#print axioms go_ack_rtt_observation

open TcpLayerTopCloseArriveAckSpec in
/-- Read the selected RTT observation at the actual receive writeback. -/
theorem go_slice_advancing_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val) :
    AckRttObservation iR iM eR eM c sg.stamps c.incarnation.send.una ack c'.rtt env.rtt_valid := by
  obtain ⟨frame, sameRtt, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact go_ack_rtt_observation lwB lwE env hest hgo lifted advancing synAcked frame sameRtt

#print axioms go_slice_advancing_rtt_observation

end C2Keep
end TcpLayerTopDataGeneralGoHost
