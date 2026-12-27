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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.NonProc
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Reset
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.RetryTaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Room
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # The SYN-RECEIVED arrival, taken: from the classifier's outcome to `ArriveObl`

`synRecv_of_outcome`: a transport segment to a SYN-RECEIVED row with no timer
due (`SynRecvFront`), taken by the row (`take_spec`'s second branch), whose
run of `arrive_open_with` on the row after its clock step the classifier reads
as `Outcome`, meets `ArriveObl`, each outcome by its arm:

* `nonProc` (dropped, or an ACK owed): `synRecv_arm_nonProc`;
* `retrySynAck` (a repeated passive SYN outside the pace): `synRecv_arm_retry_taken`;
* `reset` (an <RST> at RCV.NXT, active open): `synRecv_arm_reset`;
* `toListenPassive` (an <RST> or a SYN, passive open): `arm_toListen_passive`;
* `replyRst` (an <ACK> at or below SND.UNA): `arrive_replyRst_synRecv_arm`,
  the ring's room from `room_of_replyRst`;
* `process`: the premise `SynRecvProcArm`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvDispatchOutcome

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

theorem synRecv_of_outcome {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The datagram and what the host reads of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : TcpEffect.dgCe dg = ce)
    (hce_eq : segIn.facts.ce = ce)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hseg_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The row takes the segment.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The classifier's inputs and its reading of the row's run.
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (reply, c'))
    (hce' : ce' = true → ce = true)
    (hceOn : row.incarnation.agreed.ecn = .On → ce' = ce)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c'))
    (hO : Outcome deviceMtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    -- Not yet available (see `SynRecvProcArm`, and the restore arm).
    (hproc : (SynRecvProcArm cookieKey deviceMtu))
    (hchallenge : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.rows
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]
    exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x := by
    intro x hx net' hn'
    rw [hnetI] at hn'
    obtain rfl := Option.some.inj hn'
    exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull
    cases wr with
    | false => exact hrw hfull
    | true => exact absurd ⟨hfull, rfl⟩ hnot
  cases hO with
  | nonProc act ceHon throttled hnone hact ordinary hrecv hrow hece hreply silent hwithheld hcross
      hinv_at =>
    subst hnone
    have heff_far : eff.val < seq.FAR.val := by
      have := TcpLayerStepClock.callTime_lt_far now
      have := hRel.clock_inv.clock_lt_far
      rw [F.eff_eq]; omega
    have checkedThrottle := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
          inc.proto eff.val = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced (row := { row with now := eff })
          hm.invalid_ack_sync hft heff_far config.receive_bytes key rfl]
        exact hp)
      (fun hs => (hwithheld hs).2.2)
    exact TcpLayerTopHandshakeSynRecvArmOtherNonProc.synRecv_arm_nonProc F hRel hR hRows hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen
      act ceHon throttled hact ordinary checkedThrottle hrecv hrow hece hreply silent hcross hinv_at
  | retrySynAck hnone hrecv retry _ unpaced hcross hrow =>
    subst hnone
    subst hrow
    exact (TcpLayerTopHandshakeSynRecvArmOtherRetry.synRecv_arm_retry_taken F hRel hR hRows hNB
      hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen
      hrecv retry unpaced hcross).toArriveObl
  | reset hnone hrecv _ _ _ hrow _ =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    exact TcpLayerTopHandshakeSynRecvArmOtherReset.synRecv_arm_reset F hRel hR hRows hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecv
      hcold hm0
  | toListenPassive hnone hrecv hpassive hrow _ =>
    subst hnone
    exact TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive F hRel hR hRows hNB hDue hslot hsr sendMax
      hpassive hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
      (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced]) (hrecvAll hrecv) (by exact hrow)
  | replyRst hreply hrecv _ hrow hack hrst0 hrange hcross =>
    subst hreply
    subst hrow
    -- The reset ring has room: the row would owe a reset, and the ring was not full with one.
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
      rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
      rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    exact TcpLayerTopHandshakeSynRecvArmRst.arrive_replyRst_synRecv_arm hRel F hsr hslot haddr hnet_of
      hbytes hsyns hce hunicast hbelow_eq hloc_eq hretRoute hseg_hdr hroom hR hRows hNB hDue hcs_nm hm hnetI env
      (by exact hopen) hrecv hack hcross htake_arr
  | process hverd hflags hact hstep _ hcross =>
    exact hproc F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
      wr hrw hnot env hcross hopen hce' hceOn hgen hverd hflags hact (by exact hstep) hsegrel

end TcpLayerTopHandshakeSynRecvDispatchOutcome
