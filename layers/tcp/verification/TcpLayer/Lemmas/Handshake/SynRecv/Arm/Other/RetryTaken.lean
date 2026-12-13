import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.RetryR1
import TcpLayer.Lemmas.Cookie.Tag

/-! # The passive SYN retry as a taken arrival

`synRecv_arm_retry_taken`: below R1 the arrival logs `.received x`
(`synRecv_arm_retry_step`); past R1 it logs `.received x` and `.negativeAdvice t`
(`synRecv_arm_retry_r1_step`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvArmOtherRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvArmOtherRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The passive SYN retry on a SYN-RECEIVED row, as a taken arrival. -/
theorem synRecv_arm_retry_taken {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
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
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (TcpEffect.passiveSynRetryReply { row with now := eff },
          TcpEffect.passiveSynRetryRow { row with now := eff }))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = false) :
    TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  by_cases reached : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS
  · have advise : TcpEffect.passiveSynRetryReply { row with now := eff } = .Advise := by
      unfold TcpEffect.passiveSynRetryReply
      exact ite_eq_left reached
    rw [advise] at hopen
    obtain ⟨⟨sfT, harr, hobsT⟩, hR1, hAt, hOT, -⟩ := synRecv_arm_retry_r1_step F hRel hR hRows hNB hDue hslot
      hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecvN retry
      unpaced hnc reached
    exact ⟨_, _, harr, TcpLayerFlow.tcpTopRel_of_flowsObs hobsT hR1, hAt, hOT⟩
  · have quiet : TcpEffect.passiveSynRetryReply { row with now := eff } = .None := by
      unfold TcpEffect.passiveSynRetryReply
      exact ite_eq_right reached
    rw [quiet] at hopen
    obtain ⟨⟨sfT, harr, hobsT⟩, hR1, hAt, hOT, -⟩ := synRecv_arm_retry_step F hRel hR hRows hNB hDue hslot hsr
      hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecvN retry
      unpaced hnc reached
    exact ⟨_, _, harr, TcpLayerFlow.tcpTopRel_of_flowsObs hobsT hR1, hAt, hOT⟩

#print axioms synRecv_arm_retry_taken

end TcpLayerTopHandshakeSynRecvArmOtherRetry
