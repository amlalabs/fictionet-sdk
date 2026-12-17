import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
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
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Arms.UnsentArmNonProcTaken
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Arms.UnsentArmReplyRst0
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentClassify TcpLayerTopHandshakeSynRecvUnsentArms

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentRoute

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-! # The unsent route of the SYN-RECEIVED arrival (`TcpLayerTopHandshakeSynRecvUnsentRoute`)

`unsent_route`: the `unsent` route of
`TcpLayerTopAssemblyDischarges.connected_synRecv_crossing_plus_joined`, a decoded
unicast transport segment selected to a SYN-RECEIVED row whose SYN,ACK has
not gone (SND.MAX = ISS) meets `ArriveObl`
(`SynRecvRoute ... (fun row => row.send.max.val ≤ row.send.iss.val)`).

A row with a timer due at the stepped clock goes to the `due` route, taken
as it is. Otherwise (`unsent_dispatch`, as `synRecv_dispatch`): `synRecv_front` steps
the clock and finds the row; with the reset ring full and a reset owed the
segment is not taken (`synRecv_arm_untaken`); else the row runs
`arrive_open_with`, which is `arrive_open_general_with` on a row not awaiting
a crossing SYN,ACK, `classify_unsent` reads the run, and `unsent_of_outcome`
takes the outcome by its arm (`TcpLayerTopHandshakeSynRecvUnsentArms`).

Named premise past `connected_synRecv_of_routes`' own: `hfresh`, two facts of
a row whose SYN,ACK has not gone (`RowReads.unsent_wnd`,
`RowReads.unsent_crossing`): RCV.WND is the unscaled one `accept_syn`'s
`offer_syn_window` offers (at most 65535), and the row awaits no crossing
SYN,ACK (`Crossing::Awaited` is set only once our SYN went, `arrive_syn_sent`,
and `start_sending` clears it). The route needs no fact of ISS: the ISS may be
the CYCLE placeholder or one `prepare` seated (`seat_syn_iss`) before the layer
below took the SYN,ACK, and the reset for SEG.ACK = 0 is `<SEQ=0>` either way;
with the reset ring full it is dropped and the segment is offered back
(`unsent_arm_replyRst0_full`).
-/

/-- A taken segment on an unsent SYN-RECEIVED row: from `classify_unsent`'s
outcome to a taken receipt or a full reset queue and arrival obligation. -/
theorem unsent_of_outcome_selected {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : TcpEffect.dgCe dg = ce)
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
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (uenv : UnsentEnv deviceMtu { row with now := eff } inc.agreed inc.proto rs)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (reply, c'))
    (hO : UnsentOutcome deviceMtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg reply)
    (hchallenge : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) ∨
      (0 < s.owed_len.val ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true ∧
       ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))) := by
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
  | nonProc act throttled hnone hact hrecv hrow hece hreply hwithheld hinv_at =>
    subst hnone
    have heff_far : eff.val < seq.FAR.val := by
      have := TcpLayerStepClock.callTime_lt_far now
      have := hRel.clock_inv.clock_lt_far
      rw [F.eff_eq]; omega
    have checkedThrottle := challengeArrivalOk_off
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } segIn.bytes (arrOf srcA dstA segIn seg).arrival act rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hchallenge.1 hchallenge.2.1 hchallenge.2.2
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
          inc.proto ({ row with now := eff } : conn.Conn Bf Rn).now.val = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced (row := { row with now := eff })
          hm.invalid_ack_sync hft heff_far config.receive_bytes key rfl]
        exact hp)
      (fun hs => (hwithheld hs).2)
    exact Or.inl (unsent_arm_nonProc_taken F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq
      hnet_pair htake_arr wr hrw hnot uenv hopen act throttled hact checkedThrottle hrecv hrow hece
      hreply hinv_at)
  | reset hnone hrecv _ hrow =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    exact Or.inl (unsent_arm_reset_taken F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq
      hnet_pair htake_arr wr hrw hnot uenv hopen hrecv hcold hm0)
  | toListenPassive hnone hrecv hpassive hrow =>
    subst hnone
    exact Or.inl (TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_taken F hRel hR hRows hNB hDue hslot hsr
      (unsent.trans (Nat.le_succ _))
      hpassive hcs_nm hm hbelow_eq hloc_eq hretRoute htake_arr hwr hopen
      (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .toListen false rs.queued none) rfl rfl rfl rfl (by simp [ChallengeArrivalOk, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced])
      (hrecvAll hrecv) (by exact hrow))
  | replyRst0 hreply hrecv hrow hack hrst0 hack0 =>
    subst hreply
    subst hrow
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
      rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
      rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    by_cases hroom2 : s2.owed_len.val < ((owedLaw laws).view s2.owed).length
    · have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
        rw [F.owed_len, F.owed] at hroom2; exact hroom2
      exact Or.inl (unsent_arm_replyRst0_taken hRel F hsr hslot haddr hnet_of hbytes hsyns hce hunicast htake_arr hbelow_eq
        hloc_eq hretRoute hseg_hdr hroom hR hRows hNB hDue hcs_nm hm hnetI uenv hack0 (by exact hopen)
        hrecv hack)
    · -- The ring is full and the take's check answered `false`: the reset is dropped.
      have hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) := by
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val]
        omega
      have hwr0 : Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
        cases wr with
        | false => exact hrw hfull
        | true => exact absurd ⟨hfull, rfl⟩ hnot
      have positive : 0 < s.owed_len.val := by
        have len := congrArg UScalar.val hfull
        rw [Slice.len_val, F.owed_len, F.owed] at len
        rw [len]
        exact hRel.clock_inv.owed_cap_pos
      refine Or.inr ⟨positive, ?_, ?_, ?_⟩
      · rw [← F.sg_fields.2.2.1]; exact hrstF
      · rw [← F.sg_fields.2.2.1]; exact hackF
      · exact unsent_arm_replyRst0_full F hRel hslot hsr hprep hfull hwr0 hrec_raw hflags hbytes_eq
          hbelow_eq htake_arr hrstF hackF hopen

/-- The outcome's receipt supplies the arrival obligation. -/
theorem unsent_of_outcome {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (unsent : row.send.max.val ≤ row.send.iss.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : TcpEffect.dgCe dg = ce)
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
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    (uenv : UnsentEnv deviceMtu { row with now := eff } inc.agreed inc.proto rs)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsegrel : SegRel sg seg)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (reply, c'))
    (hO : UnsentOutcome deviceMtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg reply)
    (hchallenge : row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) :=
  (@unsent_of_outcome_selected _ _ M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net
      bytes syns ce segIn decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c'
      F hRel hR hRows hNB hDue hslot hsr unsent hcs_nm hm haddr hnet_of hbytes hsyns hce hunicast
      hseg_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot uenv hprep hrec_raw
      hbytes_eq hsegrel hopen hO hchallenge).elim
      TcpLayerTopCloseArriveCommon.TimeWaitTaken.toArriveObl (fun offered => offered.2.2.2)

/-- The unsent route with no timer due and no crossing SYN,ACK awaited (see
the module comment). -/
theorem unsent_dispatch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : TcpEffect.dgCe dg = ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hunsent : row.send.max.val ≤ row.send.iss.val)
    (hwnd : row.recv.edge.val - row.recv.next.val ≤ 65535)
    (hchallenge : ∀ inc : Inc Msg,
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec with hseg_def
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    have h1 := hspec.1
    revert h1
    cases net <;> exact id
  have hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg
    srcA dstA net bytes syns ce segIn decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr
    hwake hrec_raw hseg_hdr hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerArriveSynMtu.takes_arrive_of_ceRoute (r := r)
      (TcpLayerArriveSynMtu.ceRoute_of_quiet hRel
        ⟨proto, dg, srcA, dstA, net, bytes, decoded, syns, rfl, haddr, hnet_of, hbytes, hdec, hsyns, hign,
          hfind, hslot, rfl⟩ (by rw [hsr]; nofun) (by rw [hsr]; nofun) (by rw [hsr]; nofun) hwake)
      haddr hnet_of hbytes hsyns hce ?_ (hbcast_eq.symm.trans hnot_broadcast)
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have hwf := (hRows.slot_wf at_ row hslot).connected hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmax_lt := hwf.max_lt_limit
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.una_le_next hwf.next_le_max
    omega
  obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := by
    obtain ⟨b, hb, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
        mem s2 at_ { row with now := eff } sg F.at2 hsr huna
    exact ⟨b, hb⟩
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel hslot hsr hprep hfull
      hwr_ok hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, uenv⟩ := unsentEnv_of_slot hRows hR hRel.no_wire_close hslot hsr hgl hm hunsent hwnd eff
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, hce', -⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 inactive
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
    have hO := classify_unsent config.receive_bytes key (netSwap (netOf net)) uenv eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hgen
      (by have := TcpLayerStepClock.callTime_lt_far now; have := hRel.clock_inv.clock_lt_far; show eff.val < seq.FAR.val; rw [F.eff_eq]; omega)
    have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
      rw [hseg_hdr]
    exact unsent_of_outcome F hRel hR hRows hNB hDue hslot hsr hunsent hcs_nm hm haddr hnet_of hbytes hsyns
      hce (hbcast_eq.symm.trans hnot_broadcast) hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr
      wr hrw hU uenv hprep hrec_raw hbytes_eq hseg hopen hO (hchallenge inc hm)

#print axioms unsent_of_outcome
#print axioms unsent_dispatch
end TcpLayerTopHandshakeSynRecvUnsentRoute
