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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Arms.UnsentArmReplyRst0
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Rfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (NonProcRow owing)
open TcpLayerTopHandshakeSynRecvClassifyEnv (refusedRow)
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentArms

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-! ## A segment the unsent row drops -/

private theorem ordinary_unsent_reply {rb : Usize} {key : Std.Array U8 32#usize}
    {a : Agreed} {p : List Event} {x : Rx} {net : Network}
    (phaseRead : phase a p = .synReceived) (notTimeWait : timeWait a p = false)
    (noSyns : ourSyns p = []) (recv : RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p x)
    (reply : x.d.action = .replyAck) : passiveSynRetry a p x = false := by
  cases retry : passiveSynRetry a p x with
  | false => rfl
  | true =>
    have facts := retry
    simp only [passiveSynRetry, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at facts
    have listens : relistens a p = true := by tauto
    have outside : x.d.verdict = .outsideWindow := by tauto
    have syn : x.seg.header.flags.syn = true := by tauto
    have noRst : x.seg.header.flags.rst = false := by tauto
    have action := recv.action
    split at action
    · rw [reply] at action; cases action
    · rw [TcpLayerTopDataGeneralRxAction.actionOk_sync_iff _ _ _ _ _ (Or.inr phaseRead) notTimeWait] at action
      rw [TcpLayerTopDataGeneralRxAction.oowReplyActionOf_passive_retry _ _ _ _ _ retry] at action
      simp [outside, noRst, syn, listens, noSyns, reply, SyncedActionOk] at action

theorem unsent_arm_nonProc_taken {mem : memory.Memory M Bf Rn Rw Ow}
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
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (uenv : UnsentEnv deviceMtu { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, c'))
    (act : RxAction) (throttled : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrow : NonProcRow { row with now := eff } c')
    (hece : c'.ecn.ece_owed = (row.ecn.ece_owed || false))
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
    (hinv_at : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
      c'.incarnation.recv_cold.invalid_ack_at =
        if TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') inc.agreed inc.proto
            (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
              (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled) &&
            !TcpEffect.invalidAckWithinPace { row with now := eff } then
          eff
        else row.incarnation.recv_cold.invalid_ack_at) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have heff_far : eff.val < seq.FAR.val := by
    have := TcpLayerStepClock.callTime_lt_far now
    have := hRel.clock_inv.clock_lt_far
    rw [F.eff_eq]; omega
  obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
      c' = owing { row with now := eff } ak ow ch ece cm invAt :=
    ⟨_, _, _, _, _, _, hrow.eq⟩
  obtain ⟨sfT, htk, hobsT⟩ := synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair act false rs.queued none
  have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
    (hdrop_ack := fun _ _ sent => absurd (congrArg (fun q => q.val) uenv.max_iss) (Nat.ne_of_gt sent))
    (x := openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled)
    (m := segIn.ip)
    (s' := { ({ s2 with rows := back2 (some (owing { row with now := eff } ak ow ch ece cm invAt)) } :
      Tcp M Bf Rn Rw Ow) with
        reports_owed := (owing { row with now := eff } ak ow ch ece cm invAt).reports.pending || s2.reports_owed })
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (by rw [uenv.phase]; intro h0; cases h0) hcs_nm hm (hact.symm)
    (ordinary_unsent_reply uenv.phase uenv.time_wait uenv.syns hrecvN)
    (crossingSynAck_unsent _ _ uenv.syns)
    (fun rs' hrs' => by rw [uenv.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
    hxt hb hfits hretR hdisp hchallenge
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn
    (by
      show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := hRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this)
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl
    hrow.challenge_le
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
    (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
    (fun hst => tsSync_unsent hm hsr uenv.syns _ eff.val hle hst) ?hece
    (TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := { row with now := eff })
      hm.invalid_ack_sync hft heff_far rfl hinv_at)
  case hece =>
    show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
    rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
    simp only [openRxWithThrottle, openRx]
    have hece' : ece = (row.ecn.ece_owed || false) := hece
    have hbeq : (act == .process) = false := by simpa using hne
    simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
    rw [hece', Bool.or_false]
    exact (hm.ecn_sync hft).2.2.2.1
  obtain ⟨hR1, hAt, hOT⟩ := H
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt, hOT⟩

/-! ## A reset at RCV.NXT on an actively opened unsent row -/

theorem unsent_arm_reset_taken {mem : memory.Memory M Bf Rn Rw Ow}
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
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (uenv : UnsentEnv deviceMtu { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hwf := hRows.slot_wf at_ row hslot
  obtain ⟨sfT, htk, hobsT⟩ := synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .reset false rs.queued none
  obtain ⟨hR1, hAt, hOT⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
    (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .reset false rs.queued none)
    (m := segIn.ip)
    (row' := refusedRow { row with now := eff } m rs')
    (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
      Tcp M Bf Rn Rw Ow) with
        reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (by rw [uenv.phase]; intro h0; cases h0) hcs_nm hm rfl
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl
    (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false
        rw [hlive])
    rfl
    (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    uenv.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
    (by unfold resetReport; rw [uenv.phase]; rfl) rfl rfl rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.recv_ring)
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hm0 hcold
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt, hOT⟩

end TcpLayerTopHandshakeSynRecvUnsentArms
