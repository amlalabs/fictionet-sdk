import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.RetryTaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Room
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Timers.Waited

/-! # TcpLayerTopHandshakeSynRecvDuePlus: SYN-RECEIVED from a taken outcome -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The taken outcomes of `synRecv_of_outcome` over the carried relation
(`TcpTopInvPlus` / `RowsInvPlus`), each as `TakenArriveObl`, discharging `hchallenge` unconditionally from `RowsInvPlus` and passing `TcpTopInvPlus`
and `RowsInvPlus` into `hprocTaken`. -/
theorem synRecv_of_outcome_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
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
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (_haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (_hnet_of : network_of srcA dstA = ok (some net))
    (_hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (_hsyns : syns_of dg = ok syns)
    (_hce : TcpEffect.dgCe dg = ce)
    (hce_eq : segIn.facts.ce = ce)
    (_hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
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
    (hO : TcpLayerTopHandshakeSynRecvClassifyEnv.Outcome deviceMtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst config.receive_bytes key (netSwap (netOf net))
      { row with now := eff } c' inc.agreed inc.proto rs eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival sg sack sack_len reply)
    (hprocTaken : (SynRecvProcArmTakenPlus cookieKey deviceMtu)) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  have hRows := hRowsPlus.1
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hchallenge := synRecv_challenge_of_rowsInvPlus hRowsPlus hslot hsr hlast hm
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnetI : network inc.pair = some (netSwap (netOf net)) := by
    rw [TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm]; exact hnet_pair _ _
  have hrecvAll : ∀ {x : Rx},
      RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x →
      ∀ net', network inc.pair = some net' →
        RecvOk net' (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x := by
    intro x hx net' hn'; rw [hnetI] at hn'; obtain rfl := Option.some.inj hn'; exact hx
  have hretRoute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood := by
    intro hs; rw [hret] at hs; cases hs
  have hwr : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro hfull; cases wr with | false => exact hrw hfull | true => exact absurd ⟨hfull, rfl⟩ hnot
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
          inc.proto ({ row with now := eff } : conn.Conn Bf Rn).now.val = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced (row := { row with now := eff })
          hm.invalid_ack_sync hft heff_far config.receive_bytes key rfl]
        exact hp)
      (fun hs => (hwithheld hs).2.2)
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    have hle : row.now.val ≤ eff.val := by
      have := hRel.clock_inv.row_now_le at_ row hslot; rw [F.eff_eq]; omega
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        c' = TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm invAt :=
      ⟨_, _, _, _, _, _, hrow.eq⟩
    obtain ⟨sfT, htk, hobsT⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair act ceHon rs.queued none
    have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl) (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
      (ordinary := ordinary) (hdrop_ack := fun drop _ _ flag => silent drop flag)
      (x := openRxWithThrottle { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act ceHon rs.queued none throttled)
      (m := segIn.ip)
      (s' := { ({ s2 with rows := back2 (some (TcpEffect.waitedRow (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm invAt))) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm invAt).reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm hact.symm hcross
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hxt hb hfits hretR hdisp checkedThrottle
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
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
      rfl rfl rfl hrow.challenge_le (by show eff.val ≤ s2.clock.val; rw [F.clock2])
      hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
      (by
        intro hst tc htc
        have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff }
          (TcpLayerTopDataGeneralClassify.owing { row with now := eff } ak ow ch ece cm invAt) _
          (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
          env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
        have hts := hm.ts_sync hft hst
        obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; exact conn.State.noConfusion))
        have h6 := hts.2.2.2.2.2.2 tc0 htc0
        exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩)
      (by
        intro on
        show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [openRxWithThrottle, openRx]
        have hece' : ece = (row.ecn.ece_owed || ceHon) := hece
        have hbeq : (act == .process) = false := by simpa using hne
        cases ceHon with
        | true => simp [hece']
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
          rw [hece', Bool.or_false]
          exact (hm.ecn_sync hft).2.2.2.1 on)
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := { row with now := eff })
        hm.invalid_ack_sync hft heff_far rfl hinv_at)
    exact ⟨_, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt1, hOT1⟩
  | retrySynAck hnone hrecv retry _ unpaced hcross hrow =>
    subst hnone
    subst hrow
    exact TcpLayerTopHandshakeSynRecvArmOtherRetry.synRecv_arm_retry_taken F hRel hR hRows hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecv retry
      unpaced hcross
  | reset hnone hrecv _ _ _ hrow _ =>
    subst hnone
    obtain ⟨_, hcold, m, rs', hc', hm0, _, _⟩ := hrow
    subst hc'
    have hne_cl : row.state ≠ .Closed := by rw [hsr]; exact conn.State.noConfusion
    have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
    have hwf := hRows.slot_wf at_ row hslot
    obtain ⟨sfT, htk, hobsT⟩ := TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_take_none F hsr wr hrw hnot hopen
    rw [waitedRow_syn (row := TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs')
      ((hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr))] at hobsT
    have harr := htake_arr _ _ htk
    obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .reset false rs.queued none
    obtain ⟨hR1, hAt1, hOT1⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
      (x := openRx { row with now := eff } eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none)
      (m := segIn.ip)
      (row' := TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs')
      (s' := { ({ s2 with rows := back2 (some (TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs')) } :
        Tcp M Bf Rn Rw Ow) with
          reports_owed := (TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
      hRel hR hRows hNB hDue hslot hft (by rw [hsr]; exact conn.State.noConfusion)
      (by rw [env.phase]; intro h0; cases h0) hcs_nm hm rfl
      hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced])
      (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecv)
      (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
      rfl rfl (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false; rw [hlive])
      rfl (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      env.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      hwf.recv_ring
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hm0 hcold
      (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    exact ⟨_, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt1, hOT1⟩
  | toListenPassive hnone hrecv hpassive hrow _ =>
    subst hnone
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .toListen false rs.queued none
    exact TcpLayerTopHandshakeSynRecvArmListen.arm_toListen_passive_taken
      (x := x) F hRel hR hRows hNB hDue hslot hsr
      (((hRowsPlus.2.records at_ row hslot).last inc hlast).2.1.synrecv_max hsr)
      hpassive hcs_nm hm
      hbelow_eq hloc_eq hretRoute htake_arr hwr hopen rfl rfl rfl rfl
      (by simp [ChallengeArrivalOk, x, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced]) (hrecvAll hrecv) hrow
  | replyRst hreply hrecv _ hrow hack hrst0 hrange hcross =>
    subst hreply; subst hrow
    have hflags := hsegrel.flags
    have hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hflags]; exact hrst0
    have hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hflags]; exact hack
    have hle2 : s2.owed_len.val ≤ ((owedLaw laws).view s2.owed).length := by
      rw [F.owed_len, F.owed]; exact hRel.clock_inv.owed_len_le
    have hroom2 := TcpLayerTopHandshakeSynRecvArmRstRoom.room_of_replyRst laws s2 at_
      { row with now := eff } sg wr F.at2 hsr hrstF hackF hrange hrw hnot hle2
    have hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
      rw [F.owed_len, F.owed] at hroom2; exact hroom2
    have hclk := hRel.clock_inv
    have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
    have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
    have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
    obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
    let c1' : conn.Conn Bf Rn := { row with now := eff, owes := row.ack_owed || row.owes }
    let s3 : Tcp M Bf Rn Rw Ow := { s2 with rows := back2 (some c1') }
    let s3' : Tcp M Bf Rn Rw Ow := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
    obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
      hcap4, _, hsome4⟩ :=
      TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws s3'
        (by show 0 < ((owedLaw laws).view s2.owed).length; rw [F.owed]; exact hclk.owed_cap_pos)
        (by show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2; rw [F.owed]; exact hclk.owed_cap_ok)
        (by show s2.owed_start.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_start]; exact hclk.owed_start_lt)
        (by show s2.owed_len.val < ((owedLaw laws).view s2.owed).length; rw [F.owed, F.owed_len]; exact hroom)
        ends (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
        (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
    obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hitem_mss, hiseq, hiack, hifl⟩ :=
      hsome4 (fun h0 => by cases h0)
    have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
      fun h0 => by cases h0.2
    have hrw' : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
        Tcp.row_would_owe_reset mem s2 at_ sg = ok false := fun h0 => by
      exfalso; have h1 := congrArg UScalar.val h0; rw [Slice.len_val, F.owed, F.owed_len] at h1; omega
    have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
      have hst1 : c1'.incarnation.state = .SynReceived := hsr
      refine ⟨fun h0 => ?_, fun _ => ⟨TcpLayerTopHandshakeSynRecvArmRstItem.tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
      rw [hst1] at h0; rcases h0 with h0 | h0 <;> cases h0
    obtain ⟨sfT, htake, hobsT⟩ := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw').2 hnot_full
      (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit
    (by rw [hopen, TcpEffect.thenWaits_ok, waitedRow_syn (row := c1')
      ((hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr))]) hmarksR).2 s4
      (fun h0 => by cases h0) howe
    have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sfT) :=
      htake_arr _ sfT htake
    have h4clk : s4.clock = eff := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe).trans F.clock2
    have h4gen : s4.generation = s.generation :=
      (TcpLayerGeneration.owe_with_ts_generation howe).trans F.generation
    have h4rep : s4.reports_owed = s.reports_owed := by
      rw [reportsEq]; show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false => have := hRel.host_queue.reports_owed_sound hro at_ row hslot; rw [hp] at this; cases this
    have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := congrArg (owedLaw laws).view F.owed
    have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
    have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
    rw [hview, hstart3, hlen3] at hold4 hnew4
    rw [hview] at hcap4
    rw [hlen3] at hlen4
    let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .replyRst false rs.queued none
    have hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := F.clock_eq.symm
    have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
      rw [hbelow_eq, ← hpair, show x.input segIn.ip = segIn from
        TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
    have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
        x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
        segIn.ip.localAddress = inc.pair.localSocket.address := by rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
    have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
      have hd := (F.dispatch cs hR hRows).1; rw [hpair] at hd; exact hd
    have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
      intro rs' h0; rw [env.rcv] at h0; obtain rfl := Option.some.inj h0; rfl
    have hts : row.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
          row.last_ack_sent.val ≤ row.recv.next.val ∧
          row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
      intro hon tc htc
      have hon' : rxTsOn { row with now := eff } = true := by
        show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hon]
      have hsync := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto
        { row with now := eff } { row with now := eff } x
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
        env.ts_some env.ts_sync rfl (by intro h0; cases h0) rfl rfl rfl (Nat.le_refl _) hon' tc htc
      obtain ⟨hsome, -, -, -, -, -, hall⟩ := hm.ts_sync hft hon
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hsome (by rw [hsr]; exact conn.State.noConfusion))
      obtain ⟨-, -, -, -, a5, a6⟩ := hall tc0 htc0
      exact ⟨hsync.1, hsync.2.1, hsync.2.2.1, hsync.2.2.2, a5, a6⟩
    have hece : row.agreed.ecn = .On ∨ row.state = .SynSent →
        (eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true) := by
      intro on
      have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
        rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
        simp only [show x.d.ceHonored = false from rfl, show (x.d.action == RxAction.process) = false from rfl,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [h0]; exact (hm.ecn_sync hft).2.2.2.1 on
    have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok (c := c1')
      (t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetI hfits.1 hfits.2.1 rfl rfl rfl
      F.clock_eq.symm
    have hitem := TcpLayerTopHandshakeSynRecvArmRstItem.owedItem_replyRst_ts item x segIn.ip
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) present ecr
      (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
      hm hft hnetI (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
      (by show seg.header.ack = UInt32.ofNat item.seq.val; rw [hseg_hdr, hiseq, F.sg_fields.2.1])
      hiack hifl hfits.1 hfits.2.1
    have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
    obtain ⟨hrel4, hat4, hon4⟩ := TcpLayerTopHandshakeSynRecvRstArm.arrive_replyRst_synRecv_step_rel
      (s' := s4) (x := x) (m := segIn.ip)
      (hs'_ck := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact F.cookies2) (hs'_am := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact F.cookie_ack_mtu2) (hs'_dev := by obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem howe; rw [h]; exact F.device_mtu2)
      (stamp := TcpLayerTopHandshakeSynRecvArmRstItem.rstStamp present ecr)
      (more := TcpLayerTopHandshakeSynRecvArmRstItem.rstMore inc x segIn.ip)
      (item := item) (b := .Upward (.Transport proto dg))
      (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
      hRel hR hRows hNB hDue hslot hsr hcs_nm hm hnetI rfl hack
      (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
      hcross hq hxt hb hfits
      hretRoute hdispatch (by simp [x, ChallengeArrivalOk, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced]) hrecv eff hn
      (Nat.le_of_eq (by rw [h4clk])) hts hece rfl hipf (by rw [h4clk]; exact F.eff_eq)
      (startEq.trans F.owed_start) hcap4 hlen4 hroom hold4 hnew4 hitem
      (keyEq.trans F.key_eq) (turnEq.trans F.turn) h4rep (adviceEq.trans F.advice_owed)
      (maskEq.trans F.deferred_mask) (atEq.trans F.deferred_at)
      (by rw [rowsEq]; exact F.back_count c1') (fun j hj => by rw [rowsEq]; exact F.back_other c1' j hj)
      (by rw [rowsEq]; exact F.back_at c1')
    exact ⟨sfT, _, harr, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hrel4)), hat4, hon4⟩
  | process hverd hflags hact hstep _ hcross =>
    exact hprocTaken F H hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq
      hnet_pair htake_arr wr hrw hnot env hcross hopen hce' hceOn hgen hverd hflags hact hstep hsegrel

#print axioms synRecv_of_outcome_taken_plus

end TcpLayerTopHandshakeSynRecvDuePlus
