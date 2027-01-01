import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfSrRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.SynRecvNonProcessStepPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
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
open TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenQuietWaits clears_waits_of_write waitedRow_marker synRecv_nonProcess_step_plus
  nonProcExtra_of_unsent_run nonProcExtra_of_sr_run)
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvClassifyEnv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvArms

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-! ## A segment the sent row drops -/

/-- **Carried drop / ACK on a sent row**, through
`synRecv_nonProcess_step_plus`, the row's challenge state by `nonProcExtra_of_sr_run`. -/
theorem synRecv_arm_nonProc_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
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
      Tcp.take mem s net bytes syns traffic now deviceMtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The reset ring has room or the row would owe no reset.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The row's step and the classifier's `nonProc` outcome.
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row sg) =
        ok (.None, c'))
    (act : RxAction) (throttled off : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (ordinary : act = .replyAck → passiveSynRetry inc.agreed inc.proto
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act false rs.queued none throttled) = false)
    (refusal : off = TcpLayerEcnRefused.refusesEcn inc.proto
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act false rs.queued none throttled))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act false rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      inc.proto (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act false rs.queued none throttled))
    (hrow : NonProcRow (TcpEffect.ecnOffIf off { row with now := eff }) c')
    (hece : c'.ecn.ece_owed = (TcpEffect.ecnOffIf off row).ecn.ece_owed)
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true)
    (silent : act = .dropSilent → c'.ack_owed = true → row.ack_owed = true)
    (hnc : crossingSynAck inc.proto
      (openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        act false rs.queued none throttled) = false)
    -- the SYN,ACK sent, the run as the classifier read it, the segment, no crossing mark,
    -- and the throttle's reading
    (hsent : row.send.iss.val < row.send.max.val)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (.None, c'))
    (hsegrel : SegRel sg seg)
    (_hnotCross : ¬ TcpLayerTopHandshakeSynRecvClassify.CrossingTimestampOutcome
      { row with now := eff } c' sg (arrOf srcA dstA segIn seg).arrival .None)
    (hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false)
    (hthrottle : throttled = true → act = .dropSilent ∧
      ∃ challenged, conn.Conn.owe_challenge_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } = ok challenged ∧
        challenged.incarnation.ack_owed = false)
    (hinv_at : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
      c'.incarnation.recv_cold.invalid_ack_at =
        if TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') inc.agreed inc.proto
            (openRxWithThrottle { row with now := eff } eff.val segIn.bytes
              (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled) &&
            !TcpEffect.invalidAckWithinPace { row with now := eff } then
          eff
        else row.incarnation.recv_cold.invalid_ack_at) :
    TakenQuietWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
  have hft0 : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hwin, hcnt⟩ := (hRowsPlus.reads hslot hlast).challenge_sync hft0
  have hle0 : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
    (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hle0
  have wf0 := timedSlot
  have sendRing := wf0.send_wf (LetGo.not_of_state (show row.state = _ from hsr))
  let board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rttConfig, rtt, _, _, _, _, _, _, _,
    congestion, _⟩ := hConnected (by show HasFourTuple row.state; exact hft0)
  have hextra := nonProcExtra_of_sr_run (net := netSwap (netOf net))
    (rb := config.receive_bytes (slotRecordId at_ row)) (key := key) segIn.ip env sendRing wf0.planning board congestion rttConfig rtt
    hsegrel rfl hsent (Nat.le_trans hwin hle0) hcnt hgen hact hdisc (fun _ => hrecvN)
    (show c'.state = _ from congrArg (·.state) hrow.eq) hthrottle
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
      c' = owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt :=
    ⟨_, _, _, _, _, _, hrow.eq⟩
  -- The take writes the row back.
  obtain ⟨sfT, htk, hobsT⟩ := synRecv_take_none F hsr wr hrw hnot hopen
  have harr := htake_arr _ _ htk
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair act false rs.queued none
  have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
    intro hst
    show (match row.agreed.stamps with | .On => true | .Off => false) = true
    rw [hst]
  have hF_gen := F.generation
  have H := synRecv_nonProcess_step_plus (hs'_ck := F.cookies2) (hs'_dev := F.device_mtu2)
    (x := openRxWithThrottle { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival act false
      rs.queued none throttled)
    (m := segIn.ip)
    (s' := { ({ s2 with rows := back2 (some (TcpEffect.waitedRow (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt))) } :
      Tcp M Bf Rn Rw Ow) with
        reports_owed := (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt).reports.pending || s2.reports_owed })
    eff off ak ow ch ece cm invAt hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm (hact.symm) ordinary
    refusal hnc
    (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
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
    hrow.challenge_le
    (by show eff.val = s2.clock.val; rw [F.clock2])
    hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
    (fun _ => hact.elim (fun drop => Or.inr ⟨Or.inl drop, silent drop⟩) Or.inl)
    (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) ?hts rfl hece hextra hrow.limited
    (TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := { row with now := eff })
      hm.invalid_ack_sync hft heff_far rfl hinv_at)
  case hts =>
    -- Timestamps: the row's timestamp fields are unchanged and its clock did not go back.
    intro hst tc htc
    have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff }
      (owing (TcpEffect.ecnOffIf off { row with now := eff }) ak ow ch ece cm invAt) _
      (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
      env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
    have hts := hm.ts_sync hft hst
    obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; intro h0; cases h0))
    have h6 := hts.2.2.2.2.2.2 tc0 htc0
    exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
  obtain ⟨hR1, hAt, hOT⟩ := H
  exact ⟨_, _, harr, (TcpLayerFlow.tcpTopInvPlus_of_flowsObs hobsT (hR1)), hAt, hOT,
    clears_waits_of_write hslot ((hobsT.2.2 at_).trans (F.back_at _))
      (fun j ne => (hobsT.2.2 j).trans (F.back_other _ j ne)) (waitedRow_marker (fun _ => rfl))⟩

#print axioms synRecv_arm_nonProc_taken_plus
end TcpLayerTopRowsInvPlusArriveSynRecvArms
