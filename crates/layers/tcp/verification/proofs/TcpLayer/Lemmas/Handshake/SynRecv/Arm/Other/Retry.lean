import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRelOfCursor
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.RetryRow
import TcpLayer.Lemmas.Advice.RowMatch
import TcpLayer.Lemmas.Timers.RowTimersKept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # Phase 1 (`Handshake`): a SYN-RECEIVED row sends its SYN,ACK again

A repeated SYN of the passive open, at IRS with no other control bit and no text, reaches a
SYN-RECEIVED row whose SYN,ACK was sent, outside the invalid-ACK pace
(`classify_synReceived`'s `retrySynAck` outcome). The row becomes
`TcpEffect.passiveSynRetryRow`: SND.NXT goes back to ISS, the row owes output and the pace
clock restarts, so the SYN,ACK goes out again. The log gains `.received x` for the decision
`openRx … .replyAck`, whose owed reply the specification reads as `.synAck`
(`passiveSynRetry`).

`synRecv_arm_retry_rewound` gives `TcpTopRel`, `At`, `OnTime` and the witness of the grown
log for the rewound row (`rewoundRow`), through
`TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel_of_cursor` with the cursor at ISS.
`synRecv_arm_retry_step` adds the host's answer below R1, where the retry leaves the rewound
row; past R1 the row also owes negative advice (`RetryR1.lean`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvHeard (heardRow HeardMask)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmOtherRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The passive SYN retry on a SYN-RECEIVED row, the rewound row written back: the relation
after it and the witness of the grown log. -/
theorem synRecv_arm_retry_rewound {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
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
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    -- The row's step and the classifier's `retrySynAck` outcome.
    {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    {off : Bool} {mask : U8}
    (refusal : off = TcpLayerEcnRefused.refusesEcn inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (kept : HeardMask off mask { row with now := eff })
    (quiet : ectEver inc.proto = false)
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = false) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let x : Rx := (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none)
    let ev : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x segIn.ip)⟩)
    let row' := rewoundRow (heardRow off mask row) eff
    let s' : Tcp M Bf Rn Rw Ow := { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
      reports_owed := row'.reports.pending || s2.reports_owed }
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
    r.At (r.clock l now) [ev] ∧
    OnTime r l [ev] (r.clock l now) (r.clock l now) ∧
    ∃ cs', (∀ n, cs' n = if n = slotRecordId at_ row then
        init ++ [{ inc with own := inc.own ++ [.entry (.received x segIn.ip)] }] else cs n) ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧ NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
  intro r x ev row' s'
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : x.d.action ≠ .process := by
    show RxAction.replyAck ≠ RxAction.process
    decide
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have heff_far : eff.val < seq.FAR.val := by
    have := TcpLayerStepClock.callTime_lt_far now
    have := hRel.clock_inv.clock_lt_far
    rw [F.eff_eq]; omega
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .replyAck false rs.queued none
  have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn { row with now := eff } = true := by
    intro hst
    show (match row.agreed.stamps with | .On => true | .Off => false) = true
    rw [hst]
  have eligible : ∀ (rb' : Usize) (key' : Std.Array U8 32#usize),
      TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb' deviceMtu key') inc.agreed inc.proto x = true := by
    intro rb' key'
    rw [TcpLayerTopDataGeneralRxAction.invalidAckPaceEligible_passive_retry rb' key' inc.agreed
      inc.proto x env.phase (Or.inr rfl) retry]
    simp [env.our_syns]
  have tracked0 : TcpLayerTopFrame.Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l
      (slotRecordId at_ row) (TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff })
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x segIn.ip)]) :=
    TcpLayerTopRowReads.passiveRetryOwedSync (row := row) (l' := l) hm env.una_iss rfl
      (by rw [TcpLayerTopFrame.appendOwn_proto]; rfl) rfl retry
  have tracked : TcpLayerTopFrame.Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l
      (slotRecordId at_ row) row'
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x segIn.ip)]) := by
    by_cases reached : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS
    · rw [passiveSynRetryRow_of_reached (row := heardRow off mask row) reached] at tracked0
      exact TcpLayerTopFrame.Fld.row_frame _
        (fun p _ => TcpLayerTopAdviceEntry.advised_parts_symm _ p) tracked0
    · rw [passiveSynRetryRow_of_below (row := heardRow off mask row) reached] at tracked0
      exact tracked0
  -- The idle timer is armed again from the fields of the rewound row.
  have timers : TcpLayerRowTimers.RowTimers row' := by
    have held := TcpLayerRowTimers.RowTimers.of_inv hNB hslot
    have inputs := TcpLayerRowTimers.TimerInputs.of_slot hRows hslot
    obtain ⟨idle, noKeepAlive, off, -, due⟩ := held.idle_deadlines_exact
    exact .rearmed ⟨inputs.keep_alive_ms, inputs.user_timeout_ms, fun four =>
        let ⟨iss, from_, since, heard, rto⟩ := inputs.clocks four
        ⟨iss, from_.trans hle, since.trans hle, heard.trans hle, rto⟩⟩
      noKeepAlive off idle (KaOwedDue.frame due rfl rfl rfl rfl rfl rfl rfl hle rfl (ready := fun _ ⟨eligible, _⟩ => by
        change TcpEffect.KeepAliveEligible row.state at eligible
        rw [hsr] at eligible
        rcases eligible with is | is | is <;> cases is)) held.timers_wake_eq
  have synFirst : row.send.iss.val ≤ row.send.next.val :=
    (congrArg UScalar.val env.una_iss).symm.le.trans (hRows.connected hslot hft).una_le_next
  have step := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel_of_cursor
    (nx := row.send.iss) (x := x) (m := segIn.ip) (s' := s') (row' := row') (now := now)
    (b := .Upward (.Transport proto dg))
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (.inl (by rw [env.phase]; intro h0; cases h0)) hcs_nm hm (Or.inl rfl)
    (.inr ⟨rfl, env.una_iss, rfl, tracked⟩) hnc
    (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, x, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced])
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
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.of_refusal refusal rfl hsr quiet
      (TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => .inl rfl) timers
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    env.challenge_le (by show eff.val = s2.clock.val; rw [F.clock2]) hle kept.deferred kept.cold
    (fun _ => rfl) id (fun _ => Or.inl rfl)
    (by
      -- Timestamps: the row's timestamp fields are unchanged and its clock did not go back.
      intro hst tc htc
      have hT := tsState_snoc_open_stay inc.agreed inc.proto { row with now := eff } row' x
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws env.ts_now
        env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _) (hon_of hst) tc htc
      have hts := hm.ts_sync hft hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 (by rw [hsr]; intro h0; cases h0))
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩)
    (TcpLayerTopDataArriveRfcCore.eceOwed_unprocessed hm hsr hne rfl off)
    (TcpLayerTopInv.invalidAckSync_snoc_received_proto (row := { row with now := eff })
      hm.invalid_ack_sync hft heff_far rfl (fun rb' key' => by
        rw [eligible rb' key', unpaced]; rfl))
    (persisted := .of_eq rfl)
    (wakes := fun wake finite => (wake finite).imp_left fun rest => ⟨rest.1, rest.2.mono le_rfl
      (Nat.sub_le_sub_right synFirst _) rfl fun _ _ => synFirst.trans⟩)
    (started := fun _ _ _ _ acked => absurd (congrArg UScalar.val env.una_iss).symm acked.ne)
    (hs'_gen := F.generation) (hs'_ck := F.cookies2) (hs'_am := F.cookie_ack_mtu2) (hs'_dev := F.device_mtu2)
  exact step

/-- The passive SYN retry below R1: the take, the relation after it and the witness of the grown
log. -/
theorem synRecv_arm_retry_step {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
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
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    {off : Bool} {mask : U8}
    (refusal : off = TcpLayerEcnRefused.refusesEcn inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (kept : HeardMask off mask { row with now := eff })
    (quiet : ectEver inc.proto = false)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = false)
    (below : ¬ row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let x : Rx := (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none)
    let ev : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x segIn.ip)⟩)
    let row' := TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }
    let s' : Tcp M Bf Rn Rw Ow := { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
      reports_owed := row'.reports.pending || s2.reports_owed }
    (∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s'.flows } s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
    r.At (r.clock l now) [ev] ∧
    OnTime r l [ev] (r.clock l now) (r.clock l now) ∧
    ∃ cs', (∀ n, cs' n = if n = slotRecordId at_ row then
        init ++ [{ inc with own := inc.own ++ [.entry (.received x segIn.ip)] }] else cs n) ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧ NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by
  intro r x ev row' s'
  have hrow : row' = rewoundRow (heardRow off mask row) eff := passiveSynRetryRow_of_below below
  -- The take writes the row back; below R1 the arrival's reply is none.
  obtain ⟨sfT, htkT, hobsT⟩ := synRecv_take_none F hsr wr hrw hnot hopen
  rw [waitedRow_syn (row := TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }) (by
    change row'.send.una = row'.send.iss
    rw [hrow]
    exact env.una_iss)] at hobsT
  have harr := htake_arr _ _ htkT
  have step := synRecv_arm_retry_rewound F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret
    hbelow_eq hnet_pair env refusal kept quiet hrecvN retry unpaced hnc
  have hs' : s' = { ({ s2 with rows := back2 (some (rewoundRow (heardRow off mask row) eff)) } : Tcp M Bf Rn Rw Ow) with
      reports_owed := (rewoundRow (heardRow off mask row) eff).reports.pending || s2.reports_owed } := by
    show { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
      reports_owed := row'.reports.pending || s2.reports_owed } = _
    rw [hrow]
  refine ⟨⟨sfT, harr, hobsT⟩, ?_⟩
  rw [hs']
  exact step

#print axioms synRecv_arm_retry_rewound
#print axioms synRecv_arm_retry_step

end TcpLayerTopHandshakeSynRecvArmOtherRetry
