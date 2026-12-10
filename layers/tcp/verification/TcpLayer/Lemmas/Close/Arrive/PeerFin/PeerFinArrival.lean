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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import (TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep cookieKey)
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts crossingSynAck_false_of_no_syn runSack runSackLen CloseRun)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerTickRowForTake

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArrivePeerFin

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 4: Quiet peer-`<FIN>` arrival on any open data row -/

variable {M Bf Rn Rw Ow : Type}

/-- **A quiet peer-`<FIN>` arrival on an open data row** (`Established`, `FinWait1`,
`FinWait2`, `CloseWait`; RFC 9293 §3.10.7.4).

With no wake timer due at `arrivalClock s now`:
* group-addressed datagrams are discarded (`arrive_close_transport`);
* `<FIN>` bypasses header prediction (`arrive_open_with_reduce_spec`);
* the native run returns (`peer_fin_returns`) and is classified by
  `classify_general_with`:
  - `<RST>` at `RCV.NXT`: closes the row via `arrive.Conn.reset`, writes it back
    with `take_general_open_ticked_closed`, and queues `Aborted` via
    `arrive_reset_step_rel`;
  - dropped / challenge-ACK / PAWS / missing-TS / unacceptable segment: writes
    back the `owing` row via `take_general_open_ticked` and keeps `TcpTopRel`
    via `arrive_nonProcess_step_rel`;
  - ACK stage: `open_data_ack_always_go` proves `step = .Go`, then `PeerFinGoStep`
    + `arrive_process_step_rel_of_out` + `take_general_open_ticked` close the
    step.

Named inputs: `PeerFinGoStep`, `CrossingOffers` only when `SND.UNA = ISS` (when
`SND.UNA > ISS` the connection is already established), and the challenge-ACK
counter bound (`challenge`). -/
theorem peerFin_arrival_quiet
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (go : (PeerFinGoStep cookieKey))
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, true, selected.target, .inr ⟨openRow, rfl⟩⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]
    exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  -- The take path (`take_with_ce` -> `take_general`)
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    Or.inr ⟨openRow, rfl⟩
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- The clock tick
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (TcpLayerStepClock.stepped s now) := by
    have hrows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
      unfold TcpLayerStepClock.stepped; split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock, TcpLayerStepClock.stepped]
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key none s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    have := TcpLayerStepClock.callTime_le now1
    omega
  -- The ticked row
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := ecount
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
        rw [eread]; simp }
  have rel1b : TcpTopRel mem laws config key none s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b i row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  -- The record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf i row0 hslot1b).connected h4t0).matched
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row0.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    by_cases hu : row.send.una = row.send.iss
    · exact offers hu L _ inc hmatch
    · obtain ⟨_, hiss_una, hun, hnm, _⟩ :=
        (hRows.slot_wf i row0 hslot1b).connected h4t0
      have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; exact open_data_rowPhase (c := row0) openRow
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- Addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  -- The segment the host form reads
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  -- Segment facts the classifier reads
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true
    rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- The actual run of the ticked row (`FIN = true` bypasses header prediction)
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 htick (open_data_open_with_state openRow)
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer row0 sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
        (open_data_state_ne openRow).2.1))
    (Or.inr hfin_u8)
    (open_data_state_ne openRow).2.2.2.1
  dsimp only at hroute
  -- The take setup
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) :=
    fun far => Nat.lt_irrefl _ (far.1 ▸ (show now1.val < seq.FAR.val from rel1.clock_inv.clock_lt_far))
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  -- The run and its classification
  obtain ⟨reply, final, hrun⟩ := peer_fin_returns now b rel selected openRow dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg)
      (TcpEffect.rowSynOffer row0 sg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have hnow0_far : row0.now.val < seq.FAR.val :=
    Nat.lt_of_le_of_lt (rel1b.clock_inv.row_now_le i row0 hslot1b) rel1b.clock_inv.clock_lt_far
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun hnow0_far
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt (fun ht => absurd ht Bool.false_ne_true) (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max (callTime now1) now1.val; exact (max_eq_right (TcpLayerStepClock.callTime_le now1)).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.challenge_le rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.recv_ring) (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key none afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle hinv_at =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt :=
      ⟨_, _, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ openRow hclk1
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨hlim, hint, hcnt⟩ := challenge L _ inc hmatch
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hlim hint hcnt
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf config.receive_bytes key) inc.agreed
          inc.proto row0.now.val = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t0 hnow0_far
          config.receive_bytes key rfl]
        exact hp)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl)
      (hdrop_ack := fun _ received => absurd received (open_data_state_ne openRow).2.2.2.1)
      (x := xN) (m := m)
      (s' := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).reports.pending ||
          (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed })
      (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm
      (fun _ => TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.phase) (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max (callTime now1) now1.val; exact (max_eq_right (TcpLayerStepClock.callTime_le now1)).symm)
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t0 hnow0_far rfl hinv_at)
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key none afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, hgo_reply⟩ := hstep
    have hwf1b := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot1b
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b (hRows.cold_mask_sound _ _ hslot1b)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hnone := hgo_reply rfl
    subst hnone
    -- The processed row written back, and the Go machinery's output for it
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
        (s.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some final) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some final)) i = _
      rw [eread']; simp
    obtain ⟨processed⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    -- The host step
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
            processed.honored_ecn processed.receive_queue processed.timestamp_sample).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out
      (handoffIssued := Or.inl (open_data_state_ne openRow).2.2.2.1) rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb processed.output
      (by change now1.val = max (callTime now1) now1.val; exact (max_eq_right (TcpLayerStepClock.callTime_le now1)).symm) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat' (Or.inl (open_data_state_ne openRow).2.2.2.2)
    -- The take writes the same row back
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1
      net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr ⟨processed.output.not_closed, processed.output.not_listen⟩
    let after : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = i
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
        processed.honored_ecn processed.receive_queue processed.timestamp_sample) m :: processed.events
    have relA : TcpTopRel mem laws config key none after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using relA :
        TcpTopRel mem laws config key none after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact (atS event inStep at' time).trans hL
    · intro recover
      have recoverStep : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).Recoverable L
          ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1) :=
        hL.symm ▸ onC recover
      have timely : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).Recoverable (L ++ es)
          ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock L now1) :=
        onS recoverStep
      rw [hL] at timely
      simpa only [L, List.append_assoc] using timely

#print axioms peerFin_arrival_quiet

/-- **Top-level producer for `CloseArrivalInputs.peer_fin` / `CloseArrivalLeaves.peer_fin`**:
splits on whether the selected open data row has a wake timer due at `arrivalClock s now`,
routing the quiet branch through `peerFin_arrival_quiet` and the due branch to `onDue`. -/
theorem peerFin_arrival
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row true)
    (openRow : IsOpenDataState row.state)
    (go : (PeerFinGoStep cookieKey))
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers { row with now := arrivalClock s now }
        inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm { row with now := arrivalClock s now } inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key cookieKey s l h now b)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  by_cases quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
  · exact peerFin_arrival_quiet now b rel selected openRow quiet go offers challenge
  · exact onDue (Classical.not_not.mp quiet)

#print axioms peerFin_arrival

end TcpLayerTopCloseArrivePeerFin
