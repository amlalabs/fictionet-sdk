import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.ProbeOwedLate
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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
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
import TcpLayer.Lemmas.Data.General.Predicted.Step.SynAckedOfRows
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.FindForCongr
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
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts runSack runSackLen CloseRun)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked arrivalClock_val)
open TcpLayerTopCloseArriveTotal (SyncState arrive_open_general_with_sync_total_spec)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvEndNextDefs (SlotWf slotWf_of_rowsInv)
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- Open data states matching `openEnv_of_slot`'s 6-state disjunction. -/
private theorem open_data_state6 {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
      st = .CloseWait ∨ st = .Closing ∨ st = .LastAck := by
  cases st with
  | Established => exact Or.inl rfl
  | FinWait1 => exact Or.inr (Or.inl rfl)
  | FinWait2 => exact Or.inr (Or.inr (Or.inl rfl))
  | CloseWait => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | _ => simp [IsOpenDataState] at h

/-- On any `IsOpenDataState` row with `OpenEnv` and `Established → SND.UNA ≠ ISS`,
`arrive_open_with` at `now1` returns `ok (.None, final)` AND agrees with the
unified `CloseRun` (`arrive_open_general_with`) execution. -/
theorem arrive_open_with_open_data_reduce_and_total {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (ce : Bool) (now1 : U64)
    (openRow : IsOpenDataState row.state)
    (wf : SlotWf deviceMtu laws config last l nm { row with now := now1 })
    (sound : ColdMaskSound { row with now := now1 })
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws)
      { row with now := now1 } a p rs)
    (hsyn : ({ row with now := now1 } : conn.Conn B E).state = .Established →
      ({ row with now := now1 } : conn.Conn B E).send.una ≠
        ({ row with now := now1 } : conn.Conn B E).send.iss)
    (fit : sg.at.val + sg.text.val ≤ bytes.length) (text : sg.text.val ≤ 65535) :
    ∃ final : conn.Conn B E,
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now1 } decoded sg bytes ce
          (TcpEffect.rowSynOffer { row with now := now1 } sg) = ok (.None, final) ∧
      CloseRun mem row decoded sg bytes ce now1 .None final := by
  let row0 : conn.Conn B E := { row with now := now1 }
  have htw : row0.incarnation.state ≠ .TimeWait := (open_data_state_ne openRow).2.1
  have hns : row0.incarnation.state ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  have hsync : SyncState row0.state := open_data_sync_state openRow
  have hspec := TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ce (TcpEffect.rowSynOffer row0 sg) htw (Or.inl hns)
  change arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 decoded sg bytes ce (TcpEffect.rowSynOffer row0 sg) =
    if sackUsed row decoded sg ce = true then
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes
        decoded.options.sack decoded.options.sack_len ce
    else
      arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes at hspec
  cases hsu : sackUsed row decoded sg ce with
  | true =>
    obtain ⟨final, hrun⟩ :=
      arrive_open_general_with_sync_total_spec row0 sg bytes
        decoded.options.sack decoded.options.sack_len ce hsync wf sound fit text
    refine ⟨final, ?_, ?_⟩
    · rw [hspec, hsu]
      simp only [↓reduceIte]
      exact hrun
    · unfold CloseRun runSack runSackLen
      simp only [hsu, ↓reduceIte]
      exact hrun
  | false =>
    obtain ⟨final, hopen⟩ :=
      arrive_open_total_of_sync row0 sg bytes hsync wf sound fit text
    have hgen := TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 final .None sg bytes env hsyn text hopen
    refine ⟨final, ?_, ?_⟩
    · rw [hspec, hsu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hopen
    · unfold CloseRun runSack runSackLen
      simp only [hsu, Bool.false_eq_true, ↓reduceIte]
      exact hgen

/-! ## Section 4: Unified quiet `TcpEffect.takeGeneral` step & `dataQuietEst` / `dataQuietOther` -/

variable {M Bf Rn Rw Ow : Type}

/-- Unified quiet `TcpEffect.takeGeneral` step for any `IsOpenDataState` row
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`) with `FIN = false`. -/
theorem dataQuiet_open_step
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now effective : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (traffic : U8)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (_rel0 : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (unicast : DestinationUnicast b)
    (hsy : syns_of dg = ok sy)
    (hce : dg.traffic_class = traffic)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu base
      (l ++ (if TcpEffect.ceOf traffic then [] else
          [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) h)
    (hclk : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
      (l ++ (if TcpEffect.ceOf traffic then [] else
          [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)]))
      effective = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (target : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (notDue : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val))
    (go : (DataQuietGoStep cookieKey deviceMtu))
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock base effective } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock base effective } inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (row' : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L nm row' inc →
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed (entries inc.log)
        row'.incarnation.challenge.window_ms.val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if TcpEffect.ceOf traffic then [] else [.clockTick t]
    ∃ i after es, TcpEffect.takeGeneral mem base net bytes sy traffic effective deviceMtu = ok (.Row i, after) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t : Nat := r.clock l now
  let prelude : List (CallsEv Msg) := if TcpEffect.ceOf traffic then [] else [.clockTick t]
  let L0 : List (CallsEv Msg) := l ++ prelude
  let now1 : U64 := arrivalClock base effective
  have hnow1_eff : now1 = effNow base effective := arrivalClock_eq_effNow base effective
  have quiet : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := by
    rw [hnow1_eff]; exact notDue
  have hnow1_eq : now1.val = max (callTime effective) base.clock.val := arrivalClock_val base effective
  have hnow1_t : now1.val = t := by
    rw [hnow1_eq, rel.clock_inv.clock_eq]
    exact hclk
  -- Unpack `TargetsRow` and align with `(proto, dg, src, dst, net, bytes, sy, (TcpEffect.ceOf traffic))`
  obtain ⟨proto', dg', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec,
    hsy', hign, hfind, hslot, hfin_eq⟩ := target
  have hdg_eq : dg' = dg := by
    have heq := hb'.symm.trans hb
    cases heq
    rfl
  rw [hdg_eq] at ha' hd' hsy'
  have hsrcdst := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
  rw [hsrcdst.1, hsrcdst.2] at hn'
  have hnet_eq : net' = net := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
  have hbytes_eq : bytes' = bytes := Result.ok_injective (hd'.symm.trans hd)
  have hsy_eq : sy' = sy := Result.ok_injective (hsy'.symm.trans hsy)
  rw [hnet_eq, hbytes_eq] at hdec
  rw [hsy_eq, hnet_eq] at hign
  rw [hnet_eq] at hfind
  subst hce
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_fit, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hseg_fl]
    exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false :=
    flags_fin_false_of_u8 sg.flags hfin_u8
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  -- Step `base` clock to `now1` (`s1`) with `[.clockTick t]`
  obtain ⟨relC0, atC0, onC0⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core effective []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
  have hs1_eq : s1 = TcpLayerStepClock.stepped base effective := by
    rw [TcpLayerStepClock.stepped_eq, ← hnow1_eff]
  let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
  have rel1 : TcpTopRel mem laws config key cookieKey deviceMtu s1 L h := by
    rw [hs1_eq]
    simpa only [L, L0, List.append_nil, hclk] using relC0
  have atC : r.At t [.clockTick t] := by
    simpa only [List.append_nil, hclk] using atC0
  have onC : OnTime r L0 [.clockTick t] t t := by
    simpa only [List.append_nil, hclk] using onC0
  have hL : r.clock L now1 = t := by
    have hlat_le : r.latest L0 ≤ t := by
      rw [← rel.clock_inv.clock_eq, ← hnow1_t, hnow1_eq]
      exact Nat.le_max_right _ _
    have latestClock : r.latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at hlat_le rfl
    change max (Machines.callTime now1) (r.latest L) = t
    have := TcpLayerStepClock.callTime_le now1
    rw [latestClock]; omega
  -- Bump slot `at_` row clock to `now1` (`s1b`, `row0`)
  have hle : row.now.val ≤ now1.val := by
    have h0 := rel.clock_inv.row_now_le at_ row hslot
    omega
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 at_ row := hslot
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows at_
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows at_ row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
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
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) at_ = _
        rw [eread]; simp }
  have rel1b : TcpTopRel mem laws config key cookieKey deviceMtu s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b at_ row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  -- Witness & `OpenEnv` on `s1b`
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  obtain ⟨csBase, -, -, hNbBase, -⟩ := rel.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf at_ row0 hslot1b).connected h4t0).matched
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId at_ row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId at_ row0) with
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
        (hRows.slot_wf at_ row0 hslot1b).connected h4t0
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
    (Nat.lt_of_le_of_lt (rel1b.clock_inv.row_now_le at_ row0 hslot1b)
      rel1b.clock_inv.clock_lt_far)
    (TcpLayerTopTimersWaits.probe_owed_late_of_slot rel1b.clock_inv hR hRows hDue hslot1b hst6 hlast hmatch le_rfl)
  -- Addresses, ports, and `Arrival`
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
    decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;>
      first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [ha] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hn] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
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
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb ha hn, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (TcpEffect.ceOf dg.traffic_class) = true then TcpEffect.ceOf dg.traffic_class
      else false) = true →
      arv.ce = true := by
    intro hc
    change TcpEffect.ceOf dg.traffic_class = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  -- Native run of `arrive_row_with_mtu` -> `arrive_open_with` -> `CloseRun`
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
    row0 row0 base.key (mtu := deviceMtu) (micros := base.micros) decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port (TcpEffect.ceOf dg.traffic_class) (TcpEffect.rowSynOffer row0 sg) now1 htick
    (open_data_open_with_state openRow)
  have hwf1b := slotWf_of_rowsInv hRows hslot1b
  have hsound1b := hRows.cold_mask_sound _ _ hslot1b
  have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot1b
  obtain ⟨final, hopen_with, hrun⟩ :=
    arrive_open_with_open_data_reduce_and_total row decoded sg bytes (TcpEffect.ceOf dg.traffic_class) now1
      openRow hwf1b hsound1b env hsyn_est (by omega) (by omega)
  have harr : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key base.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf dg.traffic_class)
      (TcpEffect.rowSynOffer row0 sg) now1 deviceMtu =
        ok (.None, TcpEffect.waitedRow final) := by
    rw [hrow, hopen_with, TcpEffect.thenWaits_ok]
  -- `TcpEffect.takeGeneral` clock & lookup setup on `base`
  have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
    rw [TcpLayerStepClock.step_clock_ite]
    dsimp only [now1, arrivalClock]
    split <;> rfl
  have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
      rfl (fun _ => rfl) _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    intro ⟨far, _⟩
    have bound : now1.val < seq.FAR.val := by
      rw [hnow1_eff, effNow_val]
      exact rel.clock_inv.call_max_lt_far effective
    rw [far] at bound
    exact Nat.lt_irrefl _ bound
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  -- Classify the general run across `reset`, `nonProc`, and `ackStage`
  have hnow0_far : row0.now.val < seq.FAR.val :=
    Nat.lt_of_le_of_lt (rel1b.clock_inv.row_now_le at_ row0 hslot1b) rel1b.clock_inv.clock_lt_far
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with (config.receive_bytes (slotRecordId at_ row0)) key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun hnow0_far
  have hnow0 : row0.now.val = r.clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns (TcpLayerReset.closeReport_aborted hns (open_data_state_ne openRow).2.1) env.next_lim env.wnd_le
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
    have idle : TcpEffect.waitedRow final = final := TcpEffect.waitedRow_idle (by subst hc'; rfl)
      (TcpEffect.finUnsent_none final (by subst hc'; rfl))
    rw [idle] at harr
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws
      base net bytes sy dg.traffic_class effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 (challenge L _ row0 inc hmatch)
      (fun ht => absurd ht Bool.false_ne_true) (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf at_ row0 hslot1b
    have hnr : row0.reset = conn.Reset.None :=
      hRows.live_no_reset at_ row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb_read
      ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv at_ row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (Or.inl ⟨rfl, rfl⟩)
      (by rw [env.phase]; rfl) rfl rfl rfl
      hwf.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId at_ row0) t .aborted
    refine ⟨at_, afterR, [.clockTick t] ++ [ev1, ev2], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle hinv_at =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt :=
      ⟨_, _, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base net
      bytes sy dg.traffic_class effective now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step
      hle quiet htw harr
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 (challenge L _ row0 inc hmatch)
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row0)) deviceMtu key) inc.agreed
          inc.proto row0.now.val = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t0 hnow0_far
          (config.receive_bytes (slotRecordId at_ row0)) key rfl]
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
    have hece' : row0.agreed.ecn = .On ∨ row0.state = .SynSent →
        (eceOn (inc.proto ++ [.received xN]) = true ↔
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).ecn.ece_owed = true) := by
      intro on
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
        exact (hmatch.ecn_sync h4t0).2.2.2.1 on
    have hrep_owed : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl)
      (hdrop_ack := fun _ received => absurd received (open_data_state_ne openRow).2.2.2.1)
      (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm
      (fun _ => TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.phase) (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl hrep_owed hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
      hrowN.challenge_le rfl (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t0 hnow0_far rfl hinv_at)
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨at_, afterN, [.clockTick t] ++ [evN], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b hsound1b hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows at_
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows at_ row0 back' emut' (TcpEffect.waitedRow final)
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some (TcpEffect.waitedRow final))
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = r.clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow final)) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) at_ = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hce' hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (hss := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2) (handoffIssued := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1) rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb_read hout
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base
      net bytes sy dg.traffic_class effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr
    let after : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId at_ row0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
        samp) m :: rest
    have relA : TcpTopRel mem laws config key cookieKey deviceMtu after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨at_, after, [.clockTick t] ++ es, htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using relA)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at atS
        exact atS event inStep at' time
    · intro recover
      rw [hL] at onS
      simpa only [L, L0, prelude, List.append_assoc] using onS (onC recover)

section Producers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 5: Direct producers for `dataQuietEst`, `dataQuietOther` and data arrivals -/

/-- **Direct discharge of `dataQuietEst`** (`row.state = .Established`, `FIN = false`,
not due at `effNow base effective`, unicast destination): requires only
`challengeCountOk` and `DataQuietGoInputs` (zero `unaIssCrossingOffers`, zero
`closeCrossingSynAck`). -/
theorem dataQuietEst_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : (DataQuietGoInputs cookieKey deviceMtu)) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (traffic : U8) base effective at_ row,
        let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if TcpEffect.ceOf traffic then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → dg.traffic_class = traffic →
        (if TcpEffect.ceOf traffic then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, TcpEffect.takeGeneral mem base net bytes sy traffic effective deviceMtu = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro s l h now b rel0 proto dg src dst net bytes sy traffic base effective at_ row _ _ _
    hb ha hn hd huni hsy hce _ rel hclk htarg hest hnotDue
  have hopen : IsOpenDataState row.state := by simp [IsOpenDataState, hest]
  obtain ⟨_, -, hRowsB, -, -⟩ := rel.witness
  have htarg0 := htarg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := htarg0
  have hne := una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hest]; decide)
  exact dataQuiet_open_step now effective b proto dg src dst net bytes sy traffic at_ row
    rel0 hb ha hn hd huni hsy hce rel hclk htarg hopen hnotDue
    (dataQuietGoStep_of_inputs dataQuietGoInputs)
    (fun hu => absurd hu hne)
    challengeCountOk

end Producers

#print axioms arrive_open_with_open_data_reduce_and_total
#print axioms dataQuiet_open_step
#print axioms dataQuietEst_live
end TcpLayerTopDataArriveQuiet
