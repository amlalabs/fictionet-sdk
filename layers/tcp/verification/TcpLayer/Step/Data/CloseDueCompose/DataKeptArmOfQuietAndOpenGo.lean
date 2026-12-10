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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Arrive.Due.Close.DataKeptArm
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.CloseDueCompose.DataStillDueOfOpenGo
import TcpLayer.Lemmas.Data.CloseDueCompose.LastAckFinAckedDueClosed
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveClosingDueSurvive
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopTimersTickRtoOk (TickRecordInputs)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCloseDueCompose

variable {cookieKey : Option TcpCookieKey}

section DataStillDue

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Complete `DataKeptArm` eliminating `dataStillDue`**, taking unicast
`dataQuietEst` and `dataQuietOther` (at `effNow base effective`)
plus `challengeCountOk`, `openDataGoInputs`, and `unaIssCrossingOffers`. -/
theorem dataKeptArm_of_quiet_and_open_go [noCookie : NoCookieKey cookieKey]
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (openDataGoInputs : (OpenDataGoInputs cookieKey))
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto)
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key cookieKey s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        DestinationUnicast b →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key cookieKey base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TcpLayerTopDataArriveDueClose.DataKeptArm mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s l h now b at_ row net bytes sy ce rows after1 cT0 events cs' _ _ openRow due unicast relS
    hex targetS publicRun hstep htick frame curSlot curState rel1 _ rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : effNow base now = effNow s now := by rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : stepped base now = { base with clock := effNow base now } := by
    unfold stepped effNow; split_ifs <;> rfl
  have heffT : (effNow base now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
    rw [effNow_val]; unfold Machines.Rfc.clock; rw [← relS.clock_inv.clock_eq]
  have slotC : SlotSome mem (stepped base now) at_ row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC; obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have a17 := (hwfA.connected h4t).config_valid
  have a18 := (hwfA.connected h4t).estimate_bounded
  have a26 := (hwfA.connected h4t).congestion_wf
  have hnsA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
      (effNow base now) hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (stepped base now) at_ (effNow base now) row cT backC hmutC hrun
  obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
  have hclk1 : after1.clock = effNow base now := frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped base now).rows at_ row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]; simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1; obtain rfl := TcpLayerScoreboard.ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur; obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
        hslot) h4t
  have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
        cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [effNow_val]; omega
  have hstepA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn).now.val
      ≤ (effNow base now).val := by
    show (if effNow base now > row.now then effNow base now else row.now).val ≤ _
    by_cases hgt : effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
    cT (effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst cT (effNow base now) prem1 open1 hnow1 hset1 hka1
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (stepped base now) net' sp dp = ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC, matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  have hreached : Machines.callTime (effNow base now) ≤ after1.clock.val := by
    rw [hclk1]; exact TcpLayerStepClock.callTime_le _
  have heff_after : effNow after1 (effNow base now) = effNow base now :=
    (TcpLayerStepClock.effNow_of_le after1 _ hreached).trans hclk1
  have hng : ¬ (TcpLayerStepClock.clockAt (effNow base now) > after1.clock) := by
    intro hc
    have hv : after1.clock.val < (TcpLayerStepClock.clockAt (effNow base now)).val := hc
    rw [TcpLayerStepClock.clockAt_val] at hv
    omega
  have hroute1 : (if ce then after1 = after1 ∧ effNow base now = effNow base now
      else TcpObsEq mem after1 (if TcpLayerStepClock.clockAt (effNow base now) > after1.clock
          then { after1 with clock := TcpLayerStepClock.clockAt (effNow base now) } else after1) ∧
        effNow base now = (if TcpLayerStepClock.clockAt (effNow base now) > after1.clock
          then TcpLayerStepClock.clockAt (effNow base now) else after1.clock)) := by
    cases ce
    · simp only [Bool.false_eq_true, ↓reduceIte, hng]
      exact ⟨TcpObsEq.refl mem after1, hclk1.symm⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have notdue : ¬ (cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (effNow after1 (effNow base now)).val ∧ cT.timers.wake.val < seq.FAR.val) := by
    rw [heff_after]
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := openClosingTimer_not_reached cT (effNow base now) (open_ne open1).2.1
      (fun inactive => (nb1.time_wait_only at_ cT cSlot1 inactive).1) hka1.2
    have hka' := hka1.1
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val then
      dataStillDue_of_open_go challengeCountOk openDataGoInputs unaIssCrossingOffers
        (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now) at_ cT
        hb ha hn hd hsy hce unicast (le_of_eq (congrArg UScalar.val hclk1))
        (by rw [← hclk1]; exact rel1.clock_inv.clock_lt_far) relP clockP targets1
        open1 hfixed hper
    else
      match open_cases open1 with
      | .inl hs =>
        dataQuietEst (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now)
          at_ cT hb ha hn hd hsy hce unicast hroute1 relP clockP targets1 hs (notdue hper)
      | .inr hs =>
        dataQuietOther (effNow base now) b rel1 proto dg src dst net bytes sy ce after1 (effNow base now)
          at_ cT hb ha hn hd hsy hce unicast hroute1 relP clockP targets1 hs (notdue hper)
  have hclk0 : Tcp.step_clock mem base now = ok (effNow base now, { base with clock := effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := effNow base now } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem { base with clock := effNow base now } at_ (effNow base now) =
      ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1
    hmut1 open1 hfixed hrep hadv rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok
    rel1.clock_inv.owed_len_le rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ := keep_finish (L0 := l) htake0 obs relA at1 on1 atP
    onP atA onA heffT ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end DataStillDue

#print axioms dataKeptArm_of_quiet_and_open_go

end TcpLayerTopDataCloseDueCompose
