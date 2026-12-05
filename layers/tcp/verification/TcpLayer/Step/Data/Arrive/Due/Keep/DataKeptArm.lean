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
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Arrive.Due.Close.DataKeptArm
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveClosingTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveDueKeep

section tick

open TcpLayerTopTimersTickRow

variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- The keep-alive deadline only moves later when the RTO grows and the
fields it reads otherwise stay. -/
private theorem keepAliveDeadline_mono {r r' : conn.Conn B E}
    (h1 : r'.keep_alive_ms = r.keep_alive_ms) (h2 : r'.state = r.state)
    (h3 : r'.keep_alive_owed = r.keep_alive_owed) (h4 : r'.send.max = r.send.max)
    (h5 : r'.send.una = r.send.una) (h6 : r'.keep_alive_from = r.keep_alive_from)
    (h7 : r'.probes_unanswered = r.probes_unanswered) (h8 : r.rtt.rto.val ≤ r'.rtt.rto.val)
    (h9 : r'.last_keep_alive = r.last_keep_alive) :
    keepAliveDeadline r ≤ keepAliveDeadline r' := by
  unfold keepAliveDeadline
  rw [h1, h2, h3, h4, h5, h6, h7, h9]
  dsimp only
  split_ifs <;> omega

end tick

section arm

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The arm of `dataDue` whose tick keeps the open row**
(`TcpLayerTopDataArriveDueClose.DataKeptArm`; RFC 9293 §3.10.7.4,
§3.8.6.1). The public take is the general take on `start`, which stepped its
clock and ticked the row to `after` without changing its state. The ticked row
is settled and a fixed point of the tick (`tick_settles_open`,
`tick_fixed_open`), so the rest of the take is the take on `after` at the same
clock (`take_general_retake`), whose arrival the quiet producers give:
`dataQuietEst` / `dataQuietOther` (their exact types) when the ticked row is
not due, `dataStillDue` when its persist timer is still reached. -/
theorem data_kept_arm
    (dataQuietEst : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataQuietOther : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t)
    (dataStillDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpLayerTopDataGeneralDefs.TcpObsEq mem base
             (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false → IsOpenDataState row.state →
        TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row →
        (row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TcpLayerTopDataArriveDueClose.DataKeptArm mem laws config key := by
  intro s l h now b at_ row net bytes sy ce rows after1 cT0 events cs' _ _ openRow due _ relS
    hex targetS publicRun hstep htick frame curSlot curState rel1 _ rows1 nb1 due1 at1 on1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : TcpLayerStepClock.effNow base now = TcpLayerStepClock.effNow s now := by
    rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (TcpLayerStepClock.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : TcpLayerStepClock.stepped base now =
      { base with clock := TcpLayerStepClock.effNow base now } := by
    unfold TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    split_ifs <;> rfl
  have heffT : (TcpLayerStepClock.effNow base now).val =
      (tcpHostForm config.receive_bytes key).clock l now := by
    rw [TcpLayerStepClock.effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  -- the take's tick of the row
  have slotC : SlotSome mem (TcpLayerStepClock.stepped base now) at_ row := by
    rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ :=
    laws.rows.1 (TcpLayerStepClock.stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := TcpLayerScoreboard.ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have a17 := (hwfA.connected h4t).config_valid
  have a18 := (hwfA.connected h4t).estimate_bounded
  have a26 := (hwfA.connected h4t).congestion_wf
  have hnsA : ({ row with now := if TcpLayerStepClock.effNow base now > row.now
      then TcpLayerStepClock.effNow base now else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if TcpLayerStepClock.effNow base now > row.now
        then TcpLayerStepClock.effNow base now else row.now } : conn.Conn Bf Rn)
      (TcpLayerStepClock.effNow base now) hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerStepClock.effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (TcpLayerStepClock.effNow base now).val ∧
      row.timers.wake.val < seq.FAR.val) ∨
      (TcpLayerStepClock.effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true))
      from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (TcpLayerStepClock.stepped base now) at_
    (TcpLayerStepClock.effNow base now) row cT backC hmutC hrun
  have hbl : backToListen row.state cT.state = false := by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  rw [hbl] at htickC
  simp only [Bool.false_eq_true, ↓reduceIte] at htickC
  obtain ⟨-, hafter⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (htick.symm.trans htickC))
  -- the ticked host
  have hclk1 : after1.clock = TcpLayerStepClock.effNow base now :=
    frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (TcpLayerStepClock.stepped base now).rows at_
    row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]
    simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1
  obtain rfl := TcpLayerScoreboard.ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur
  obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  -- the ticked row is settled and a fixed point of the tick
  have premA : TickPremises row := TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA
      hslot) h4t
  have prem1 : TickPremises cT := TcpLayerTopTimersTickCloseRow.tick_premises
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1
      cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (TcpLayerStepClock.effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [TcpLayerStepClock.effNow_val]
    omega
  have hstepA : ({ row with now := if TcpLayerStepClock.effNow base now > row.now
      then TcpLayerStepClock.effNow base now else row.now } : conn.Conn Bf Rn).now.val
      ≤ (TcpLayerStepClock.effNow base now).val := by
    show (if TcpLayerStepClock.effNow base now > row.now
      then TcpLayerStepClock.effNow base now else row.now).val ≤ _
    by_cases hgt : TcpLayerStepClock.effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if TcpLayerStepClock.effNow base now > row.now
      then TcpLayerStepClock.effNow base now else row.now } : conn.Conn Bf Rn)
    cT (TcpLayerStepClock.effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst cT (TcpLayerStepClock.effNow base now)
    prem1 open1 hnow1 hset1 hka1
  -- a segment that finds the row on `base` finds the ticked row
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (TcpLayerStepClock.stepped base now) net' sp dp =
        ok (some at_) := by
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
  -- the arrival on the ticked host
  have hng : ¬ (TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now) > after1.clock) := by
    intro hc
    have hv : after1.clock.val < (TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now)).val := hc
    rw [hclk1, TcpLayerStepClock.clockAt_val] at hv
    have := TcpLayerStepClock.callTime_le (TcpLayerStepClock.effNow base now)
    omega
  have hroute1 : (if ce then after1 = after1 ∧
        TcpLayerStepClock.effNow base now = TcpLayerStepClock.effNow base now
      else TcpObsEq mem after1 (if TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now) > after1.clock
          then { after1 with clock := TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now) }
          else after1) ∧
        TcpLayerStepClock.effNow base now =
          (if TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now) > after1.clock
            then TcpLayerStepClock.clockAt (TcpLayerStepClock.effNow base now) else after1.clock)) := by
    cases ce
    · simp only [Bool.false_eq_true, ↓reduceIte, hng]
      exact ⟨TcpObsEq.refl mem after1, hclk1.symm⟩
    · exact ⟨rfl, rfl⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have notdue : ¬ (cT.timers.persist.val ≤ (TcpLayerStepClock.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (TcpLayerStepClock.effNow base now).val ∧
        cT.timers.wake.val < seq.FAR.val) := by
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := (nb1.time_wait_only at_ cT cSlot1 (open_ne open1).2.1).1
    have hka' : ¬ (cT.keep_alive_at.val ≤ (TcpLayerStepClock.effNow base now).val ∧
        cT.keep_alive_at.val < seq.FAR.val) := hka1
    rw [hTW] at sWake
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (TcpLayerStepClock.effNow base now).val ∧
        cT.timers.persist.val < seq.FAR.val then
      dataStillDue (TcpLayerStepClock.effNow base now) b rel1 proto dg src dst net bytes
        sy ce after1 (TcpLayerStepClock.effNow base now) at_ cT hb ha hn hd hsy hce
        hroute1 relP clockP targets1 open1 hfixed hper
    else
      match open_cases open1 with
      | .inl hs =>
        dataQuietEst (TcpLayerStepClock.effNow base now) b rel1 proto dg src dst net
          bytes sy ce after1 (TcpLayerStepClock.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
      | .inr hs =>
        dataQuietOther (TcpLayerStepClock.effNow base now) b rel1 proto dg src dst net
          bytes sy ce after1 (TcpLayerStepClock.effNow base now) at_ cT hb ha hn hd hsy
          hce hroute1 relP clockP targets1 hs (notdue hper)
  -- the public take answers the same
  have hclk0 : Tcp.step_clock mem base now =
      ok (TcpLayerStepClock.effNow base now,
        { base with clock := TcpLayerStepClock.effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := TcpLayerStepClock.effNow base now }
      net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem
      { base with clock := TcpLayerStepClock.effNow base now } at_
      (TcpLayerStepClock.effNow base now) = ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (TcpLayerStepClock.effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1
    hmut1 open1 hfixed hrep hadv rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok
    rel1.clock_inv.owed_len_le rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ := keep_finish (L0 := l) htake0 obs relA at1 on1 atP
    onP atA onA heffT ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

#print axioms data_kept_arm

end arm
end TcpLayerTopDataArriveDueKeep
