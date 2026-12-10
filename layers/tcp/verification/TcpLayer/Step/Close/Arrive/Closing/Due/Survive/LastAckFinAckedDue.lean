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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Due
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Survive.TickTimed
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.LastAckCloseStep
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.LastAck.Row
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingGo
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTickRowForTake TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueSurvive

variable {cookieKey : Option TcpCookieKey}

open TcpLayerTopCloseArriveClosingTick (TickPremises rowTick_after_tick)

variable {M Bf Rn Rw Ow : Type}

/-- **LAST-ACK -> CLOSED after a due tick that keeps the row**
(RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE):
`TcpLayerTopCloseArriveClosingLastAck.lastAck_fin_acked` without its
no-timer premise. -/
theorem lastAck_fin_acked_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (hlaR : row.state = .LastAck)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (tickOut : ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key cookieKey s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key cookieKey s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key cookieKey L h (arrivalClock s now) s')
    (kept : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state)
    (log : ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      ∀ (s2 : Tcp M Bf Rn Rw Ow) (L2 : List (CallsEv Msg)) cs inc,
      TcpTopRel mem laws config key cookieKey s2 L2 h →
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s2 L2 b i row1 hasFin →
      row1.state = .LastAck →
       s2.clock = arrivalClock s now →
      ActiveRowInc mem laws s2 cs L2 i row1 inc →
      ∀ dg src dst net bytes decoded sg (segSpec : TcpProtoSpec.Segment),
        DecodedArrival b dg src dst net bytes decoded sg →
        Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) →
        ∃ (x : Rx) (rsE : List (Entry Msg)),
          x.t = (arrivalClock s now).val ∧ x.bytes = tcpOcts bytes.val ∧
          x.arrival = dgArrival dg net segSpec ∧ x.d.action = .process ∧
          TcpLayerTopCloseArriveClosingLastAck.FinAckedLog config.receive_bytes key net dst inc x rsE
        (hostStaleOffer (toHostLog L2) cs (slotRecordId i row1) inc)
        (hostHandedOff (toHostLog L2) cs (slotRecordId i row1) inc) (inc.own.any Ev.isRebuilt)) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      (∀ dg src dst net bytes decoded sg, DecodedArrival b dg src dst net bytes decoded sg →
        TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem row1 decoded sg bytes (dgCeBit dg)
          row1.now) →
      ArriveObl mem laws config key cookieKey s l h now b := by
  intro row1 hrun1 acked0
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hlaR
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rcases state with h | h <;> rw [h] <;> trivial
  -- the take path
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3 (fun _ _ => due)
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  -- the clock tick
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
  have rel1 : TcpTopRel mem laws config key cookieKey s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    have := TcpLayerStepClock.callTime_le now1
    omega
  -- the take's tick of the row, due at the arrival clock
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨closed, s1b, row0, esR, backT, htk, -, hrun0, hs2, hrow0now, -, -, -, -, hslot1b,
      hclosed, -⟩ :=
    TcpLayerTopCloseArriveClosingDue.close_due_tick rel1 hslot1 state now1 rfl due
      (fun closed' s' htk' => (tickOut s1 L closed' s' rel1 hslot1 rfl htk').1)
  have hstate0 : row0.state = row.state := kept row0 hrun0
  have state0 : row0.state = .Closing ∨ row0.state = .LastAck := hstate0 ▸ state
  have hcl0 : closed = false := by
    cases closed with
    | false => rfl
    | true =>
      exfalso
      have hc := hclosed.mp rfl
      rw [hstate0] at hc
      exact (close_state_ne state).1 hc
  subst hcl0
  have htk1 : Tcp.tick_row_for_take mem { s1 with clock := now1 } i now1 = ok (false, s1b) := htk
  obtain ⟨esT, rel1b, atT, ownT, onT⟩ := (tickOut s1 L false s1b rel1 hslot1 rfl htk).2
  let L1 : List (CallsEv Msg) := L ++ esT
  have hL1 : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L1 now1 = t := by
    have hat : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L now1) esT := by
      rw [hL, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (L ++ esT) now1 = t
    rw [clock_append_at hat, hL]
  have onT' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) L esT t t := by
    rw [← hnow1_t]; exact onT
  have hs1b_clk : s1b.clock = now1 := by rw [hs2]; rfl
  have hs1b_rep : s1b.reports_owed = (row0.reports.pending || s1.reports_owed) := by rw [hs2]; rfl
  -- the second tick inside `arrive_row_with` changes nothing
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := rel1.witness
  have premA : TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1.clock_inv rel1.host_queue hRowsA hNbA hDueA
        hslot1) h4t
  have h4t0' : HasFourTuple row0.state := by rcases state0 with h0 | h0 <;> rw [h0] <;> trivial
  obtain ⟨csB, -, hRowsB, hNbB, hDueB⟩ := rel1b.witness
  have prem0 : TickPremises row0 :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs rel1b.clock_inv rel1b.host_queue hRowsB hNbB hDueB
        hslot1b) h4t0'
  have hwakeA := hNbA.timers_wake_eq i row hslot1
  have hleA : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have htickA : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now1 > row.now then now1 else row.now } now1 = ok row0 := by
    unfold TickRun at hrun0
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte] at hrun0
    exact hrun0
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨-, htick⟩ := rowTick_after_tick
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if now1 > row.now then now1 else row.now } row0 now1 premA prem0 state hstepA
    hwakeA due htickA hstate0
  -- the tick keeps the ends
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot1
  have a17 := (hwfA.connected h4t).config_valid
  have a18 := (hwfA.connected h4t).estimate_bounded
  have a26 := (hwfA.connected h4t).congestion_wf
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := by
    show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) now1 hnsA
      hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hcT : cT = row0 := TcpLayerArrive.ok_inj (htc.symm.trans htickA)
  subst cT
  have hends0 : row0.ends = row.ends := hendsT
  have hdet : row1 = row0 := tickRun_det hrun1 hrun0
  subst row1
  -- the record of the ticked row
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := by rcases state0 with h | h <;> rw [h] <;> trivial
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
  -- addresses and ports
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := by rw [← hends0]; exact hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hla0 : row0.state = .LastAck := hstate0.trans hlaR
  -- the run and the endpoint log
  have hacked := acked0
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hacked dg src dst net bytes decoded sg harrival
  obtain ⟨segSpec, hrec_net, hfl_s, hack_s, hsrcp_s, hdstp_s⟩ :=
    TcpLayerTopCloseArriveClosingLastAck.decode_received_seg_facts hdec hseg
  obtain ⟨hdis_f, -⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  have hact : ActiveRowInc mem laws s1b cs L1 i row0 inc :=
    ⟨hslot1b, (close_state_ne state0).1, hlast, hmatch⟩
  have hfind1b : Tcp.find_for mem s1b net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_after_same_ends hRows hslot h4t hslot1b h4t0 hends0 hfind
  have hsel1b : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey s1b L1 b i row0 hasFin :=
    ⟨⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
        hign, hfind1b, hslot1b, hfin_eq⟩,
     ⟨cs, inc, hR, hRows, hNb, hDue, hact⟩⟩
  have hinc_mem := List.mem_of_getLast? hlast
  obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsE, htrk, hno1⟩ :=
    log row0 hrun0 s1b L1 cs inc rel1b hsel1b hla0 hs1b_clk hact dg src dst net bytes decoded sg
      segSpec harrival hrec_net
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hnd : Lookup.discardsIngress x.arrival = false := by
    rw [hxarr]
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  -- the row's send facts
  have hwf0 := hRows.slot_wf i row0 hslot1b
  have hiss_lo := (hwf0.connected h4t0).iss_min
  have hiss_una := (hwf0.connected h4t0).iss_le_una
  have huna_nxt := (hwf0.connected h4t0).una_le_next
  have hnxt_max := (hwf0.connected h4t0).next_le_max
  have hmax_lim := (hwf0.connected h4t0).max_lt_limit
  have hflight := (hwf0.connected h4t0).send_room
  have hmaxw := (hwf0.connected h4t0).max_window_limit
  have hfin_wf := (hwf0.connected h4t0).fin_sent
  have hmax_buf := hRows.send_max_le_buf i row0 hslot1b h4t0
  have huna_iss := (hRows.syn_una_iss_sync i row0 hslot1b h4t0).2
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [hla0] at h1 <;> cases h1
  have hiss_lt_max : row0.send.iss.val < row0.send.max.val := by omega
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch.phase_eq]; unfold rowPhase; rw [hla0]
  have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hmatch.snd_sync h4t0 hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
  have hss := hmatch.state_sync h4t0
  rw [hla0] at hss
  obtain ⟨-, -, hla_log, -⟩ := hss
  have hnss : row0.state ≠ .SynSent := by rw [hla0]; exact conn.State.noConfusion
  obtain ⟨rs, hrs, -, hfinDone, -, hpeerFin, -⟩ := hmatch.rcv_sync h4t0 hnss
  have hdone : rs.finDone = true := by
    rw [hfinDone, ← hpeerFin]
    have hla' := hla_log
    unfold lastAck at hla'
    simp only [Bool.and_eq_true] at hla'
    exact hla'.2
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    intro hne; rw [hest] at hne; cases hne
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- the log after the arrival
  obtain ⟨_net0, _hnet0, _hown, hev_inc⟩ :=
    (hR.1 (slotRecordId i row0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl_s]; exact hack_flag
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row0.send.una.val sg.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row0.send.una sg.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla0 hev_inc hiss_una (by omega) (span_of_room hflight)
      hfin_wf hmax_buf huna_iss x sg.ack.val ack.val row0.send.max_window.val hact_proc hack_x
      (by rw [hxs, hack_s]) sg.ack.hBounds (by omega) hlift_v hin.window_range hmaxw hfin
  have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
    (by
      intro e he
      rw [List.mem_singleton] at he
      subst he
      refine ⟨rfl, fun r hr => ?_⟩
      cases hr
      rw [hxs, hfl_s]; exact hsyn)
    (hRows.all_syns_ws (slotRecordId i row0) hmatch.in_names inc hinc_mem)
  -- the native run closes the row
  have hreset0 := hRows.live_no_reset i row0 hslot1b (by rw [hla0]; exact conn.State.noConfusion)
  have inactive0 : row0.state ≠ .SynReceived := by
    rw [hla0]
    exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg bytes _ _ _ reply final row0 hrun hrst hunsent0 hchecks
    ⟨hsyn, rfl⟩ hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws config hwf0 env hla0 hreset0 (now1 := now1) (by rw [hrow0now]) hack hlift hin hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨hreply, hframe⟩ := hstop hnotgo
  have hnone : reply = .None := by
    simpa only [hdrop, TcpLayerTopDataGeneralOpenBranch.stepReply] using hreply
  subst hnone
  have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i row0 final now1 := by
    rw [hframe]; exact hclose0
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 htick
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla0))))))
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer row0 sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
        (close_state_ne state0).2.1))
    (Or.inl (close_state_ne state0).2.2.1)
    (by
      change row0.state ≠ .SynReceived
      rw [hla0]
      exact conn.State.noConfusion)
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s1b.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 =
        ok (.None, final) := by
    have hkey : s1b.key = s.key := by rw [hs2]; rfl
    rw [hkey, hrow, hroute]; exact hrun
  -- the take
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_after_tick mem laws
    s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 hclk1 htk1 hslot1b state0 harr
    (Or.inl hclose.state)
  -- the host step
  have hcLnow : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L now = t := by
    have latestClock : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    have hle_t : Machines.callTime now ≤ t := by
      show Machines.callTime now ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now
      unfold Machines.Rfc.clock; omega
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  have hcL1now : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L1 now = t := by
    have hat : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock L now) esT := by
      rw [hcLnow, ← hnow1_t]; exact atT
    show (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (L ++ esT) now = t
    rw [clock_append_at hat, hcLnow]
  obtain ⟨es, hrel', hat, htime, -⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
    config key now b rel1b
    hR hRows hNb hDue hact hcs_eq hla0 (by rw [hs1b_clk]) (by rw [hcL1now]; exact hnow1_t)
    hb_eq haddr hnet hbytes
    hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
    hxt hxb hxarr hact_proc hnd hrs hdone hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
    hrsE htrk hno1 hclose
  let afterT : Tcp M Bf Rn Rw Ow := { s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed }
  let afterS : Tcp M Bf Rn Rw Ow := { s1b with clock := now1, rows := rows_final, reports_owed := true }
  have heq : afterT = afterS := by
    show ({ s1b with rows := rows_final, reports_owed := final.reports.pending || s1b.reports_owed } : Tcp M Bf Rn Rw Ow) =
      ({ s1b with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
    simp only [hclose.reports, Bool.true_or]
    rw [← hs1b_clk]
  rw [hcL1now] at hat htime
  refine ⟨.Done, afterT, harrive_of afterT htake, trivial, Or.inl ⟨[.clockTick t] ++ esT ++ es, ?_, ?_, ?_,
    (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  · rw [heq]
    exact (by simpa only [L1, L, List.append_assoc] using hrel' :
      TcpTopRel mem laws config key cookieKey afterS (l ++ ([.clockTick t] ++ esT ++ es)) (h ++ [.below b]))
  · intro event member at' time
    rcases List.mem_append.mp member with inPre | inStep
    · rcases List.mem_append.mp inPre with inClock | inTick
      · exact atC event inClock at' time
      · exact (atT event inTick at' time).trans hnow1_t
    · exact hat event inStep at' time
  · intro recover
    simpa only [L1, L, List.append_assoc] using htime (onT' (onC recover))

#print axioms lastAck_fin_acked_due

end TcpLayerTopCloseArriveClosingDueSurvive
