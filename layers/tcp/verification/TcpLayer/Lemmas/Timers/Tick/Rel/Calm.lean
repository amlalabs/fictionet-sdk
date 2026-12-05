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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Rel
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # Phase 4 (`TcpLayerTopTimersTickRelCalm`): a due tick that logs nothing gives `TickRowOut`

* `hasFourTuple_of_due`: a row whose tick is due has a four-tuple (LISTEN and CLOSED rows
  keep their wake at `FAR`, and TIME-WAIT has one).
* `output_tick_exists`: `Conn::tick` answers for a row with a four-tuple and its slot
  facts.
* `tick_row_out_calm`: the arrival tick is due and `Conn::tick` takes a branch that logs
  nothing (`TickCalm`): `TickRowOut` with nothing logged.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalm
open TcpLayerTopTimersTickCalmRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickEarly
open TcpLayerTopTimersTickRelOut
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRelCalm

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem hasFourTuple_of_due {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (h : SlotInv laws config key cs l clk ro ao i row) (hdue : TickDue row now) :
    HasFourTuple row.state := by
  have hcl := h.slot_wf.closed
  have hli := h.slot_wf.listener
  have hFar : row.timers.wake = seq.FAR →
      ¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) := by
    intro hw ⟨_, h2⟩; rw [hw] at h2; exact Nat.lt_irrefl _ h2
  cases hst : row.state with
  | Closed =>
    rcases hdue with hw | ⟨hs, _⟩
    · exact absurd hw (hFar (hcl hst).2.1)
    · rw [hst] at hs; cases hs
  | Listen =>
    rcases hdue with hw | ⟨hs, _⟩
    · exact absurd hw (hFar (hli hst).1)
    · rw [hst] at hs; cases hs
  | _ => trivial

theorem output_tick_exists
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} (now : U64)
    (h : SlotInv laws config key cs l clk ro ao i row) (hft : HasFourTuple row.state) :
    ∃ row1, output.Conn.tick bR bM eR eM row now = ok row1 := by
  obtain ⟨iss, una, flight, mss, configEq, valid, bounded, rtoMin, rtoMax, idle⟩ := tick_premises h hft
  obtain ⟨row1, htick, _⟩ := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now
    iss una flight mss configEq valid bounded rtoMin rtoMax idle
  exact ⟨row1, htick⟩

/-- The selected row can complete the timer check inside `arrive_row_with`.
Finite wakes run the exact native tick. A quiet check only advances the
row clock, including for listeners reached by redispatch. -/
theorem arrival_row_tick_exists
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} (now : U64)
    (slot : SlotInv laws config key cs l clk ro ao i row) :
    ∃ ready, TcpLayerTopDataGeneralRowWith.rowTick bR bM eR eM row now = ok ready ∧
      ((row.timers.wake ≤ now ∧ row.timers.wake < seq.FAR) →
        output.Conn.tick bR bM eR eM row now = ok ready) ∧
      (¬ (row.timers.wake ≤ now ∧ row.timers.wake < seq.FAR) →
        ready = { row with now := if now > row.now then now else row.now }) := by
  by_cases wake : row.timers.wake ≤ now ∧ row.timers.wake < seq.FAR
  · have due : TickDue row now := Or.inl wake
    obtain ⟨ready, native⟩ := output_tick_exists bR bM eR eM now slot
      (hasFourTuple_of_due slot due)
    refine ⟨ready, ?_, (fun _ => native), (fun quiet => False.elim (quiet wake))⟩
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, Bool.and_eq_true, decide_eq_true_eq, wake,
      ↓reduceIte]
    exact (output_tick_bumped bR bM eR eM row now).trans native
  · refine ⟨_, ?_, (fun due => False.elim (wake due)), (fun _ => rfl)⟩
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, Bool.and_eq_true, decide_eq_true_eq, wake,
      ↓reduceIte]

#print axioms arrival_row_tick_exists

/-- The due tick with no host events keeps the same incarnation histories. -/
theorem tick_row_out_calm_with_records {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : TickDue row now)
    (hcalm : TickCalm { row with now := if now > row.now then now else row.now } now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      TcpTopRel mem laws config key s' l h ∧ RowsInv mem laws config key s' cs l ∧
      NotBeforeInv mem laws s' cs l ∧ DueInv mem laws s' cs l := by
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s.rows at_
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, ok_inj hr]
  have hsi := slotInv_of_invs hRel.clock_inv hRel.host_queue rows notBefore due hslot
  have hft := hasFourTuple_of_due hsi hdue
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    with hrow0
  have hle : row.now.val ≤ row0.now.val := by
    change row.now.val ≤ (if now > row.now then now else row.now).val
    split
    · rename_i hg; have : row.now.val < now.val := hg; omega
    · exact le_refl _
  have hclk : row0.now.val ≤ s.clock.val := by
    change (if now > row.now then now else row.now).val ≤ s.clock.val
    have := hRel.clock_inv.row_now_le at_ row hslot
    split
    · rw [hnow]
    · exact this
  obtain ⟨row1, hrun⟩ := output_tick_exists mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst now hsi hft
  have hrun0 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 now = ok row1 :=
    (output_tick_bumped _ _ _ _ row now).trans hrun
  -- the wake is reached: the tick is due and TIME-WAIT is not
  have hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val := by
    rcases hdue with hw | htw
    · exact hw
    · exact absurd htw hcalm.1
  have hrunT : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TickRun
    dsimp only
    simp only [hwake, true_or, ↓reduceIte]
    exact hrun0
  -- the row facts of the calm tick
  obtain ⟨_, hst, _, _, _⟩ :=
    slotInv_tick_calm _ _ _ _ (slotInv_now_bump hsi hle hclk) hft hnow.symm hcalm hrun0
  have kept := tick_row_calm_rel hRel reads rows notBefore due hnow hslot hmut' hft hcalm hrun0
  have result : TickRowOut mem laws config key s l h at_ row now closed s' := by
    apply tick_row_out_of_due hslot hmut' (Or.inl hwake) hrunT (Or.inl hst) _ htick
    exact ⟨[], by simpa only [List.append_nil] using kept.1,
      fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil⟩
  have direct : backToListen row.state row1.state = false := by
    rw [hst, backToListen_same]
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut' hrunT, direct] at htick
  simp only [Bool.false_eq_true, ↓reduceIte] at htick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htick)
  exact ⟨result, kept⟩

#print axioms tick_row_out_calm_with_records

/-- A due tick that logs nothing gives the row outcome. -/
theorem tick_row_out_calm {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : TickDue row now)
    (hcalm : TickCalm { row with now := if now > row.now then now else row.now } now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (tick_row_out_calm_with_records hRel reads rows notBefore due hnow hslot hdue hcalm htick).1

include laws in
/-- Listener settlement always answers for a valid occupied slot, whether
it retains the returned listener or closes a conflicting one. -/
private theorem settle_listen_exists_for_tick
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn)
    (slot : SlotSome mem s at_ row) :
    ∃ closed after, Tcp.settle_listen mem s at_ = ok (closed, after) := by
  classical
  by_cases conflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_
      row.ends.local_port row.bound
  · obtain ⟨rs, row2, _, closedRow, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    obtain ⟨back, _, settled⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec
      laws s at_ row row2 slot conflict closedRow
    exact ⟨true, _, settled⟩
  · exact ⟨false, s, TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec
      laws s at_ row slot conflict⟩

/-- An actually due occupied slot has a successful native tick and arrival
entry. Ordinary rows retain the exact writeback; listener returns settle
before the captured report and advice flags are raised. -/
theorem tick_row_for_take_due_exists
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn}
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (inv : SlotInv laws config key cs l clk ro ao at_ row)
    (slot : SlotSome mem s at_ row) (due : TickDue row now) :
    ∃ row1 back closed after,
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1 ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) ∧
      Tcp.tick_row_for_take mem s at_ now = ok (closed, after) ∧
      (backToListen row.state row1.state = false →
        closed = stateClosed row1.state ∧
        after = raiseFlags row1 { s with rows := back (some row1) }) := by
  obtain ⟨row1, native⟩ := output_tick_exists mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst now inv (hasFourTuple_of_due inv due)
  obtain ⟨count, counted, inBounds, observed⟩ := slot
  obtain ⟨o, back, read, readMut⟩ := laws.rows.1 s.rows at_
  rw [observed] at read
  cases ok_inj read
  have trigger : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rcases due with wake | ⟨_, finite | far⟩
    · exact Or.inl wake
    · have order : row.timers.wake.val ≤ row.timers.time_wait.val := by
        rw [inv.timers_wake_eq]
        exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
      exact Or.inl ⟨order.trans finite.1, lt_of_le_of_lt order finite.2⟩
    · exact Or.inr far
  have run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simp only [TickRun, trigger, ↓reduceIte]
    exact (output_tick_bumped _ _ _ _ row now).trans native
  have entry := tick_row_for_take_spec mem s at_ now row row1 back readMut run
  by_cases relisten : backToListen row.state row1.state = true
  · have updatedSlot : SlotSome mem { s with rows := back (some row1) } at_ row1 := by
      obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back readMut row1
      refine ⟨count, sameCount.trans counted, inBounds, ?_⟩
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
      rw [reads]; simp
    obtain ⟨closed, settled, settlement⟩ := settle_listen_exists_for_tick
      (laws := laws) { s with rows := back (some row1) } at_ row1 updatedSlot
    refine ⟨row1, back, closed, raiseFlags row1 settled, native, readMut, ?_, ?_⟩
    · simpa only [relisten, ↓reduceIte, settlement, bind_ok, uncurry_apply_pair] using entry
    · intro no; rw [relisten] at no; cases no
  · have no : backToListen row.state row1.state = false := Bool.eq_false_iff.mpr relisten
    refine ⟨row1, back, stateClosed row1.state, raiseFlags row1 { s with rows := back (some row1) },
      native, readMut, ?_, fun _ => ⟨rfl, rfl⟩⟩
    simpa only [no, Bool.false_eq_true, ↓reduceIte] using entry

#print axioms tick_row_for_take_due_exists

end

end TcpLayerTopTimersTickRelCalm
