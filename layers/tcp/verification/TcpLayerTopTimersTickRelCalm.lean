import TcpLayerTopTimersTickRelOut
import TcpLayerTopTimersTickCalmRel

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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hli, _⟩ := h.slot_wf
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := h.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, a21, _, _, _,
    _, a26, _⟩ := hfr hft
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4⟩ := h.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  obtain ⟨row1, htick, _⟩ := TcpLayerTopTimersTickRto.output_tick_spec bR bM eR eM row now
    (fun _ => a2) (by omega) a6 a26.1 h.rtt_min_floor.2 a17 a18 a19 a20 hidle
  exact ⟨row1, htick⟩

/-- **A due tick that logs nothing.** `hack_pos` is the delayed-ACK fact A1 (see
`tick_row_calm_rel`), not yet a field of `TcpTopInv`. -/
theorem tick_row_out_calm {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : TickDue row now)
    (hcalm : TickCalm { row with now := if now > row.now then now else row.now } now)
    (hack_pos : HasFourTuple row.state → row.state ≠ .SynSent → row.timers.ack ≠ seq.FAR →
      0 < row.recv.unacknowledged.val)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key s l h at_ row now closed s' := by
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s.rows at_
  have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, ok_inj hr]
  obtain ⟨cs0, _, hRows0, hnb0, hdue0⟩ := hRel.witness
  have hsi := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows0 hnb0 hdue0 hslot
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
  obtain ⟨_, hst, hgen, hends, _⟩ :=
    slotInv_tick_calm _ _ _ _ (slotInv_now_bump hsi hle hclk) hft hnow.symm hcalm hack_pos hrun0
  have hst1 : row1.state = row.state := hst
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut' hrunT] at htick
  rw [hst1, backToListen_same] at htick
  simp only [Bool.false_eq_true, ↓reduceIte] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut'
  refine ⟨[], ?_, fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil,
    tickFrame_of_slotUpdate hup rfl rfl, fun hw _ => absurd hwake hw, row1,
    slotSome_of_slotUpdate hup hslot, ?_, Or.inl hst1⟩
  · rw [List.append_nil]
    exact tick_row_calm_rel hRel hnow hslot hmut' hft hcalm hack_pos hrun0
  · rw [stateClosed_iff, hst1]

end

end TcpLayerTopTimersTickRelCalm
