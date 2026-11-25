import TcpLayerTopTimersTickTake
import TcpLayerTopTimersTickFrame
import TcpLayerTopTimersTickEarly

/-! # Phase 4 (`TcpLayerTopTimersTickHost`): the host around a row's tick

* `slotUpdate_raise`: writing a row back through `row_mut` and raising the report
  and advice flags is a `SlotUpdate`;
* `output_tick_bumped`: `Conn::tick` first moves the row clock, so ticking a row whose
  clock was already moved gives the same row;
* `tick_row_quiet_rel`: the arrival tick when no timer is due (only the row clock
  moves) keeps `TcpTopRel` with nothing logged.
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
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickHost

/-- `Conn::tick` moves the row clock first: a row whose clock already moved ticks the
same. -/
theorem output_tick_bumped {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    output.Conn.tick bR bM eR eM { row with now := if now > row.now then now else row.now } now =
      output.Conn.tick bR bM eR eM row now := by
  unfold output.Conn.tick
  by_cases h : now > row.now
  · have hn : ¬ (now > now) := by
      intro h0; have : now.val < now.val := h0; omega
    simp only [h, hn, ↓reduceIte, bind_ok]
  · simp only [h, ↓reduceIte, bind_ok]

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

include laws in
/-- Writing `row1` back at `at_` and raising the flags from it is a slot update. -/
theorem slotUpdate_raise {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row row1 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back)) :
    SlotUpdate mem s (raiseFlags row1 { s with rows := back (some row1) }) at_ row1 := by
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
  exact
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl
      count := hcnt
      other := fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j = _
        rw [hread j]; simp [hj]
      at_row := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ = _
        rw [hread at_]; simp }

theorem raiseFlags_ro {s2 : Tcp M Bf Rn Rw Ow} {row1 : conn.Conn Bf Rn} :
    s2.reports_owed = true → (raiseFlags row1 s2).reports_owed = true := by
  intro h; unfold raiseFlags; simp [h]

theorem raiseFlags_ao {s2 : Tcp M Bf Rn Rw Ow} {row1 : conn.Conn Bf Rn} :
    s2.advice_owed = true → (raiseFlags row1 s2).advice_owed = true := by
  intro h; unfold raiseFlags; simp [h]

include laws in
/-- The row read at `at_` is the one `row_mut` hands out. -/
theorem slot_of_mut {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row r : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hslot : SlotSome mem s at_ r) : r = row := by
  obtain ⟨o, back', hrd, hm⟩ := laws.rows.1 s.rows at_
  rw [hmut] at hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm)
  obtain ⟨_, _, _, hr⟩ := hslot
  rw [hrd] at hr
  exact (Option.some.inj (ok_inj hr)).symm

/-- **The quiet arrival tick.** No timer is due: only the row clock moves to `now`
(the host clock); nothing is logged. -/
theorem tick_row_quiet_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back)) :
    let row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    TcpTopRel mem laws config key (raiseFlags row0 { s with rows := back (some row0) }) l h := by
  intro row0
  have hup := slotUpdate_raise (laws := laws) (row1 := row0) hmut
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
  refine rel_of_slot_update hRel hslot hup raiseFlags_ro raiseFlags_ao rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle) ?_
  intro cs _ _ hold
  exact slotInv_host (slotInv_now_bump hold hle hclk) hup.clock raiseFlags_ro raiseFlags_ao

end

/-- One actual aggregate-loop iteration. An absent or quiet slot is skipped
without changing its clock. A due slot has exactly the state returned by
the existing arrival-tick entry, including LISTEN settlement and flags. -/
theorem tick_loop_step_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (count at_ next : Usize) (o : Option (conn.Conn Bf Rn))
    (back : Option (conn.Conn Bf Rn) → Rw)
    (inside : at_ < count)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (o, back))
    (advance : at_ + 1#usize = ok next)
    (wakeOrder : ∀ row, o = some row → row.timers.wake.val ≤ row.timers.time_wait.val) :
    (o = none → Tcp.tick_loop mem s now count at_ =
      Tcp.tick_loop mem { s with rows := back none } now count next) ∧
    ∀ row, o = some row →
      (¬ TcpLayerTopTimersTickEarly.TickDue row now →
        Tcp.tick_loop mem s now count at_ =
          Tcp.tick_loop mem { s with rows := back (some row) } now count next) ∧
      ∀ row1 closed after, TcpLayerTopTimersTickEarly.TickDue row now →
        output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1 →
        Tcp.tick_row_for_take mem s at_ now = ok (closed, after) →
        Tcp.tick_loop mem s now count at_ = Tcp.tick_loop mem after now count next := by
  constructor
  · intro empty
    rw [empty] at read
    rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, advance]
  · intro row present
    rw [present] at read
    constructor
    · intro quiet
      have noWake : ¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) :=
        fun h => quiet (Or.inl h)
      obtain ⟨tw, timeWait, twIff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now
      have noTw : tw = false := Bool.eq_false_iff.mpr (fun h => quiet (Or.inr (twIff.mp h)))
      rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
      simp only [TcpLayerTopTimersTickRow.seq_reached_eq, noWake, decide_false,
        bind_ok, Bool.false_eq_true, ↓reduceIte, timeWait, noTw, uncurry_apply_pair, advance]
    · intro row1 closed after due run taken
      have trigger : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now = seq.FAR ∧ row.reopen.tw_at_far = true) := by
        rcases due with wake | ⟨_, finite | far⟩
        · exact Or.inl wake
        · have order := wakeOrder row present
          exact Or.inl ⟨order.trans finite.1, lt_of_le_of_lt order finite.2⟩
        · exact Or.inr far
      have arrivalRun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
        simp only [TickRun, trigger, ↓reduceIte]
        exact (output_tick_bumped _ _ _ _ row now).trans run
      have selected := (tick_row_for_take_spec mem s at_ now row row1 back read arrivalRun).symm.trans taken
      let base : Tcp M Bf Rn Rw Ow := { s with rows := back (some row1) }
      have tail :
          (do
            let t ← if backToListen row.state row1.state then do
                let (_, nextState) ← Tcp.settle_listen mem base at_
                ok nextState
              else ok base
            let t' ← if row1.reports.pending then ok { t with reports_owed := true } else ok t
            let t'' ← if row1.retrans.negative_advice_owed then ok { t' with advice_owed := true } else ok t'
            let nextAt ← at_ + 1#usize
            Tcp.tick_loop mem t'' now count nextAt) = Tcp.tick_loop mem after now count next := by
        by_cases relisten : backToListen row.state row1.state = true
        · simp only [relisten, ↓reduceIte] at selected ⊢
          obtain ⟨pair, settled, result⟩ := TcpLayerScoreboard.bind_ok_inv selected
          rcases pair with ⟨isClosed, state⟩
          have finalState : after = raiseFlags row1 state := (congrArg Prod.snd (ok_inj result)).symm
          rw [settled]
          simp only [bind_ok, uncurry_apply_pair]
          rw [finalState]
          unfold raiseFlags
          cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;>
            simp [advance, bind_ok]
        · simp only [relisten, Bool.false_eq_true, ↓reduceIte] at selected ⊢
          have finalState : after = raiseFlags row1 base := (congrArg Prod.snd (ok_inj selected)).symm
          rw [finalState]
          simp only [bind_ok]
          unfold raiseFlags
          cases row1.reports.pending <;> cases row1.retrans.negative_advice_owed <;>
            simp [advance, bind_ok]
      obtain ⟨tw, timeWait, twIff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now
      have rowState : ∀ st, row.state = st → ({ row with state := st } : conn.Conn Bf Rn) = row := by
        intro st eq; rw [← eq]
      have resultState : ∀ st, row1.state = st → ({ row1 with state := st } : conn.Conn Bf Rn) = row1 := by
        intro st eq; rw [← eq]
      rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
      simp only [uncurry_apply_pair]
      rw [TcpLayerTopTimersTickRow.seq_reached_eq, bind_ok]
      by_cases wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
      · simp only [wake, decide_true, ↓reduceIte]
        cases state : row.state <;>
          simp only [bind_ok, uncurry_apply_pair, rowState _ state, run] <;>
          cases state' : row1.state <;>
          simp only [bind_ok, uncurry_apply_pair, resultState _ state', backToListen, state, state', base,
            Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            and_true, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at tail ⊢ <;> exact tail
      · have isTw : tw = true := twIff.mpr (due.resolve_left wake)
        simp only [wake, decide_false, Bool.false_eq_true, ↓reduceIte, timeWait, bind_ok, isTw]
        cases state : row.state <;>
          simp only [bind_ok, uncurry_apply_pair, rowState _ state, run] <;>
          cases state' : row1.state <;>
          simp only [bind_ok, uncurry_apply_pair, resultState _ state', backToListen, state, state', base,
            Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            and_true, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at tail ⊢ <;> exact tail


/-- The existing slot invariant supplies the wake ordering used by the
aggregate/arrival bridge. No additional timer or scheduler law is needed. -/
theorem tick_loop_step_slot_spec {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ next : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (inv : SlotInv laws config key cs l clk ro ao at_ row)
    (inside : at_ < count)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (advance : at_ + 1#usize = ok next) :
    (¬ TcpLayerTopTimersTickEarly.TickDue row now →
      Tcp.tick_loop mem s now count at_ =
        Tcp.tick_loop mem { s with rows := back (some row) } now count next) ∧
    ∀ row1 closed after, TcpLayerTopTimersTickEarly.TickDue row now →
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1 →
      Tcp.tick_row_for_take mem s at_ now = ok (closed, after) →
      Tcp.tick_loop mem s now count at_ = Tcp.tick_loop mem after now count next := by
  have order : row.timers.wake.val ≤ row.timers.time_wait.val := by
    rw [inv.timers_wake_eq]
    exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
  have supplied : ∀ r, (some row : Option (conn.Conn Bf Rn)) = some r →
      r.timers.wake.val ≤ r.timers.time_wait.val := by
    intro r eq
    obtain rfl := Option.some.inj eq
    exact order
  exact (tick_loop_step_spec mem s now count at_ next (some row) back
    inside read advance supplied).2 row rfl

/-- The existing row-storage law makes the absent-slot writer an exact
identity; this is independent of every timer condition. -/
theorem tick_loop_step_empty {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ next : Usize)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (inside : at_ < count)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (none, back))
    (advance : at_ + 1#usize = ok next) :
    Tcp.tick_loop mem s now count at_ = Tcp.tick_loop mem s now count next := by
  have same := laws.rows.2.2.2 s.rows at_ back read
  have step := (tick_loop_step_spec mem s now count at_ next none back inside read advance
    (by intro row impossible; cases impossible)).1 rfl
  simpa only [same] using step

#print axioms tick_loop_step_spec
#print axioms tick_loop_step_slot_spec
#print axioms tick_loop_step_empty

end TcpLayerTopTimersTickHost
