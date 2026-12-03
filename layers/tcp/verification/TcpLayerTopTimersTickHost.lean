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

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

include laws in
/-- Writing `row1` back at `at_` and raising the flags from it is a slot update. -/
theorem slotUpdate_raise {s : Tcp M Bf Rn Rw Ow Ls} {at_ : Usize} {row row1 : conn.Conn Bf Rn}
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

theorem raiseFlags_ro {s2 : Tcp M Bf Rn Rw Ow Ls} {row1 : conn.Conn Bf Rn} :
    s2.reports_owed = true → (raiseFlags row1 s2).reports_owed = true := by
  intro h; unfold raiseFlags; simp [h]

theorem raiseFlags_ao {s2 : Tcp M Bf Rn Rw Ow Ls} {row1 : conn.Conn Bf Rn} :
    s2.advice_owed = true → (raiseFlags row1 s2).advice_owed = true := by
  intro h; unfold raiseFlags; simp [h]

include laws in
/-- The row read at `at_` is the one `row_mut` hands out. -/
theorem slot_of_mut {s : Tcp M Bf Rn Rw Ow Ls} {at_ : Usize} {row r : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hslot : SlotSome mem s at_ r) : r = row := by
  obtain ⟨o, back', hrd, hm⟩ := laws.rows.1 s.rows at_
  rw [hmut] at hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm)
  obtain ⟨_, _, _, hr⟩ := hslot
  rw [hrd] at hr
  exact (Option.some.inj (ok_inj hr)).symm

/-- **The quiet arrival tick**, at a named witness `cs`. No timer is due: only the row
clock moves to `now` (the host clock); nothing is logged, and `cs` still reads the log. -/
theorem tick_row_quiet_rel_with_records {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back)) :
    let row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    let after := raiseFlags row0 { s with rows := back (some row0) }
    TcpTopRel mem laws config key after l h ∧ RowsInv mem laws config key after cs l ∧
      NotBeforeInv mem laws after cs l ∧ DueInv mem laws after cs l := by
  intro row0 after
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
  exact rel_of_slot_update_with_records hRel reads rows notBefore due hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl rfl rfl rfl rfl
    (fun inc hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
    (fun hold => slotInv_host (slotInv_now_bump hold hle hclk) hup.clock raiseFlags_ro raiseFlags_ao)

/-- **The quiet arrival tick.** No timer is due: only the row clock moves to `now`
(the host clock); nothing is logged. -/
theorem tick_row_quiet_rel {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back)) :
    let row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    TcpTopRel mem laws config key (raiseFlags row0 { s with rows := back (some row0) }) l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hRel.witness
  exact (tick_row_quiet_rel_with_records hRel reads rows notBefore due hnow hslot hmut).1

/-- A missing or quiet row advances through the actual storage writer. -/
theorem tick_loop_skip_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s : Tcp M Bf Rn Rw Ow Ls)
    (now : U64) (count at_ next : Usize) (o : Option (conn.Conn Bf Rn))
    (back : Option (conn.Conn Bf Rn) → Rw)
    (inside : at_ < count)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (o, back))
    (advance : at_ + 1#usize = ok next)
    (quiet : ∀ row, o = some row → ¬ TcpLayerTopTimersTickEarly.TickDue row now) :
    Tcp.tick_loop mem s now count at_ =
      Tcp.tick_loop mem { s with rows := back o } now count next := by
  cases o with
  | none =>
    rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, advance]
  | some row =>
    have noDue := quiet row rfl
    have noWake : ¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) :=
      fun h => noDue (Or.inl h)
    obtain ⟨tw, timeWait, twIff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now
    have noTw : tw = false := Bool.eq_false_iff.mpr (fun h => noDue (Or.inr (twIff.mp h)))
    rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
    simp only [TcpLayerTopTimersTickRow.seq_reached_eq, noWake, decide_false,
      bind_ok, Bool.false_eq_true, ↓reduceIte, timeWait, noTw, uncurry_apply_pair, advance]

/-- One actual aggregate-loop iteration. An absent or quiet slot is skipped
without changing its clock. A due slot has exactly the state returned by
the existing arrival-tick entry, including LISTEN settlement and flags. -/
theorem tick_loop_step_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s : Tcp M Bf Rn Rw Ow Ls)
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
    exact tick_loop_skip_spec mem s now count at_ next none back inside read advance
      (by intro row impossible; cases impossible)
  · intro row present
    rw [present] at read
    constructor
    · intro quiet
      exact tick_loop_skip_spec mem s now count at_ next (some row) back inside read advance
        (by intro other eq; obtain rfl := Option.some.inj eq; exact quiet)
    · intro row1 closed after due run taken
      have trigger : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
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
      let base : Tcp M Bf Rn Rw Ow Ls := { s with rows := back (some row1) }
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
      have rowState : ∀ st, row.incarnation.state = st →
          ({ row with incarnation.state := st } : conn.Conn Bf Rn) = row := by
        intro st eq; rw [← eq]
      have resultState : ∀ st, row1.incarnation.state = st →
          ({ row1 with incarnation.state := st } : conn.Conn Bf Rn) = row1 := by
        intro st eq; rw [← eq]
      rw [Tcp.tick_loop, ite_eq_left inside, read, bind_ok]
      simp only [uncurry_apply_pair]
      rw [TcpLayerTopTimersTickRow.seq_reached_eq, bind_ok]
      by_cases wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val
      · simp only [wake, decide_true, ↓reduceIte]
        cases state : row.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, rowState _ state, run] <;>
          cases state' : row1.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, resultState _ state', backToListen, state, state', base,
            conn.Conn.state, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            and_true, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at tail ⊢ <;> exact tail
      · have isTw : tw = true := twIff.mpr (due.resolve_left wake)
        simp only [wake, decide_false, Bool.false_eq_true, ↓reduceIte, timeWait, bind_ok, isTw]
        cases state : row.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, rowState _ state, run] <;>
          cases state' : row1.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, resultState _ state', backToListen, state, state', base,
            conn.Conn.state, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            and_true, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at tail ⊢ <;> exact tail


/-- The existing slot invariant supplies the wake ordering used by the
aggregate/arrival bridge. No additional timer or scheduler law is needed. -/
theorem tick_loop_step_slot_spec {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (count at_ next : Usize)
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
theorem tick_loop_step_empty {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (count at_ next : Usize)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (inside : at_ < count)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (none, back))
    (advance : at_ + 1#usize = ok next) :
    Tcp.tick_loop mem s now count at_ = Tcp.tick_loop mem s now count next := by
  have same := laws.rows.2.2.2 s.rows at_ back read
  have step := (tick_loop_step_spec mem s now count at_ next none back inside read advance
    (by intro row impossible; cases impossible)).1 rfl
  simpa only [same] using step

/-- A quiet occupied slot advances the public tick loop while keeping the same
record histories, row invariants, and timer obligations. -/
theorem tick_loop_step_quiet {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ next count : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s at_ row)
    (inside : at_ < count) (advance : at_ + 1#usize = ok next)
    (quiet : ¬ TcpLayerTopTimersTickEarly.TickDue row s.clock)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back)) :
    let after := { s with rows := back (some row) }
    Tcp.tick_loop mem s s.clock count at_ = Tcp.tick_loop mem after s.clock count next ∧
      SlotUpdate mem s after at_ row ∧
      TcpTopRel mem laws config key after l h ∧ RowsInv mem laws config key after cs l ∧
        NotBeforeInv mem laws after cs l ∧ DueInv mem laws after cs l := by
  have update : SlotUpdate mem s { s with rows := back (some row) } at_ row := by
    obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back read row
    refine
      { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
        key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
        count := sameCount, other := ?_, at_row := ?_ }
    · intro j different
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
      rw [reads]; simp only [different, ↓reduceIte]
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) at_ = _
      rw [reads]; simp
  refine ⟨tick_loop_skip_spec mem s s.clock count at_ next (some row) back inside read advance
    (by intro other same; obtain rfl := Option.some.inj same; exact quiet), update, ?_⟩
  exact rel_of_slot_update_with_records relation reads rows notBefore due slot update
    (fun yes => yes) (fun yes => yes) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ matched => matched) (fun invariant => invariant)

#print axioms tick_loop_step_quiet

/-- The loop has no work once the captured row count is reached. -/
theorem tick_loop_done {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s : Tcp M Bf Rn Rw Ow Ls)
    (now : U64) (count at_ : Usize) (done_ : ¬ at_ < count) :
    Tcp.tick_loop mem s now count at_ = ok s := by
  rw [Tcp.tick_loop, ite_eq_right done_]

/-- An all-quiet suffix terminates without changing any row observation or
any host field other than the representation of row storage. -/
theorem tick_loop_quiet {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (count at_ : Usize)
    (quiet : ∀ i row, at_.val ≤ i.val → i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      ¬ TcpLayerTopTimersTickEarly.TickDue row now) :
    ∃ rows, Tcp.tick_loop mem s now count at_ = ok { s with rows := rows } ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
  generalize remaining : count.val - at_.val = n
  induction n using Nat.strong_induction_on generalizing s at_ with
  | h n ih =>
    by_cases inside : at_ < count
    · have room : at_.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advance, nextVal⟩ := TcpLayerScoreboard.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) room)
      have nextEq : next.val = at_.val + 1 := by simpa using nextVal
      obtain ⟨o, back, read, readMut⟩ := laws.rows.1 s.rows at_
      let middle : Tcp M Bf Rn Rw Ow Ls := { s with rows := back o }
      have step : Tcp.tick_loop mem s now count at_ = Tcp.tick_loop mem middle now count next := by
        exact tick_loop_skip_spec mem s now count at_ next o back inside readMut advance (by
          intro row eq
          exact quiet at_ row (le_refl _) inside (eq ▸ read))
      have frame :
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count middle.rows =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
          ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row middle.rows i =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i := by
        cases o with
        | none =>
          have same := laws.rows.2.2.2 s.rows at_ back readMut
          exact ⟨by simp only [middle, same], by intro i; simp only [middle, same]⟩
        | some row =>
          obtain ⟨cnt, reads⟩ := laws.rows.2.1 s.rows at_ row back readMut row
          refine ⟨cnt, ?_⟩
          intro i
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) i = _
          rw [reads]
          split
          · rename_i same; subst i; exact read.symm
          · rfl
      have less : count.val - next.val < n := by
        have : at_.val < count.val := inside
        omega
      have quietNext : ∀ i row, next.val ≤ i.val → i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row middle.rows i = ok (some row) →
          ¬ TcpLayerTopTimersTickEarly.TickDue row now := by
        intro i row lo hi observed
        exact quiet i row (by omega) hi ((frame.2 i).symm.trans observed)
      obtain ⟨rows, run, cnt, reads⟩ := ih _ less middle next quietNext rfl
      refine ⟨rows, ?_, cnt.trans frame.1, fun i => (reads i).trans (frame.2 i)⟩
      exact step.trans run
    · exact ⟨s.rows, tick_loop_done mem s now count at_ inside, rfl, fun _ => rfl⟩

/-- The actual public tick inherits the quiet-loop result at its effective
host clock, retaining the exact state returned by the clock step. -/
theorem tick_quiet {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (now effective : U64)
    (clocked : Tcp M Bf Rn Rw Ow Ls) (count : Usize)
    (clock : Tcp.step_clock mem s now = ok (effective, clocked))
    (counted : mem.fictionet_corelayerRowsSelf_RowsConnInst.count clocked.rows = ok count)
    (quiet : ∀ i row, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row clocked.rows i = ok (some row) →
      ¬ TcpLayerTopTimersTickEarly.TickDue row effective) :
    ∃ rows, Tcp.tick mem s now = ok { clocked with rows := rows } ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows = ok count ∧
      ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row clocked.rows i := by
  obtain ⟨rows, run, sameCount, sameRows⟩ := tick_loop_quiet laws clocked effective count 0#usize
    (by intro i row _ hi read; exact quiet i row hi read)
  refine ⟨rows, ?_, sameCount.trans counted, sameRows⟩
  rw [Tcp.tick, clock, bind_ok]
  simp only [uncurry_apply_pair, counted, bind_ok]
  exact run

#print axioms tick_quiet

#print axioms tick_loop_skip_spec
#print axioms tick_loop_done
#print axioms tick_loop_quiet

#print axioms tick_loop_step_spec
#print axioms tick_loop_step_slot_spec
#print axioms tick_loop_step_empty

end

end TcpLayerTopTimersTickHost
