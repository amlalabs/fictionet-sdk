import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Top.Join.ResolutionHost.CallRows
import TcpLayer.Top.Join.ResolutionHost.Consumed
import TcpLayer.Top.Join.ResolutionHost.SettingWaiter
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Ring.FreeRunsMut
import TcpLayer.Effect.Stream.SendRoom

/-! # The host calls that name a connection keep who holds each row

SEND, RECEIVE, CLOSE, ABORT, SET and STATUS write back at most the named row,
through `row_mut` or `named_mut`, as the row calls leave it, and those keep the
row's generation, release and resolution marker (`ConnWaiter`, `SettingWaiter`).
The caller's write into the send room changes only the send buffer's octets.
RELEASE is in `HostRelease`.

Each call is walked once, for any relation `R` of the row it reads to the row it writes back
(`RowsRel.of_host_send` and the like): `R` holds of a row that stays, and `one` answers for the row call at the
later clock. The relation of a RECEIVE may also read the place, and `one` how much was taken. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rowsKept_step_clock {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s')) : RowsKept mem s s' := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_rows rfl)

section walks

variable {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
  {x : fictionet_interface_streams.tcp.TcpHostAnswer} {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

/-- The clock a call gives the row it was made on. -/
private theorem later_clock {old at_ : U64} (run : (if now > old then ok now else ok old : Result U64) = ok at_) :
    old.val ≤ at_.val := by
  split at run <;> (obtain rfl := Library.ok_inj run; scalar_tac)

/-- `row_mut`'s write-back of nothing where it read nothing. -/
private theorem RowsRel.of_vacant (laws : TcpStorageLaws mem) (all : ∀ row, R row row) {at_ : Usize}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back))
    (written : s'.rows = back none) : RowsRel mem (fun _ => R) s s' :=
  .of_rows (fun _ => all) (written.trans (laws.rows.2.2.2 _ _ _ select))

/-- `named_mut`'s write-back, of a row in relation to the row it handed out. -/
theorem RowsRel.of_named_mut (laws : TcpStorageLaws mem) (all : ∀ row, R row row) {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow} (run : stream.Tcp.named_mut mem s nm = ok (o, restore))
    (r : Option (conn.Conn Bf Rn)) (one : ∀ old row, o = some old → r = some row → R old row) :
    RowsRel mem (fun _ => R) s (restore r) := by
  cases (TcpEffect.named_mut_effect mem s nm o restore).mp run with
  | missing lookup => exact .of_vacant laws all lookup rfl
  | stale lookup _ => exact .of_write laws lookup rfl (fun _ => all) (all _)
  | live lookup _ =>
    cases r with
    | none => exact .of_write laws lookup rfl (fun _ => all) (all _)
    | some row => exact .of_write laws lookup rfl (fun _ => all) (one _ _ rfl rfl)

/-- The caller's write into the send room changes the octets of the send buffer and no more. -/
theorem RowsRel.of_send_room (laws : TcpStorageLaws mem) {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.send_room mem s nm = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    RowsRel mem (fun _ old row => ∃ held, held.len = old.send_buffer.len ∧ row = { old with send_buffer := held })
      s (back written) := by
  have all (row : conn.Conn Bf Rn) : ∃ held, held.len = row.send_buffer.len ∧ row = { row with send_buffer := held } :=
    ⟨_, rfl, rfl⟩
  cases (TcpEffect.send_room_effect mem s nm room back).mp run with
  | missing named =>
    exact .of_named_mut (R := fun old row => ∃ held, _ ∧ row = { old with send_buffer := held }) laws all named none
      fun _ _ _ hr => by cases hr
  | live named free =>
    have len := ((TcpEffect.free_runs_mut_effect _ _ _ _).mp free).len written
    exact .of_named_mut (R := fun old row => ∃ held, _ ∧ row = { old with send_buffer := held }) laws all named _
      fun _ _ hrow hr => by cases hrow; cases hr; exact ⟨_, len, rfl⟩

theorem RowsRel.of_host_send (laws : TcpStorageLaws mem) (all : ∀ row, R row row)
    {count : Usize} {urgent : Bool}
    (one : ∀ {old : conn.Conn Bf Rn} {at_ : U64} {answer}, old.now.val ≤ at_.val →
      user.Conn.send_written_urgent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { old with now := at_ } count urgent =
        ok answer → (answer.1 = .Ok () → TcpEffect.textUntimed answer.2 = true → s'.text_untimed = true) → R old answer.2)
    (run : Tcp.host_send mem s now nm count urgent = ok (x, s')) :
    RowsRel mem (fun _ => R) s s' := by
  rw [TcpEffect.Tcp.host_send_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws all slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, c⟩, sent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      split at run
      · rw [TcpEffect.text_untimed_eq, bind_ok] at run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) (one (later_clock clock) sent fun _ untimed => by simp [untimed])
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) (one (later_clock clock) sent nofun)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (fun _ => all) (all _)

theorem RowsRel.of_host_receive (laws : TcpStorageLaws mem) {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (all : ∀ i row, R i row row) {count : Usize}
    (one : ∀ {old row : conn.Conn Bf Rn} {at_ : U64} {taken : Usize}, x = .Received taken → old.now.val ≤ at_.val →
      user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { old with now := at_ } taken = ok row →
        R nm.row old row)
    (clocked : ∀ {old : conn.Conn Bf Rn} {at_ : U64}, old.now.val ≤ at_.val →
      R nm.row old { old with now := at_ })
    (run : Tcp.host_receive mem s now nm count = ok (x, s')) :
    RowsRel mem R s s' := by
  rw [TcpEffect.Tcp.host_receive_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_rows all (laws.rows.2.2.2 _ _ _ slot)
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, consumed, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl all (one rfl (later_clock clock) consumed)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl all (clocked (later_clock clock))
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl all (all _ _)

theorem RowsRel.of_host_close (laws : TcpStorageLaws mem) (all : ∀ row, R row row)
    (one : ∀ {old : conn.Conn Bf Rn} {at_ : U64} {answer}, old.now.val ≤ at_.val →
      user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { old with now := at_ } = ok answer → R old answer.2)
    (run : Tcp.host_close mem s now nm = ok (x, s')) :
    RowsRel mem (fun _ => R) s s' := by
  rw [TcpEffect.Tcp.host_close_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws all slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, c⟩, closed, run⟩ := Library.bind_ok_inv run
      have kept := one (later_clock clock) closed
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) kept
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) kept
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (fun _ => all) (all _)

/-- An ABORT first moves the row to the clock, and one at the end of its TIME-WAIT past it. One that is taken had its name. -/
theorem RowsRel.of_host_abort (laws : TcpStorageLaws mem) (all : ∀ row, R row row)
    (one : ∀ {old row : conn.Conn Bf Rn} {answer}, TcpEffect.Keeps row old →
      (row.incarnation.state ≠ .Closed → row.incarnation.wait_v6 = old.incarnation.wait_v6) →
      user.Conn.abort mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok answer → R old answer.2)
    (run : Tcp.host_abort mem s now nm = ok (x, s')) : RowsRel mem (fun _ => R) s s' ∧
      (x = .Taken → (∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some old) ∧
        old.generation = nm.generation) ∧ ∀ row, SlotSome mem s' nm.row row →
        row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) := by
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.of_vacant laws all slot rfl, fun taken => by cases taken⟩
  | some row =>
    obtain ⟨_, named, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨due, readDue, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, ticked, run⟩ := Library.bind_ok_inv run
      have first : TcpEffect.Keeps row1 row ∧
          (row1.incarnation.state ≠ .Closed → row1.incarnation.wait_v6 = row.incarnation.wait_v6) := by
        cases due with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ticked
          obtain rfl := Library.ok_inj ticked
          exact ⟨by keeps_row, fun _ => rfl⟩
        | true =>
          simp only [↓reduceIte] at ticked
          exact ⟨(TcpEffect.tick_waiter ticked).trans (.refl _),
            fun live => (live (TcpEffect.due_time_wait_tick_closed readDue ticked)).elim⟩
      obtain ⟨⟨res, c⟩, aborted, run⟩ := Library.bind_ok_inv run
      have kept := one first.1 first.2 aborted
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases res with
      | Ok u =>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        refine ⟨.of_write laws slot rfl (fun _ => all) kept, fun _ => ⟨?_, fun found there => ?_⟩⟩
        · obtain ⟨_, _, read, edit⟩ := laws.rows.1 s.rows nm.row
          obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans slot))
          exact ⟨row, read, by simp_all [conn.Conn.matches_name_eq]⟩
        · obtain ⟨rfl, -⟩ := (slot_write laws slot rfl).2.1 found there
          exact TcpEffect.abort_closed aborted
      | Err e =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨.of_write laws slot rfl (fun _ => all) kept, fun taken => by cases taken⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.of_write laws slot rfl (fun _ => all) (all _), fun taken => by cases taken⟩

theorem RowsRel.of_host_set (laws : TcpStorageLaws mem) (all : ∀ row, R row row)
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (one : ∀ {old row : conn.Conn Bf Rn} {at_ : U64} (ts_offset), old.now.val ≤ at_.val →
      conn.Conn.apply_setting mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { old with now := at_ } setting = ok row →
        R old row ∧ R old { row with incarnation.send_cold.ts_offset := ts_offset })
    (run : Tcp.host_set mem s now nm setting = ok (x, s')) :
    RowsRel mem (fun _ => R) s s' := by
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws all slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (fun _ => all) (all _)
    · obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, applied, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) (one _ (later_clock clock) applied).2
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (fun _ => all) (one 0#u32 (later_clock clock) applied).1

theorem rowsKept_send_room (laws : TcpStorageLaws mem) {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.send_room mem s nm = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    RowsKept mem s (back written) :=
  (RowsRel.of_send_room laws run written).mono fun _ _ _ ⟨_, len, same⟩ => by
    subst same; exact .of_waiter (.of_same rfl rfl rfl id (fun _ => len.trans) (le_refl _))

theorem rowsKept_host_send (laws : TcpStorageLaws mem) {count : Usize} {urgent : Bool}
    (run : Tcp.host_send mem s now nm count urgent = ok (x, s')) : RowsKept mem s s' :=
  .of_host_send laws .refl (fun _ sent _ =>
    have kept := TcpEffect.send_written_urgent_keeps_waiter sent
    .of_waiter kept) run

/-- A RECEIVE keeps the rows, and moves the start of the receive ring of its place up by no more than it took. -/
theorem rowsTaken_host_receive (laws : TcpStorageLaws mem) {count : Usize}
    (run : Tcp.host_receive mem s now nm count = ok (x, s')) :
    RowsTaken mem (takenAt (.ReceiveRead nm count) x) s s' :=
  .of_host_receive laws (fun _ row => ⟨.refl row, Nat.le_add_right _ _⟩)
    (fun given _ consumed => by
      obtain ⟨same, moved⟩ := HeldStill.of_consume consumed
      subst given
      exact ⟨{ same with }, by simpa [takenAt] using moved⟩)
    (fun _ => ⟨{ HeldStill.refl _ with }, Nat.le_add_right _ _⟩) run

theorem rowsKept_host_close (laws : TcpStorageLaws mem) (run : Tcp.host_close mem s now nm = ok (x, s')) :
    RowsKept mem s s' :=
  .of_host_close laws .refl (fun _ closed =>
    have kept := TcpEffect.close_keeps_waiter closed
    .of_waiter kept) run

theorem rowsKept_host_abort (laws : TcpStorageLaws mem) (run : Tcp.host_abort mem s now nm = ok (x, s')) :
    RowsKept mem s s' ∧ (x = .Taken → (∃ old,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some old) ∧
        old.generation = nm.generation) ∧ ∀ row, SlotSome mem s' nm.row row →
      row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) :=
  RowsRel.of_host_abort laws .refl
    (fun first _ aborted => .of_waiter ((TcpEffect.abort_keeps_waiter aborted).trans first)) run

theorem rowsKept_host_set (laws : TcpStorageLaws mem) {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : Tcp.host_set mem s now nm setting = ok (x, s')) : RowsKept mem s s' :=
  .of_host_set laws .refl (fun _ _ applied =>
    have kept := TcpEffect.apply_setting_keeps_waiter applied
    ⟨.of_waiter kept, .of_waiter kept⟩) run

theorem send_room_markers (laws : TcpStorageLaws mem) {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.send_room mem s nm = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    StableWaiters mem s (back written) :=
  (RowsRel.of_send_room laws run written).mono fun _ _ _ ⟨_, _, same⟩ => by
    subst same
    rfl

theorem host_send_markers (laws : TcpStorageLaws mem) {count : Usize} {urgent : Bool}
    (run : Tcp.host_send mem s now nm count urgent = ok (x, s')) : StableWaiters mem s s' := by
  refine RowsRel.of_host_send (now := now) (nm := nm) (x := x) (count := count) (urgent := urgent)
    (R := fun old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
    laws (fun _ => rfl) ?_ run
  intro old at_ answer _ sent _
  exact TcpEffect.send_written_urgent_marker (row := { old with now := at_ }) (answer := answer) sent

theorem host_receive_markers (laws : TcpStorageLaws mem) {count : Usize}
    (run : Tcp.host_receive mem s now nm count = ok (x, s')) : CallWaitersKept mem s s' := by
  apply StableWaiters.call
  refine RowsRel.of_host_receive (now := now) (nm := nm) (x := x) (count := count)
    (R := fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
    laws (fun _ _ => rfl) ?_ (fun _ => rfl) run
  intro old row at_ taken _ _ consumed
  exact TcpEffect.consume_marker (row := { old with now := at_ }) (out := row) (count := taken) consumed

theorem host_close_markers (laws : TcpStorageLaws mem)
    (run : Tcp.host_close mem s now nm = ok (x, s')) : CallWaitersKept mem s s' :=
  .of_live_rows (.of_host_close laws (fun _ _ => rfl) (fun _ closed => (TcpEffect.close_waiter_frame closed).2) run)

theorem host_abort_markers (laws : TcpStorageLaws mem)
    (run : Tcp.host_abort mem s now nm = ok (x, s')) : CallWaitersKept mem s s' :=
  .of_live_rows ((RowsRel.of_host_abort laws (R := fun old row =>
    row.incarnation.state ≠ .Closed → row.incarnation.wait_v6 = old.incarnation.wait_v6)
    (fun _ _ => rfl) (fun _ first aborted live =>
      (TcpEffect.abort_marker aborted live).trans
        (first (fun closed => live ((TcpEffect.abort_keeps_waiter aborted).closed closed)))) run).1)

theorem host_set_markers (laws : TcpStorageLaws mem) {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : Tcp.host_set mem s now nm setting = ok (x, s')) : CallWaitersKept mem s s' :=
  (show StableWaiters mem s s' from .of_host_set laws (fun _ => rfl)
    (fun _ _ applied =>
      have marker := TcpEffect.apply_setting_marker applied
      ⟨marker, marker⟩) run).call

end walks

end TcpLayerTopJoin
