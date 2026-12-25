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
RELEASE is in `HostRelease`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rowsKept_step_clock {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s')) : RowsKept mem s s' := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_rows rfl)

/-- `named_mut`'s write-back keeps the rows when the row it writes is
held as the row it handed out. -/
theorem rowsKept_named_mut (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.named_mut mem s slot = ok (o, restore)) (r : Option (conn.Conn Bf Rn))
    (same : ∀ row r', o = some row → r = some r' → TcpEffect.Keeps r' row) :
    RowsKept mem s (restore r) := by
  cases (TcpEffect.named_mut_effect mem s slot o restore).mp run with
  | missing lookup => exact .of_vacant laws lookup rfl
  | stale lookup _ => exact .of_write laws lookup rfl (.of_waiter (by keeps_row))
  | live lookup _ =>
    cases r with
    | none => exact .of_write laws lookup rfl (.of_waiter (by keeps_row))
    | some r' => exact .of_write laws lookup rfl (.of_waiter (same _ _ rfl rfl))

/-- The caller's write into the send room keeps the rows. -/
theorem rowsKept_send_room (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.send_room mem s slot = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    RowsKept mem s (back written) := by
  cases (TcpEffect.send_room_effect mem s slot room back).mp run with
  | missing named => exact rowsKept_named_mut laws named none (fun _ _ _ h => by cases h)
  | live named free =>
    have len := ((TcpEffect.free_runs_mut_effect _ _ _ _).mp free).len written
    exact rowsKept_named_mut laws named _ fun _ _ hrow hr => by
      cases hrow
      cases hr
      exact TcpEffect.Keeps.of_same rfl rfl rfl id (fun _ => len.trans) (le_refl _)

theorem rowsKept_host_send (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_send mem s now nm count urgent = ok (x, s')) : RowsKept mem s s' := by
  rw [TcpEffect.Tcp.host_send_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, c⟩, sent, run⟩ := Library.bind_ok_inv run
      have kept := TcpEffect.send_written_urgent_keeps_waiter sent
      simp only [uncurry_apply_pair] at run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (.of_waiter (by keeps_row))

/-- A RECEIVE keeps the rows, and moves the start of the receive ring of its place up by no more than it took. -/
theorem rowsTaken_host_receive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_receive mem s now nm count = ok (x, s')) :
    RowsTaken mem (takenAt (.ReceiveRead nm count) x) s s' := by
  rw [TcpEffect.Tcp.host_receive_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RowsKept.of_vacant laws slot rfl).taken
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, consumed, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨same, moved⟩ := HeldStill.of_consume consumed
        exact .of_write laws slot rfl ⟨{ same with }, moved⟩
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact (RowsKept.of_write laws slot rfl (.of_waiter (by keeps_row))).taken
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_write laws slot rfl (.of_waiter (by keeps_row))).taken

theorem rowsKept_host_close (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_close mem s now nm = ok (x, s')) : RowsKept mem s s' := by
  rw [TcpEffect.Tcp.host_close_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, c⟩, closed, run⟩ := Library.bind_ok_inv run
      have kept := TcpEffect.close_keeps_waiter closed
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (.of_waiter (by keeps_row))

theorem rowsKept_host_abort (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_abort mem s now nm = ok (x, s')) : RowsKept mem s s' ∧
      (x = .Taken → (∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some old) ∧
        old.generation = nm.generation) ∧ ∀ row, SlotSome mem s' nm.row row →
        row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize) := by
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨.of_vacant laws slot rfl, fun taken => by cases taken⟩
  | some row =>
    obtain ⟨_, named, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, ticked, run⟩ := Library.bind_ok_inv run
      have first : TcpEffect.Keeps row1 row := by
        split at ticked
        · exact (TcpEffect.tick_waiter ticked).trans (.refl _)
        · obtain rfl := Library.ok_inj ticked
          keeps_row
      obtain ⟨⟨res, c⟩, aborted, run⟩ := Library.bind_ok_inv run
      have kept := (TcpEffect.abort_keeps_waiter aborted).trans first
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases res with
      | Ok u =>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        refine ⟨.of_write laws slot rfl (.of_waiter kept), fun _ => ⟨?_, fun found there => ?_⟩⟩
        · obtain ⟨_, _, read, edit⟩ := laws.rows.1 s.rows nm.row
          obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans slot))
          exact ⟨row, read, by simp_all [conn.Conn.matches_name_eq]⟩
        · obtain ⟨rfl, -⟩ := (slot_write laws slot rfl).2.1 found there
          exact TcpEffect.abort_closed aborted
      | Err e =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨.of_write laws slot rfl (.of_waiter kept), fun taken => by cases taken⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨.of_write laws slot rfl (.of_waiter (by keeps_row)), fun taken => by cases taken⟩

theorem rowsKept_host_set (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_set mem s now nm setting = ok (x, s')) : RowsKept mem s s' := by
  rw [TcpEffect.Tcp.host_set_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (.of_waiter (by keeps_row))
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, applied, run⟩ := Library.bind_ok_inv run
      have kept := TcpEffect.apply_setting_keeps_waiter applied
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (.of_waiter kept)

end TcpLayerTopJoin
