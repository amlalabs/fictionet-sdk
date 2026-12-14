import TcpLayer.Top.Join.ResolutionHost.Frame
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter
import TcpLayer.Top.Join.ResolutionHost.SettingWaiter
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom

/-! # The host calls that name a connection keep the waiters

SEND, RECEIVE, CLOSE, release, ABORT, SET and STATUS write back at most the
named row, through `row_mut` or `named_mut`, as the row calls leave it, and
those keep the row's generation and resolution marker (`ConnWaiter`,
`SettingWaiter`). The caller's write into the send room changes only the
send buffer's octets. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem waiterKept_step_clock {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s')) : WaiterKept mem s s' := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_rows rfl)

/-- `named_mut`'s write-back keeps the waiters when the row it writes keeps
the waiter of the row it handed out. -/
theorem waiterKept_named_mut (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.named_mut mem s slot = ok (o, restore)) (r : Option (conn.Conn Bf Rn))
    (same : ∀ row r', o = some row → r = some r' → TcpEffect.waiter r' = TcpEffect.waiter row) :
    WaiterKept mem s (restore r) := by
  cases (TcpEffect.named_mut_effect mem s slot o restore).mp run with
  | missing lookup => exact .of_vacant laws lookup rfl
  | stale lookup _ => exact .of_write laws lookup rfl (Or.inl rfl)
  | live lookup _ =>
    cases r with
    | none => exact .of_write laws lookup rfl (Or.inl rfl)
    | some r' => exact .of_write laws lookup rfl (Or.inl (same _ _ rfl rfl))

/-- The caller's write into the send room keeps the waiters. -/
theorem waiterKept_send_room (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.send_room mem s slot = ok (room, back)) (written : Option (Slice U8 × Slice U8)) :
    WaiterKept mem s (back written) := by
  cases (TcpEffect.send_room_effect mem s slot room back).mp run with
  | missing named => exact waiterKept_named_mut laws named none (fun _ _ _ h => by cases h)
  | live named _ =>
    exact waiterKept_named_mut laws named _ (fun _ _ hrow hr => by cases hrow; cases hr; rfl)

theorem waiterKept_host_send (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_send mem s now nm count urgent = ok (x, s')) : WaiterKept mem s s' := by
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
        exact .of_write laws slot rfl (Or.inl kept)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (Or.inl rfl)

theorem waiterKept_host_receive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_receive mem s now nm count = ok (x, s')) : WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_receive_eq] at run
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
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, consumed, run⟩ := Library.bind_ok_inv run
        have kept := TcpEffect.consume_keeps_waiter consumed
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl rfl)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl rfl)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (Or.inl rfl)

theorem waiterKept_host_close (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_close mem s now nm = ok (x, s')) : WaiterKept mem s s' := by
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
        exact .of_write laws slot rfl (Or.inl kept)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (Or.inl rfl)

theorem waiterKept_host_abort (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_abort mem s now nm = ok (x, s')) : WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_abort_eq] at run
  obtain ⟨⟨o, back⟩, slot, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws slot rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, ticked, run⟩ := Library.bind_ok_inv run
      have first : TcpEffect.waiter row1 = TcpEffect.waiter row := by
        split at ticked
        · exact (TcpEffect.tick_waiter ticked).trans rfl
        · obtain rfl := Library.ok_inj ticked
          rfl
      obtain ⟨⟨_, c⟩, aborted, run⟩ := Library.bind_ok_inv run
      have kept := (TcpEffect.abort_keeps_waiter aborted).trans first
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws slot rfl (Or.inl rfl)

theorem waiterKept_host_set (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_set mem s now nm setting = ok (x, s')) : WaiterKept mem s s' := by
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
      exact .of_write laws slot rfl (Or.inl rfl)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨row1, applied, run⟩ := Library.bind_ok_inv run
      have kept := TcpEffect.apply_setting_keeps_waiter applied
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws slot rfl (Or.inl kept)

theorem waiterKept_host_release (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_release mem s now nm = ok (x, s')) : WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact waiterKept_named_mut laws named none (fun _ _ h => by cases h)
  | some row =>
    obtain ⟨closed, released, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    have kept := waiterKept_named_mut laws named (some closed)
      (fun _ _ hrow hr => by
        cases hrow; cases hr
        exact TcpEffect.release_application_keeps_waiter released)
    exact WaiterKept.trans kept (.of_rows rfl)

end TcpLayerTopJoin
