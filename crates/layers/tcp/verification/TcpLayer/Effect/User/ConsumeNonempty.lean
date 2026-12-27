import StorageLaws
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold

/-! # `Conn::consume_nonempty`, the one place proofs read it

`read_recv_at` takes octets with `consume_nonempty`, which is `consume` without the checks that an
octet was taken and that no more were taken than were unread. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {rR : core.convert.AsRef E (Slice assemble.Run)} {rM : core.convert.AsMut E (Slice assemble.Run)}

/-- Taking some of the unread octets, `consume_nonempty` and `consume` are one. -/
theorem consume_nonempty_eq (law : PoolProofs.Lawful bR bM) {row : conn.Conn B E} {count : Usize}
    (some_ : 0 < count.val) (held : count.val ≤ row.recv_buffer.len.val) :
    user.Conn.consume_nonempty bR bM rR rM row count = user.Conn.consume bR bM rR rM row count := by
  have freed : (if count < row.recv_buffer.len then ok count else ok row.recv_buffer.len) = ok count := by
    by_cases less : count < row.recv_buffer.len
    · rw [ite_eq_left less]
    · rw [ite_eq_right less]
      have : row.recv_buffer.len = count := UScalar.eq_of_val_eq (by
        have : ¬ count.val < row.recv_buffer.len.val := less; omega)
      rw [this]
  rw [consume_eq, freed, Std.bind_ok]
  unfold user.Conn.consume_nonempty consumeTrim consumeRemember consumeWindowUpdate
  refine congrArg (Std.bind _) (funext fun trimmed => ?_)
  rw [Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun mask => congrArg (Std.bind _) (funext fun next => ?_))
  have asRead : ∀ state, next.incarnation.state = state →
      ({ next with incarnation := { next.incarnation with state := state } } : conn.Conn B E) = next := by
    intro state is; rw [← is]
  have asReadAck : ∀ state, next.incarnation.state = state →
      ({ next with incarnation := { next.incarnation with state := state, ack_owed := true }, owes := true } :
        conn.Conn B E) =
      { next with incarnation := { next.incarnation with ack_owed := true }, owes := true } := by
    intro state is; rw [← is]
  obtain ⟨window, windowRun⟩ : ∃ w, conn.Conn.receive_window bR bM rR rM next = ok w :=
    ⟨_, (conn.Conn.receive_window_eq ..).trans (sub0_eq ..)⟩
  obtain ⟨capacity, capacityRun⟩ : ∃ c, ring.Ring.capacity bR bM next.recv_buffer = ok c :=
    ⟨_, capacity_lawful law next.recv_buffer⟩
  rw [windowRun, Std.bind_ok, capacityRun, Std.bind_ok]
  have more : count > 0#usize := some_
  cases state : next.incarnation.state <;>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, more, asRead _ state,
      asReadAck _ state, windowRun, user.Conn.consume_window_update]

/-- Reading octets writes no reset and sets no timer. -/
theorem consume_nonempty_keeps {row next : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume_nonempty bR bM rR rM row count = ok next) :
    next.reset = row.reset ∧ next.incarnation.timers = row.incarnation.timers := by
  unfold user.Conn.consume_nonempty user.Conn.consume_window_update at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨cold, cooled, run⟩ := Library.bind_ok_inv run
  have kept : cold.reset = row.reset ∧ cold.incarnation.timers = row.incarnation.timers := by
    split at cooled
    · cases consume_cold_to_run _ _ _ _ cooled with
      | past _ _ _ refresh =>
        obtain ⟨_, same⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM rR rM _
        obtain rfl := Library.ok_inj (same.symm.trans refresh)
        exact ⟨rfl, rfl⟩
      | before => exact ⟨rfl, rfl⟩
    · obtain rfl := Library.ok_inj cooled
      exact ⟨rfl, rfl⟩
  obtain ⟨⟨_, synchronized⟩, -, run⟩ := Library.bind_ok_inv run
  repeat' first
    | (obtain rfl := Library.ok_inj run; exact kept)
    | (have step := Library.bind_ok_inv run; obtain ⟨_, -, run⟩ := step)
    | (simp only [Std.uncurry_apply_pair] at run)
    | (split at run)

end TcpEffect
