import StorageLaws
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.Consume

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

end TcpEffect
