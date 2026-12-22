import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.flight_PacketRun_unpack
import FictionetLayerTcpCounted.flight_Flight_discard_acked_groups_loop

/-! # `flight.Flight.discard_acked_groups_loop` keeps at most the groups it had

Each round drops one acknowledged group; the count it answers is at most
the count it started from. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.discard_acked_groups_loop.keeps (i i1 i2 : Std.Usize) (una : Std.U64)
    (groups : Slice assemble.Run) (out : Std.Usize × Std.Usize) (c : Nat)
    (h : (flight.Flight.discard_acked_groups_loop i i1 i2 una groups).run = ok (out, c)) :
    out.2.val ≤ i2.val := by
  suffices H : ∀ (k : Nat) (i1 i2 : Std.Usize) (out : Std.Usize × Std.Usize) (c : Nat),
      i2.val = k → (flight.Flight.discard_acked_groups_loop i i1 i2 una groups).run = ok (out, c) →
      out.2.val ≤ i2.val from H _ i1 i2 out c rfl h
  intro k
  induction k with
  | zero =>
    intro i1 i2 out c hk h
    rw [flight.Flight.discard_acked_groups_loop] at h
    explore_keep h
  | succ k ih =>
    intro i1 i2 out c hk h
    rw [flight.Flight.discard_acked_groups_loop] at h
    explore_keep h

end fictionet_layer_tcp.Counted
