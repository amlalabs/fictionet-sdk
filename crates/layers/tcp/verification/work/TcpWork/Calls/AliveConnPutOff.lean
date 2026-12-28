import FictionetLayerTcpCounted.alive_Conn_put_off
import CoreProofs.Lemmas.CountedBound

/-! # Work of `alive.Conn.put_off`

At most 25 steps, which a listener's half-open connection takes: its idle timer
is armed again. No keep-alive runs in SYN-RECEIVED, so `arm_idle` takes 21
there (`arm_idle.cost`, 37, counts the keep-alive too). Any other row only has
its mark moved. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
  (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

private theorem arm_idle_syn_received {self : conn.Conn B E} (state : self.incarnation.state = .SynReceived) :
    Bounded (alive.Conn.arm_idle i1 i2 i3 i4 self) 21 := by
  have none_ : alive.Conn.keep_alive_eligible i1 i2 i3 i4 self =
      C.bind Counted.tick.{0} fun _ => C.pure false := by
    unfold alive.Conn.keep_alive_eligible
    simp only [state, c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold alive.Conn.arm_idle
  simp only [none_, c_bind_assoc, c_pure_bind_value, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true,
    ↓reduceIte]
  bound_done

theorem alive.Conn.put_off.work (self : conn.Conn B E) (waits : Bool) :
    Bounded (alive.Conn.put_off i1 i2 i3 i4 self waits) 25 := by
  by_cases state : self.incarnation.state = .SynReceived
  · have armed (m : U8) : Bounded (alive.Conn.arm_idle i1 i2 i3 i4
        { self with incarnation := { self.incarnation with cold_mask := m } }) 21 :=
      arm_idle_syn_received i1 i2 i3 i4 state
    unfold alive.Conn.put_off
    generalize alive.Conn.arm_idle i1 i2 i3 i4 = arm at armed ⊢
    bound_done
  · have closed (m : U8) : alive.Conn.half_open_passive i1 i2 i3 i4
        { self with incarnation := { self.incarnation with cold_mask := m } } =
        C.bind Counted.tick.{0} fun _ => C.bind (arrive.Conn.returns_to_listen i1 i2 i3 i4
          { self with incarnation := { self.incarnation with cold_mask := m } }) fun _ => C.pure false := by
      unfold alive.Conn.half_open_passive
      cases at_ : self.incarnation.state <;>
        first
          | exact absurd at_ state
          | simp only [at_, c_pure_bind_value, Bool.false_and]
    unfold alive.Conn.put_off
    simp only [closed, c_bind_assoc, c_pure_bind_value, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    bound_done

end fictionet_layer_tcp.Counted
