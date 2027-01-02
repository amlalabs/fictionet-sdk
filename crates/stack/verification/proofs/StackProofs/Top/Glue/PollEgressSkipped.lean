import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Stack.LastNow

/-! Native scheduler framing for a transport excluded by the queue choice. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- With TCP ineligible, both turn orders call only UDP, with no TCP
fallback and no forced UDP yield. -/
theorem turn_tcp_skipped_eq (state : State) (waits changed : Bool) :
    iface.egress.InterfaceOf.turn isIp false lm.mem im.mem driver tcp udp state.ifaceState now state.dev
      state.sockets (false, waits) changed =
      if waits then iface.egress.InterfaceOf.udp_turn isIp lm.mem im.mem driver tcp udp state.ifaceState
        now state.dev state.sockets false changed
      else ok (.Nothing, state.ifaceState, state.dev, state.sockets, changed) := by
  cases first : state.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | Second =>
    rw [turn_udp_first_eq isIp driver tcp udp _ _ _ _ _ _ _ first]
    cases waits with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true]
      refine Eq.trans ?_ (Std.bind_pure _)
      congr 1
      funext value
      rcases value with ⟨went, _, _, _, _⟩
      cases went <;> rfl

/-- With UDP ineligible, both turn orders call only TCP, with no UDP
fallback. TCP yields only where the turn is for one frame. -/
theorem turn_udp_skipped_eq (one : Bool) (state : State) (due changed : Bool) :
    iface.egress.InterfaceOf.turn isIp one lm.mem im.mem driver tcp udp state.ifaceState now state.dev
      state.sockets (due, false) changed =
      if due then iface.egress.InterfaceOf.tcp_turn isIp lm.mem im.mem driver tcp udp state.ifaceState
        now state.dev state.sockets one changed
      else ok (.Nothing, state.ifaceState, state.dev, state.sockets, changed) := by
  cases first : state.ifaceState.stack.turn with
  | Second =>
    rw [turn_udp_first _ _ _ _ _ _ _ _ _ _ _ _ first]
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
  | First =>
    rw [turn_tcp_first _ _ _ _ _ _ _ _ _ _ _ _ first]
    cases due with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, Bool.and_false]
    | true =>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.or_false, Bool.and_false]
      refine Eq.trans ?_ (Std.bind_pure _)
      congr 1
      funext value
      rcases value with ⟨went, _, _, _, _⟩
      cases went <;> rfl

#print axioms turn_tcp_skipped_eq
#print axioms turn_udp_skipped_eq
end StackGlue.Poll
