import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_egress_InterfaceOf_full
import Library
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.Lookups

/-! # `InterfaceOf::full`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The device took no frame. When TCP has a segment for this poll, the text it holds back waits from `now`,
its due timers run, and the table is marked touched so the end of the poll settles any closed row. -/
def heldTextWaits (tcp : sockets.TcpMemory TM TE B G C O) (now : U64)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    Result (sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) := do
  let due ← sockets.tcp.TcpSockets.egress_due tcp set.tcp now
  if due then do
    let held ← fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host now
    let host ← fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst held now
    ok { set with tcp := { set.tcp with host, touched := true } }
  else ok set

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- End the lookup turn and notify the layers if any lookup was put off, then run any due TCP work. -/
theorem full_eq (s : ifaceOn! lm im) (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (changed : Bool) :
    iface.egress.InterfaceOf.full lm.mem im.mem tcp udp s set changed = (do
      let stopped := { s.stack with lookups := .Last }
      let (stack, set) ← if s.stack.lookups = .PutOff then
        Stack.link_took lm.mem im.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) stopped set
        else ok (stopped, set)
      let set ← heldTextWaits tcp stack.last_now set
      ok ((changed, false), { s with stack }, set)) := by
  unfold iface.egress.InterfaceOf.full
  simp only [Tx.lookups_stop_eq, bind_ok, uncurry_apply_pair, decide_eq_true_eq]
  refine congrArg (Std.bind _) (funext fun ⟨stack, set⟩ => ?_)
  unfold heldTextWaits
  simp only [last_now_eq, bind_ok, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun due => ?_)
  cases due <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.bind_assoc]

/-- The sockets stay before TCP's deadline, or the deadline was over, TCP's two calls ran on its host,
and the table is marked touched. -/
theorem heldTextWaits_cases {now : U64} {set out : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : heldTextWaits tcp now set = ok out) :
    now < set.tcp.due_at ∧ set = out ∨ set.tcp.due_at ≤ now ∧ ∃ held host,
      fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host now = ok held ∧
      fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst held now = ok host ∧
      { set with tcp := { set.tcp with host, touched := true } } = out := by
  obtain ⟨due, asked, run⟩ := Library.bind_ok_inv run
  unfold sockets.tcp.TcpSockets.egress_due at asked
  obtain rfl := Library.ok_inj asked
  split at run
  · rename_i over
    obtain ⟨held, waits, run⟩ := Library.bind_ok_inv run
    obtain ⟨host, timers, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨of_decide_eq_true over, held, host, waits, timers, Library.ok_inj run⟩
  · rename_i early
    exact .inl ⟨by simpa using early, Library.ok_inj run⟩

end StackEffect
