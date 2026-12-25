import FictionetStack.Groups.iface_egress_InterfaceOf_full
import Library
import StackProofs.Effect.Stack.LastNow

/-! # `InterfaceOf::full`, the one place proofs read it -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The device took no frame. The text TCP holds back waits from `now`, when TCP has a segment for this poll. -/
def heldTextWaits (tcp : sockets.TcpMemory TM TE B G C O) (now : U64)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) :
    Result (sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) := do
  let due ← sockets.tcp.TcpSockets.egress_due tcp set.tcp now
  if due then do
    let host ← fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host now
    ok { set with tcp := { set.tcp with host } }
  else ok set

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem full_eq (s : iface.InterfaceOf R MB) (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (changed : Bool) :
    iface.egress.InterfaceOf.full tcp udp s set changed = (do
      let set ← heldTextWaits tcp s.stack.last_now set
      ok ((changed, false), set)) := by
  unfold iface.egress.InterfaceOf.full heldTextWaits
  rw [last_now_eq, bind_ok]
  simp only [bind_assoc]
  congr 1
  funext due
  cases due <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, bind_assoc]

/-- The sockets stay, or TCP's call ran on its host. -/
theorem heldTextWaits_cases {now : U64} {set out : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : heldTextWaits tcp now set = ok out) :
    set = out ∨ ∃ host,
      fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host now = ok host ∧
      { set with tcp := { set.tcp with host } } = out := by
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨host, waits, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨host, waits, Library.ok_inj run⟩
  · exact .inl (Library.ok_inj run)

end StackEffect
