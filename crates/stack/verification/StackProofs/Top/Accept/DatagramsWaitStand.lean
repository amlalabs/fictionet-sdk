import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Accept.WaitsCalls
import StackProofs.Top.Glue.DatagramsCalls
import StackProofs.Top.Glue.DatagramsWaitKept
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollStackConfigGen

/-! # The paths of the datagrams UDP put off wait, between any two calls

UDP put them off at the clock of the stack, and they wait for their next hop then (`DatagramsWait`). It holds of a new
net, and after every public call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll UdpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

/-- A new net: the sockets have taken no configuration. -/
theorem _root_.StackGlue.Poll.WaitsStand.start {Waits : Stack p.R p.MB → p.Sockets → Prop} (start : PublicNetStart p before)
    (waits : Waits before.ifaceState.stack before.sockets) : WaitsStand Waits before.ifaceState.stack before.sockets where
  marked := by
    rw [← Library.ok_inj ((StackEffect.set_receive_limit_eq _ _).symm.trans start.limited)]
    exact iface_new_config_gen_marked start.ifaceNew
  waits := waits
  inStep := .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

/-- A new net: UDP put nothing off. -/
theorem DatagramsWait.start (start : PublicNetStart p before) :
    WaitsStand (DatagramsWait p) before.ifaceState.stack before.sockets := by
  refine .start start fun t => ?_
  unfold DatagramsPutOff
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq]
  obtain ⟨-, -, -, -, _, count, rows⟩ := udp_new_initial_rows p.storage.udpLayer.rows start.udpNew
  refine .none_ fun read => ?_
  obtain ⟨_, -, rfl⟩ := rows _ _ (udp_row_inside p.storage.udpLayer.rows count read) read
  rfl

/-- At a later clock nothing was put off yet. -/
theorem DatagramsWait.later (stands : WaitsStand (DatagramsWait p) before.ifaceState.stack before.sockets) (t : U64)
    (new : before.ifaceState.stack.last_now.val < t.val) :
    DatagramsMayWait p { before.ifaceState.stack with last_now := t } before.sockets :=
  stands.waits.weaker fun ⟨was, _⟩ => ⟨was ▸ new.le, fun now_ => absurd (was.symm.trans now_ ▸ new) (lt_irrefl _)⟩

/-- **Every public call.** -/
theorem DatagramsWait.step (call : PublicCall p before after) (reached : PublicReached p before m)
    (there : PublicReached p after next) (stands : WaitsStand (DatagramsWait p) before.ifaceState.stack before.sockets) :
    WaitsStand (DatagramsWait p) after.ifaceState.stack after.sockets :=
  (DatagramsWait.kept p).public_call call reached stands
    (DatagramsWait.later stands)
    (fun alone => stands.waits.public_call call alone reached.udp there.udp)

#print axioms DatagramsWait.start
#print axioms DatagramsWait.step

end StackAccept
