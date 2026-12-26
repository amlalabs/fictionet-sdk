import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Accept.WaitsCalls
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceSawTexts
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollTcpSetsNamed
import TcpLayer.Top.Calls.PutOffOnlyStart

/-! # The paths of the segments TCP put off still wait, between any two calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- A new net: TCP put nothing off, and the sockets have taken no configuration. -/
theorem PathsWait.start (start : PublicNetStart p before) :
    WaitsStand (PathsWait p) before.ifaceState.stack before.sockets where
  marked := by
    rw [← Library.ok_inj ((StackEffect.set_receive_limit_eq _ _).symm.trans start.limited)]
    exact iface_new_config_gen_marked start.ifaceNew
  waits := by
    unfold PathsWait SegmentsPutOff
    rw [(socket_set_new_fields start.socketsNew).tcpHostEq]
    exact .start p.storage.tcpLayer start.tcpNew start.installed
  inStep := .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

/-- **Every public call**, where TCP's clock is not past the stack's. -/
theorem PathsWait.step (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp)
    (clock : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (stands : WaitsStand (PathsWait p) before.ifaceState.stack before.sockets) :
    WaitsStand (PathsWait p) after.ifaceState.stack after.sockets := by
  have put := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr stands.waits
  refine (PathsWait.kept p).public_call call reached stands (fun b past => ?_) fun still => ?_
  · exact TcpTop.PutOffOnly.at_mtu.mp (put.past_clock p.storage.tcpLayer reached.tcp.1.1 (clock.trans_lt past))
  · rcases saw.tcp_or_kept still with ⟨_, _, named, ran⟩ | same
    · exact TcpTop.PutOffOnly.at_mtu.mp (ran.1.keeps_put_off reached.tcp.1 (named.sets_options table) put)
    · exact (PathsWait.kept p).table (next := after.sockets.tcp) stands.waits same

#print axioms PathsWait.start
#print axioms PathsWait.step

end StackAccept
