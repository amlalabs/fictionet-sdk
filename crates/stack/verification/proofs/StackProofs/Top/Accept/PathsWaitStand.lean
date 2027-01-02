import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Accept.WaitsCalls
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceSawTexts
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollTcpSetsNamed
import TcpLayer.Top.Calls.PutOffOnlyGrown
import TcpLayer.Top.Calls.PutOffOnlyStart
import TcpLayer.Top.Calls.RanPutOff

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
    rw [start.iface]
    exact (iface_new_config_gen_marked start.ifaceNew :)
  waits := by
    intro t _
    unfold SegmentsPutOff
    rw [(socket_set_new_fields start.socketsNew).tcpHostEq]
    exact .start p.storage.tcpLayer start.tcpNew start.installed
  inStep := .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

private theorem PathsWait.put (stands : WaitsStand (PathsWait p) before.ifaceState.stack before.sockets) (t : U64)
    (past : t.val ≤ before.ifaceState.stack.last_now.val) :
    TcpTop.PutOffOnly p.tcp.fictionet_layer_tcpmemoryMemoryInst t.val (WaitsNow before.ifaceState.stack t)
      (tcpAtMtu before.sockets.tcp.host m.base.mtu) := TcpTop.PutOffOnly.at_mtu.mpr (stands.waits t past)

/-- At a later clock, what was put off by the old one is of an earlier time, and nothing was put off after it. -/
theorem PathsWait.later (reached : PublicReached p before m)
    (clock : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (stands : WaitsStand (PathsWait p) before.ifaceState.stack before.sockets) (later : U64)
    (new : before.ifaceState.stack.last_now.val < later.val) :
    PathsMayWait p { before.ifaceState.stack with last_now := later } before.sockets := by
  intro t _
  rcases le_or_gt t.val before.ifaceState.stack.last_now.val with old | new
  · exact (stands.waits t old).weaker fun _ _ _ _ now_ => absurd (congrArg UScalar.val now_) (old.trans_lt new).ne
  · exact TcpTop.PutOffOnly.at_mtu.mp ((put stands _ le_rfl).past_clock p.storage.tcpLayer reached.tcp.1 (clock.trans_lt new))

/-- **Every public call**, where TCP's clock is not past the stack's. -/
theorem PathsWait.step (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp)
    (clock : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (stands : WaitsStand (PathsWait p) before.ifaceState.stack before.sockets) :
    WaitsStand (PathsWait p) after.ifaceState.stack after.sockets := by
  refine (PathsWait.kept p).public_call call reached stands (later reached clock stands) fun still => ?_
  rcases saw.tcp_or_kept still with ⟨_, _, _, _, named, grown, ran⟩ | same
  · obtain ⟨_, -, longer, without⟩ := grown.storage.rows
    refine fun t past => TcpTop.PutOffOnly.at_mtu.mp (ran.1.put_off (reached.tcp.grown grown).1
      (fun ⟨_, _⟩ _ set ⟨_, is⟩ => by cases is; exact named.sets_options table set) ?_)
    rw [grown.host]
    exact (put stands t past).grown p.storage.tcpLayer longer without
  · exact fun t past => by unfold SegmentsPutOff; rw [same]; exact stands.waits t past

#print axioms PathsWait.start
#print axioms PathsWait.step

end StackAccept
