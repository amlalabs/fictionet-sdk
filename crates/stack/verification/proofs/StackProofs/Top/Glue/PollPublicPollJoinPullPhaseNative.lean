import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Effect.Stack.DrainLinkUpLoop

/-! # The native calls of one `pull_phase`, in order

Link's notices go to IP, and each lookup of IPv6 that failed to the sockets. Then TCP's
reports are read, and UDP's unless it owes none and nothing waits. Then the stack copies
IP's addresses if IP changed them, and the sockets sync with the stack if the copy did
change them and their generation is older. The answer is the sockets' mark of a quiet UDP
from before that sync. Each call starts where the one before returned. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Native

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- What the pull of Link did: nothing when it owed nothing and was not due, else its
loop of pulls and the new deadline. -/
inductive PullPhaseNotices (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : stackOn! lm im) (before : Socks) : stackOn! lm im → Socks → Prop
  | idle (early : ((start.link.owed_up_len > 0#usize) || (start.last_now ≥ start.link_due)) = false) :
      PullPhaseNotices tcp udp start before start before
  | drained {link : lm.State} {ip : StackDriven.IpState im} {after : Socks} {out : stackOn! lm im}
      (due : ((start.link.owed_up_len > 0#usize) || (start.last_now ≥ start.link_due)) = true)
      (loop : StackEffect.DrainRun (socketUpper tcp udp) start.last_now start.link start.ip before (link, ip, after))
      (deadline : Stack.sync_link_due lm.mem im.mem { start with link, ip } = ok out) :
      PullPhaseNotices tcp udp start before out after

/-- What became of the sockets after the stack's copy. -/
inductive PullPhaseSync (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (copied : ifaceOn! lm im) (pulled : Socks) : Bool → Socks → Prop
  /-- IP's addresses are the ones the stack had. -/
  | same : PullPhaseSync tcp udp copied pulled false pulled
  /-- The sockets have this generation already. -/
  | current (needs : facade.needs_config_sync pulled.config_gen copied.stack.config_gen = ok false) :
      PullPhaseSync tcp udp copied pulled true pulled
  | synced {after : Socks} (needs : facade.needs_config_sync pulled.config_gen copied.stack.config_gen = ok true)
      (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp copied pulled = ok after) :
      PullPhaseSync tcp udp copied pulled true after

structure PullPhaseCalls (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start : ifaceOn! lm im) (before : Socks) (quiet : Bool) (final : ifaceOn! lm im) (after : Socks)
    (drained copied : stackOn! lm im) (heard pulled : Socks) (changed : Bool) : Prop where
  maintenance : Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) start.stack before = ok (changed, copied, pulled)
  notices : PullPhaseNotices tcp udp start.stack before drained heard
  reports : sockets.upper.SocketSet.pull_transports tcp udp heard drained.last_now = ok pulled
  copy : Stack.sync6 lm.mem im.mem drained = ok (changed, copied)
  sync : PullPhaseSync tcp udp { start with stack := copied } pulled changed after
  answer : quiet = pulled.udp_quiet
  returned : final = { start with stack := copied }

theorem pull_phase_calls {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start final : ifaceOn! lm im} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start before = ok (quiet, final, after)) :
    ∃ drained copied heard pulled changed,
      PullPhaseCalls tcp udp start before quiet final after drained copied heard pulled changed := by
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, copied, pulled⟩, maintenance, _⟩ := Library.bind_ok_inv native
  rw [pull_phase_eq tcp udp start before maintenance] at run
  have parts := maintenance
  rw [poll_maintenance_now_eq] at parts
  obtain ⟨⟨drained, heard⟩, notices, parts⟩ := Library.bind_ok_inv parts
  obtain ⟨read, reports, parts⟩ := Library.bind_ok_inv parts
  obtain ⟨⟨moved, stack⟩, copy, parts⟩ := Library.bind_ok_inv parts
  have same_ := Library.ok_inj parts
  simp only [Prod.mk.injEq] at same_
  obtain ⟨rfl, rfl, rfl⟩ := same_
  have link : PullPhaseNotices tcp udp start.stack before drained heard := by
    cases due : (start.stack.link.owed_up_len > 0#usize) || (start.stack.last_now ≥ start.stack.link_due) with
    | false =>
      rw [due] at notices
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj notices
      exact .idle due
    | true =>
      rw [due] at notices
      simp only [↓reduceIte] at notices
      unfold Stack.drain_link_up at notices
      obtain ⟨⟨_, _, _⟩, loop, notices⟩ := Library.bind_ok_inv notices
      obtain ⟨_, deadline, notices⟩ := Library.bind_ok_inv notices
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj notices
      exact .drained due ((StackEffect.drain_link_up_loop_iff ..).1 loop) deadline
  cases moved with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨_, _, _, _, _, maintenance, link, reports, copy, .same, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, read, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨_, _, _, _, _, maintenance, link, reports, copy, .current read, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨_, _, _, _, _, maintenance, link, reports, copy, .synced read sync, rfl, rfl⟩

end Native

#print axioms pull_phase_calls

end StackGlue.Poll
