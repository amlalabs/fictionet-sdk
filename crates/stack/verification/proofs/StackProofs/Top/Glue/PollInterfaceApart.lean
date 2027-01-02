import StackProofs.Top.Glue.InsideTurned
import StackProofs.Top.Glue.PollEgressStepsKeep
import StackProofs.Top.Glue.PollPublicRun

/-! # Receiving and sending change only the stack of the interface

`apart` is all of the interface beside its stack: the settings asked for, whether they are still to be applied, and
its clock. The pulls, the frames that come, each step of a transport and the egress loop keep it. The egress loop also
counts the packets that stay inside the host, and that count never falls (`turns_grow`). -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The interface beside its stack. -/
def apart {im : IpMemory} (s : ifaceOn! lm im) : iface.context.Context × Bool × fictionet_core.Time :=
  (s.cx, s.changed, s.now)

/-- A pull changes only the stack. -/
theorem pull_phase_beside {before after : ifaceOn! lm im} {sockets written : Sockets} {empty : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp before sockets = ok (empty, after, written)) :
    ∃ stack, after = { before with stack } := by
  unfold iface.InterfaceOf.pull_phase at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      exact ⟨_, rfl⟩
    · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      exact ⟨_, rfl⟩
  · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact ⟨_, rfl⟩

theorem pull_phase_keeps_apart {before after : ifaceOn! lm im} {sockets written : Sockets} {empty : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp before sockets = ok (empty, after, written)) :
    apart after = apart before := by
  obtain ⟨_, rfl⟩ := pull_phase_beside run
  rfl

private theorem ReceiveLoopRun.keeps_apart
    {before : ifaceOn! lm im} {dev : D} {sockets : Sockets}
    {isIp acquiring received : Bool} {out : Bool × ifaceOn! lm im × D × Sockets}
    (run : ReceiveLoopRun isIp acquiring driver tcp udp now before dev sockets received out) :
    apart out.2.1 = apart before := by
  induction run with
  | stop => rfl
  | step _ _ _ _ ih => exact ih

theorem receive_frames_keeps_apart
    {before after : ifaceOn! lm im} {dev dev' : D} {sockets written : Sockets}
    {isIp acquiring received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring lm.mem im.mem driver tcp udp before now dev sockets =
      ok (received, after, dev', written)) :
    apart after = apart before :=
  ((receive_frames_loop_iff isIp acquiring driver tcp udp now before dev sockets false _).mp run).keeps_apart

/-- A step of TCP changes the stack, and counts a segment that stays inside the host. -/
theorem tcp_step_beside {before after : ifaceOn! lm im}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) :
    ∃ stack local_turns, after = { before with stack, local_turns } ∧ (local_turns = before.local_turns ∨
      went = .Sent ∧ TcpTurned isIp tcp udp before sockets .Sent after written ∧ local_turns.val = before.local_turns.val + 1) := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
    obtain ⟨⟨action, _, _⟩, planned, run⟩ := Library.bind_ok_inv run <;>
    cases action <;> simp only [uncurry_apply_pair] at run
  all_goals first
    | cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      exact ⟨_, _, rfl, .inl rfl⟩
    | obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run <;>
        cases (Prod.mk.inj (Library.ok_pair_inj run).2).1 <;> exact ⟨_, _, rfl, .inl rfl⟩
    | obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have back := StackEffect.Iface.TurnBackTcp.of_run turned
      obtain ⟨_, _, _, rfl⟩ := back.beside
      refine ⟨_, _, rfl, ?_⟩
      obtain ⟨-, same, -⟩ | ⟨⟨rfl, -, counted⟩, -⟩ := back.counts
      · exact .inl (congrArg (·.local_turns) same)
      · exact .inr ⟨rfl, ⟨planned, turned⟩, counted⟩

theorem tcp_step_keeps_apart {before after : ifaceOn! lm im}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) : apart after = apart before := by
  obtain ⟨_, _, rfl, -⟩ := tcp_step_beside run
  rfl

/-- A step of UDP changes the stack, and counts a datagram that stays inside the host. -/
theorem udp_step_beside {before after : ifaceOn! lm im}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) :
    ∃ stack local_turns, after = { before with stack, local_turns } ∧ (local_turns = before.local_turns ∨
      went = .Sent ∧ UdpTurned isIp tcp udp before sockets .Sent after written ∧ local_turns.val = before.local_turns.val + 1) := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
    obtain ⟨⟨action, _, _⟩, planned, run⟩ := Library.bind_ok_inv run <;>
    cases action <;> simp only [uncurry_apply_pair] at run
  all_goals first
    | cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      exact ⟨_, _, rfl, .inl rfl⟩
    | obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run <;>
        cases (Prod.mk.inj (Library.ok_pair_inj run).2).1 <;> exact ⟨_, _, rfl, .inl rfl⟩
    | obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      have back := StackEffect.Iface.TurnBackUdp.of_run turned
      obtain ⟨_, _, _, rfl⟩ := back.beside
      refine ⟨_, _, rfl, ?_⟩
      obtain ⟨-, same, -⟩ | ⟨⟨rfl, -, counted⟩, -⟩ := back.counts
      · exact .inl (congrArg (·.local_turns) same)
      · exact .inr ⟨rfl, ⟨planned, turned⟩, counted⟩

theorem udp_step_keeps_apart {before after : ifaceOn! lm im}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) : apart after = apart before := by
  obtain ⟨_, _, rfl, -⟩ := udp_step_beside run
  rfl

/-- Each step of egress keeps it. -/
theorem egress_steps_keep_apart (kept : iface.context.Context × Bool × fictionet_core.Time) :
    EgressLoopKeep (fun (s : ifaceOn! lm im) (_ : D) => apart s = kept) driver now tcp udp where
  tcp_step ran := (tcp_step_keeps_apart ran).trans
  udp_step ran := (udp_step_keeps_apart ran).trans
  lower_step _ := id
  clocks clocked held := by cases clocked; exact held
  between := id
  settle _ := id
  place _ := id
  lookups := fun ⟨_, _, same, _⟩ kept => same ▸ kept

/-- **The count of the packets that stayed inside the host never falls** in the egress loop. -/
theorem turns_grow (least : Nat) :
    EgressLoopKeep (fun (s : ifaceOn! lm im) (_ : D) => least ≤ s.local_turns.val) driver now tcp udp where
  tcp_step ran held := by
    obtain ⟨_, _, rfl, same | ⟨-, -, one⟩⟩ := tcp_step_beside ran
    · exact same ▸ held
    · simp only; omega
  udp_step ran held := by
    obtain ⟨_, _, rfl, same | ⟨-, -, one⟩⟩ := udp_step_beside ran
    · exact same ▸ held
    · simp only; omega
  lower_step _ := id
  clocks clocked held := by cases clocked; exact held
  between := id
  settle _ := id
  place _ := id
  lookups := fun ⟨_, _, same, _⟩ held => same ▸ held

/-- The egress loop changes of `apart` nothing. -/
theorem egress_loop_run_keeps_apart {before after : State} {isIp udpEmpty prior changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty before after prior changed) :
    apart after.ifaceState = apart before.ifaceState :=
  (egress_steps_keep_apart _).loop (fun ran => (pull_phase_keeps_apart ran).trans) run rfl

#print axioms turns_grow
#print axioms egress_loop_run_keeps_apart

end StackGlue.Poll
