import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Facade.Clock
import TcpLayer.Top.Wake.Reads
import StackProofs.Top.Glue.PollRelation
import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.time_Duration
import FictionetStack.Groups.sockets_tcp_TcpSockets_live
import Library
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros
import FictionetStack.Groups.Stack_next_poll_ms
import FictionetStack.Groups.iface_InterfaceOf_poll_at
import FictionetStack.Groups.iface_InterfaceOf_poll_delay
import FictionetStack.Groups.sockets_upper_SocketSet_wake

/-! Public wake readback (`poll_at` and `poll_delay`) against the deadlines of the layers. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

variable {tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed} {udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
  {s : ifaceOn! lm im} {socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
  {lowerWake upperWake wake : U64}

/-- Public `poll_at` reads the least deadline, clamps against `timestamp`, and
leaves the interface state unchanged. -/
theorem poll_at_eq
    (hLower : Stack.lower_wake lm.mem im.mem s.stack = ok lowerWake)
    (hSocketWake : sockets.upper.SocketSet.wake tcpMem udpMem socketSet = ok upperWake)
    (wakeIs : (if lowerWake < upperWake then lowerWake else upperWake) = wake) (timestamp : time.Instant) :
    iface.InterfaceOf.poll_at lm.mem im.mem tcpMem udpMem s timestamp socketSet = (do
      let base ← facade.effective_micros s.stack.last_now timestamp.micros
      let rawMs ← iface.instant_to_ms timestamp
      let now ← Stack.clamped_now lm.mem im.mem s.stack rawMs
      let nextMs :=
        if wake = core.num.U64.MAX then none
        else if wake < now then some now
        else some wake
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some { micros := «at» }, s)) := by
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  obtain ⟨rawMs, hRawMs, _⟩ := micros_to_ms_spec timestamp.micros
  have hRaw : iface.instant_to_ms timestamp = ok rawMs := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [hRawMs]
  have hClampEx : ∃ now, Stack.clamped_now lm.mem im.mem s.stack rawMs = ok now := by
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨now, hNow⟩ := hClampEx
  let nextMs : Option U64 :=
    if wake = core.num.U64.MAX then none
    else if wake < now then some now
    else some wake
  obtain ⟨atOpt, hAt, _⟩ := poll_at_micros_spec base nextMs
  unfold iface.InterfaceOf.poll_at Stack.next_poll_ms
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq, StackTime.from_micros_eq]
  have hMinOk :
      (if lowerWake < upperWake then ok lowerWake else ok upperWake : Result U64) = ok wake := by
    rw [← wakeIs]
    split_ifs <;> rfl
  simp only [Std.bind_ok, hBase, hRaw, hSocketWake, hNow, hLower, hMinOk]
  have hNextEq :
      (if wake = core.num.U64.MAX then ok none
       else if wake < now then ok (some now)
       else ok (some wake) : Result (Option U64)) = ok nextMs := by
    dsimp only [nextMs]
    split_ifs <;> rfl
  rw [hNextEq, Std.bind_ok]
  change (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some ({ micros := «at» } : time.Instant), s)) =
    (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some ({ micros := «at» } : time.Instant), s))
  rfl

/-- Public `poll_delay` computes the delay from the same deadline and leaves
the interface state unchanged. -/
theorem poll_delay_eq
    (hLower : Stack.lower_wake lm.mem im.mem s.stack = ok lowerWake)
    (hSocketWake : sockets.upper.SocketSet.wake tcpMem udpMem socketSet = ok upperWake)
    (wakeIs : (if lowerWake < upperWake then lowerWake else upperWake) = wake) (timestamp : time.Instant) :
    iface.InterfaceOf.poll_delay lm.mem im.mem tcpMem udpMem s timestamp socketSet = (do
      let base ← facade.effective_micros s.stack.last_now timestamp.micros
      let rawMs ← iface.instant_to_ms timestamp
      let now ← Stack.clamped_now lm.mem im.mem s.stack rawMs
      let nextMs :=
        if wake = core.num.U64.MAX then none
        else if wake < now then some now
        else some wake
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at»
        ok (some { micros := d }, s)) := by
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  obtain ⟨rawMs, hRawMs, _⟩ := micros_to_ms_spec timestamp.micros
  have hRaw : iface.instant_to_ms timestamp = ok rawMs := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [hRawMs]
  have hClampEx : ∃ now, Stack.clamped_now lm.mem im.mem s.stack rawMs = ok now := by
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨now, hNow⟩ := hClampEx
  let nextMs : Option U64 :=
    if wake = core.num.U64.MAX then none
    else if wake < now then some now
    else some wake
  obtain ⟨atOpt, hAt, _⟩ := poll_at_micros_spec base nextMs
  unfold iface.InterfaceOf.poll_delay time.Duration.from_micros
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq]
  rw [poll_at_eq hLower hSocketWake wakeIs timestamp]
  simp only [Std.bind_ok, hBase, hRaw, hNow]
  change (do
      let (o, self1) ← (do
        let o ← facade.poll_at_micros base nextMs
        match o with
        | none => ok (none, s)
        | some «at» => ok (some ({ micros := «at» } : time.Instant), s))
      match o with
      | none => ok (none, self1)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at».micros
        ok (some ({ micros := d } : time.Duration), self1)) =
    (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at»
        ok (some ({ micros := d } : time.Duration), s))
  cases atOpt with
  | none =>
    rw [hAt]
    simp only [bind_tc_eq, Std.bind_ok]
  | some w =>
    rw [hAt]
    obtain ⟨d, hD, _⟩ := poll_delay_micros_spec base w
    simp only [bind_tc_eq, Std.bind_ok, hD]

#print axioms poll_at_eq
#print axioms poll_delay_eq

end StackGlue.Poll
