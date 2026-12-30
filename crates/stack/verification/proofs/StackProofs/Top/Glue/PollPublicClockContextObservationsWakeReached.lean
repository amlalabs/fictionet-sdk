import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsSequence
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpMtu

/-! # What both public wake reads answer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Both public wake reads answer from one deadline at every timestamp, the least of the four layers, and return the
interface they were called on. -/
theorem public_wake_observed {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : ifaceOn! lm im} {ss : Socks} (ready : PublicWakeReady tcp udp ss) {lower tcpWake udpWake : U64}
    (lowerRead : Stack.lower_wake lm.mem im.mem s.stack = ok lower)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpLayerWake udp ss = ok udpWake) :
    ∃ wake, PublicWakeSelected tcp udp s ss wake ∧ ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake := by
  have upperRead := socket_wake ready tcpRead udpRead
  generalize upperIs : (if tcpWake < udpWake then tcpWake else udpWake) = upper at upperRead
  obtain ⟨wake, wakeIs⟩ : ∃ wake, (if lower < upper then lower else upper) = wake := ⟨_, rfl⟩
  have least : upper.val = min tcpWake.val udpWake.val := upperIs ▸ wake_min_val _ _
  refine ⟨wake, ⟨lower, tcpWake, udpWake, upper, lowerRead, tcpRead, udpRead, upperRead, least, ?_⟩, fun timestamp => ?_⟩
  · rw [← wakeIs, wake_min_val, least]
  have atEq := poll_at_eq lowerRead upperRead wakeIs timestamp
  have delayEq := poll_delay_eq lowerRead upperRead wakeIs timestamp
  obtain ⟨raw, rawRun, _⟩ := micros_to_ms_spec timestamp.micros
  have rawRead : iface.instant_to_ms timestamp = ok raw := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [rawRun]
  let now : U64 := if raw < s.stack.last_now then s.stack.last_now else raw
  have nowRead : Stack.clamped_now lm.mem im.mem s.stack raw = ok now := by
    rw [StackEffect.clamped_now_eq, StackEffect.clampedNow]
  obtain ⟨base, at_, delay, baseRun, atRun, delayRun, answer⟩ :=
    public_wake_answer_of_formula s.stack.last_now timestamp wake now (by
      intro raw' run
      obtain rfl := Library.ok_inj (rawRun.symm.trans run)
      rfl)
  rw [baseRun, rawRead, Std.bind_ok, Std.bind_ok, nowRead, Std.bind_ok] at atEq delayEq
  dsimp only at atEq delayEq
  rw [atRun, Std.bind_ok] at atEq delayEq
  refine ⟨⟨_, _, ?_, ?_, answer⟩⟩
  · rw [atEq]; cases at_ <;> rfl
  · rw [delayEq]
    cases at_ with
    | none => cases Library.ok_inj delayRun; rfl
    | some w =>
      dsimp only at delayRun ⊢
      obtain ⟨d, run, rest⟩ := Library.bind_ok_inv delayRun
      cases Library.ok_inj rest
      rw [run, Std.bind_ok]; rfl

#print axioms public_wake_observed

end StackGlue.Poll
