import IpLayer.Top.Inside.Receives
import StackProofs.Effect.UdpMaxSizes
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StaysInRun
import StackProofs.Top.Control.PublicRecord
import StackProofs.Top.Glue.StepInside

/-! # What a UDP send is told of an address of the host itself

`Stack::turns_back_at` answers by the rules whether a datagram stays inside, and `Stack::udp_max_sizes` then names what the host
receives. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open RfcFormIpReading (ipAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {r : Records} {remote : addresses.Address}

private theorem turnsBack_reads (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    {home : Bool} (turned : tx.Stack.turns_back_at p.link.mem p.ip.mem state.ifaceState.stack remote
      state.ifaceState.stack.last_now = ok home) :
    IpNow s r fun st =>
      (home = true ↔ st.Keeps s.ip (s.medium = .Ip) state.ifaceState.stack.last_now.val (ipAddrOf remote)) ∧
      ∀ {source tos sizes}, home = true →
        Stack.udp_max_sizes p.link.mem p.ip.mem state.ifaceState.stack source remote tos = ok sizes →
        sizes.2.val + (headers (isV6 remote) - 8) = hostTakes s.ip st (isV6 remote) := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  obtain ⟨_, again, keeps⟩ := turns_back_at_kept at_.routedAt remote state.ifaceState.stack.last_now
  cases Library.ok_inj (turned.symm.trans again)
  unfold IpNow
  rw [log]
  refine ⟨st, holds.control (at_.control.reasons reached.covered).control, ?_, fun {source tos sizes} is found => ?_⟩
  · rw [ipAddrOf_eq, holds.ip, holds.medium, ← reached.lower.medium]
    exact keeps
  · subst is
    unfold hostTakes
    rw [holds.ip, at_.hostConfig_eq]
    cases remote with
    | V4 _ =>
      obtain ⟨_, asked, value⟩ := at_.inv.routed.max_sizes4_receives _ _
      obtain ⟨_, answer, -, second⟩ := StackEffect.udp_max_sizes_v4 source asked turned
      cases Library.ok_inj (found.symm.trans answer)
      exact (congrArg (· + 20) second).trans value
    | V6 _ =>
      obtain ⟨_, asked, value⟩ := at_.inv.routed.max_sizes6_receives _
      obtain ⟨_, answer, -, second⟩ := StackEffect.udp_max_sizes_v6 source tos asked turned
      cases Library.ok_inj (found.symm.trans answer)
      exact (congrArg (· + 40) second).trans value

/-- A datagram that does not turn back leaves the host. -/
theorem leaves_of_turned (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (away : tx.Stack.turns_back_at p.link.mem p.ip.mem state.ifaceState.stack remote state.ifaceState.stack.last_now = ok false) :
    ¬ StaysHere s r state.ifaceState.stack.last_now.val (ipAddrOf remote) := fun stays =>
  have ⟨_, run, keeps, _⟩ := turnsBack_reads reached holds log away
  Bool.false_ne_true (keeps.mpr (stays.in_run run))

/-- One that turns back stays inside, and the second size that UDP is told is what the host receives, without the IP header. -/
theorem stays_of_turned (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (home : tx.Stack.turns_back_at p.link.mem p.ip.mem state.ifaceState.stack remote state.ifaceState.stack.last_now = ok true)
    {source : addresses.Address} {tos : U8} {sizes : Usize × Usize}
    (found : Stack.udp_max_sizes p.link.mem p.ip.mem state.ifaceState.stack source remote tos = ok sizes) :
    StaysHere s r state.ifaceState.stack.last_now.val (ipAddrOf remote) ∧
      IpNow s r fun st => sizes.2.val + (headers (isV6 remote) - 8) = hostTakes s.ip st (isV6 remote) :=
  have ⟨st, run, keeps, size⟩ := turnsBack_reads reached holds log home
  ⟨⟨st, run, keeps.mp rfl⟩, st, run, size rfl found⟩

#print axioms leaves_of_turned
#print axioms stays_of_turned

end StackAccept
