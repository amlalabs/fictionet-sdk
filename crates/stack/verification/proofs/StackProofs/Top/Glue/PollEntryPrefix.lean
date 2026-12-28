import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Glue.ClockedSockets

/-! # What the steps before the egress need of the joined layers, and the state they leave -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Read the native IP-medium flag as a fact about the link medium. -/
theorem is_ip_medium_spec {st : Stack R MB} {isIp : Bool}
    (h : Stack.is_ip_medium st = ok isIp) :
    (isIp = true → st.link.medium = .Ip) ∧ (isIp = false → st.link.medium = .Ethernet) := by
  simp only [StackEffect.is_ip_medium_eq] at h
  cases hm : st.link.medium with
  | Ip =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨fun _ => rfl, (fun hc => by cases hc)⟩
  | Ethernet =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨(fun hc => by cases hc), fun _ => rfl⟩

end StackGlue.Poll
