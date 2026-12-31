import LinkLayer.Lemmas.Nd.Moves

/-! # What Link knows of link addresses came in messages of Neighbor Discovery

What is true of each link address that a message brings stays true of all that Link holds (`linked_step`). -/

open Machines
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open _root_.Link.Calls (NdState Ev Step)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The message that the event takes, if any, came in its frame, and the rules let a host act on it. -/
def Took : Ev → Prop
  | .nd b f t ip icmp (.accept body os) .. => _root_.Link.Calls.CarriesNd b f ip icmp ∧
      ∃ nonce c n, ReceivesConfiguredFor nonce (NdState.rx c n t) ip icmp (.accept body os)
  | _ => True

variable {c : _root_.Link.Calls.Config} {link : Ip6 → Mac → Prop}

/-- **A step of Link keeps what is true of its link addresses**, if it is true of those that the message of the step brings. -/
theorem linked_step {q q' : _root_.Link.Calls.State} {e : Ev} (was : ∀ a mac, linkOf q.nd a = some mac → link a mac)
    (brought : ∀ a mac, Brings a mac e → link a mac) (step : Step c q e q') : ∀ a mac, linkOf q'.nd a = some mac → link a mac := by
  by_cases up : ∃ u chosen, e = .up u chosen
  · obtain ⟨_, _, rfl⟩ := up
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame step
    exact was
  · exact fun a mac is =>
      ((step_moves step fun u chosen is => up ⟨u, chosen, is⟩).linked a mac is).elim (was a mac) (brought a mac)

/-- For a host with the configured bound on the MTU, a step takes a message by the rules. -/
theorem took {q q' : _root_.Link.Calls.State} {e : Ev} (bound : c.configuredMtuBound = true) (step : Step c q e q') : Took e := by
  unfold Took
  split
  · obtain ⟨-, -, carried, -, receives, -⟩ := step
    split at receives
    · rw [bound, Bool.true_or, ite_eq_left rfl] at receives
      exact ⟨carried, _, _, _, receives⟩
    · cases receives
  · trivial

end LinkLayerNdRecv
