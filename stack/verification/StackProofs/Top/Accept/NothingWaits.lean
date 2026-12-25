import IpLayer.Top.PutOff
import LinkLayer.Top.BareQuiet
import StackProofs.Top.Accept.WakeLeast
import StackProofs.Top.Glue.PollIpNoWait
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollWakeInTime

/-! # A stack on bare IP whose wake is later has nothing to send below the sockets

When the wake that the stack selects is later than its clock, Link has no notice for IP, and IP owes no message if none
was put off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerQueue StackAcceptJoin

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

theorem nothing_waits (reached : PublicReached p state m) (bare : state.ifaceState.stack.link.medium = .Ip)
    (table : TcpTableReady p.tcp state.sockets.tcp)
    (later : ∀ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake →
      state.ifaceState.stack.last_now.val < wake.val)
    (waits : IpNoWait state.ifaceState.stack.ip) :
    state.ifaceState.stack.link.owed_up_len = 0#usize ∧
      Owes (StackEffect.Tx.ipMem p.R p.MB) state.ifaceState.stack.ip.host.icmp [] := by
  obtain ⟨wake, selected, -⟩ := reached.wake_in_time table
  have past := later wake selected
  obtain ⟨ip, ipRan, -⟩ := reached.ip_wake_before
  have least := selected_le_lower selected (PublicLowerReached.bare_link reached.lower bare).quiet.wake ipRan
  constructor
  · by_contra some_
    have none_ := least.1
    rw [ite_eq_left (show state.ifaceState.stack.link.owed_up_len > 0#usize by scalar_tac)] at none_
    exact absurd (Nat.lt_of_lt_of_le past none_) (Nat.not_lt_zero _)
  · obtain ⟨-, owed, owes⟩ := ipNativeUnifiedRel_commitReadback reached.lower.lower.ip
    cases owed with
    | nil => exact owes
    | cons =>
      rcases wake_put_off owes ipRan (t := state.ifaceState.stack.last_now) (Nat.lt_of_lt_of_le past least.2) with ⟨_, _, put, -⟩ | unnamed
      · rw [waits.retry] at put; cases put
      · exact absurd waits.deferred unnamed.2

#print axioms nothing_waits

end StackGlue.Poll
