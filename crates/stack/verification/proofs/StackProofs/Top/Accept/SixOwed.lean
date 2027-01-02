import IpLayer.Top.FramesOwed
import StackProofs.Top.Control.OwnHops
import StackProofs.Top.Glue.PollEgressIpOwesFirst

/-! # A host without an IPv6 address owes no IPv6 message to one station -/

open fictionet_layer_ip
open FictionetSpec.Ip IpLayerQueue IpLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {rest : List StackBoundary.Frame}

/-- With no IPv6 address in IP's table no such message stands behind the others. -/
theorem OwesThenSix.alone (owes : OwesThenSix state.ifaceState.stack.ip rest) (reached : PublicReached p state m)
    (none_ : state.ifaceState.stack.ip.host.v6_len.val = 0) : Owes (ipMem p.ip) state.ifaceState.stack.ip.host.icmp rest := by
  obtain ⟨_, native, more, rfl, six⟩ := owes
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  have groups := (at_.control.reasons reached.covered).unheld6 (fun start => .start start fun _ no => by cases no)
    fun start => start.2.2.2.2.2.2.1.2.1
  have held : st.q.six.held = [] := by
    obtain ⟨_, -, -, same⟩ := at_.inv.addr6
    rw [at_.inv.six.held, ← same, none_]; rfl
  have same := native.unique at_.inv.owed
  cases more with
  | nil => rwa [List.append_nil] at native
  | cons f _ =>
    obtain ⟨long, version, single⟩ := six f (.head _)
    exact nomatch single.symm.trans (groups held f (same ▸ List.mem_append_right _ (.head _)) long version)

#print axioms OwesThenSix.alone

end StackGlue.Poll
