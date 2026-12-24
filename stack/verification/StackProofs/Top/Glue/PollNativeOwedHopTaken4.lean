import StackProofs.Top.Glue.PollAnyIpV4Expire
import StackProofs.Top.Glue.PollNativeRouter4Hop

/-! # The error about an address the host takes in goes to a first hop of its own path

An IPv4 reassembly ends, and its datagram was for an address the host only takes in. The event names
the router its table gives for the source; the rules of the ordered table give the same first hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every message made owed by the end of an IPv4 reassembly about an address the host takes in is
an IPv4 datagram, and goes to a first hop of its own path at the clock of the event. -/
theorem taken_expire4_routed {c₀ : Config} {st st' : IpEvolvedState} (works : WorkingRoutes4 st) {now : Nat} {k : Key}
    {owe : List StackBoundary.Frame} {clock : U64} {address : TakenAddress} {router : Option U32}
    {sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st
      (.evolved (.taken (.expireReasm4 now k owe) clock address router sg6)) st')
    {more : List StackBoundary.Frame} (added : st'.q.owed = st.q.owed ++ more) :
    ∀ f ∈ more, byteAt f.bytes 0 / 16 = 4 ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) address) st.routes4 st.routes6
        st.q.paths now (Whole.key4 f.bytes) f.nextHop := by
  obtain ⟨⟨_, _, _, _, _, _, q', moved, rfl⟩, -, same, r, z, -, -, -, -, rfl, reply⟩ := step
  obtain ⟨_, facts⟩ := step_expire_reasm4_facts (ch := ipChoices) moved
  have owed : more = owe := by
    refine List.append_cancel_left (added.symm.trans ?_)
    show q'.owed = _
    rw [facts.state_eq]
  subst owed same
  obtain ⟨-, -, full, out, x, response, cut, carries, each⟩ := reply
  intro f inside
  obtain ⟨-, tos, first⟩ := each f inside
  obtain ⟨d, carried, -, -⟩ := carried_of_carries4Reply carries inside
  have long : 20 ≤ f.bytes.length := by
    by_contra short
    exact carried.1.1 .truncated (.inl (by omega))
  refine ⟨by_contra fun other => carried.1.1 .badVersion ⟨by omega, other⟩, ?_⟩
  have to_ : (Whole.key4 f.bytes).destination = natBytes 4 (wireSource4 z.invoking).val := by
    rw [key4_of_carries4Reply carries inside tos, (StackEffect.ends_of_cut cut).2, response.fields.dst_eq]
    rfl
  obtain ⟨sound, table, len, rows⟩ := works
  have chosen := selectRoute4_ordered table len (wireSource4 z.invoking) clock
  rw [rows] at chosen
  refine orderedFirstHop_of_router4 rfl sound ?_ first
  rw [to_, addr4_natBytes]
  exact chosen

#print axioms taken_expire4_routed

end StackGlue.Poll
