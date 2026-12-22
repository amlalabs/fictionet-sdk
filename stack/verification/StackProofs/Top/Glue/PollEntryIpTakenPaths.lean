import StackProofs.Top.Glue.PollEntryIpTaken

/-! The IPv6 paths of a host do not depend on an address it only takes in: which destinations are on
its links, and its routers, are the host's own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

theorem firstHop6_taking {cfg : HostConfig} {taken : TakenAddress} {st : HostPaths} {k : PathKey}
    {hop : List UInt8} (v6 : k.ipv6 = true) :
    FirstHop (hostConfigTaking cfg taken) st k hop ↔ FirstHop cfg st k hop := by
  obtain ⟨ipv6, source, destination, tos⟩ := k
  cases v6
  constructor <;> intro first <;> cases first with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | byDefault _ remote noEntry listed usable legal =>
    exact .byDefault _ remote noEntry listed usable legal

/-- An address taken in is taken in by a router the host holds. -/
theorem _root_.IpLayerTop.IpEvolvedState.Taking.holds6 {c₀ : Config} {st : IpEvolvedState} {at_ : U64}
    {taken : TakenAddress} {datagram : Option (List UInt8)}
    (taking : st.Taking c₀ at_ taken datagram) (some_ : taken.v6.isSome = true) :
    st.q.six.held ≠ [] := by
  obtain ⟨d, named⟩ := Option.isSome_iff_exists.mp some_
  have takes := (taking.v6 d named).1
  intro none
  unfold IpEvolvedState.takes6 at takes
  rw [none] at takes
  simp only [List.any_nil, Bool.and_eq_true] at takes
  obtain ⟨_, router⟩ := takes
  cases (selectRoute6 st.routes6 d at_) <;> simp at router

#print axioms firstHop6_taking
#print axioms IpEvolvedState.Taking.holds6

end StackGlue.Poll
