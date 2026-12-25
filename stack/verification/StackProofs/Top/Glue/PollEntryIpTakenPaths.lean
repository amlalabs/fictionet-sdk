import IpLayer.Top.Runs.TakenState
import IpLayer.Top.Routed.TakenHop6
import StackProofs.Top.Glue.PollEntryIpEvolvedState

/-! A host that takes in an IPv6 address has an IPv6 address of its own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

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

#print axioms IpEvolvedState.Taking.holds6

end StackGlue.Poll
