import StackProofs.Top.Glue.PollNativeOwedOutputCallbackLedgerStep

/-! # A step whose event makes no message adds none to the owed ones

So there is no message whose hop could be wrong. This is all there is to say of the messages of a
datagram received or sent, a message that leaves, an IPv4 fragment, an IPv4 reassembly that completes
or is dropped, a report of the link, advice, a path's size, a setting, a configuration and the clock.

Not said here: what holds of an IPv6 packet or fragment that arrived, or of an IPv6 reassembly that
completed or was dropped, and whether silence about it has a reason. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeRoutedStep_owes_nothing {c₀ : Config} {st st' : IpEvolvedState}
    {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') (made : owedMade e = [])
    {more : List StackBoundary.Frame} (added : st'.q.owed = st.q.owed ++ more) : more = [] := by
  have size := (ipNativeRoutedStep_owed step).length_le
  rw [made, added] at size
  simp only [List.map_append, List.length_append, List.length_map, List.append_nil] at size
  exact List.eq_nil_of_length_eq_zero (by omega)

#print axioms ipNativeRoutedStep_owes_nothing

end StackGlue.Poll
