import StackProofs.Top.Glue.PollControlRunSteps
import StackProofs.Top.Glue.PollNativeEventOwed6

/-! # A refused IPv6 datagram is explained

A transport refuses a datagram of an IPv6 packet, whole or put together from fragments. The host
owes a Destination Unreachable about it to a first hop of its path, or has one of the five reasons
of `StackAccept.QuietError6` for none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept
open IpLayerV4 IpLayerV6
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config}

/-- The five reasons read off the native report are those of the text. -/
theorem quietError6_reasons {st : IpEvolvedState} {now : Nat} {p : List UInt8} {group : Bool}
    (quiet : QuietError6 (st.hostConfig c₀) st.routes4 st.routes6 st.q now p group) :
    StackAccept.QuietError6 c₀ st now p group := by
  rcases quiet with forbidden | limit | ring | noHop | noAddress
  · exact .forbidden forbidden
  · exact .limit limit
  · exact .ring ring
  · exact .noHop noHop
  · exact .noAddress noAddress

/-- The event of a refused IPv6 datagram has all three. -/
theorem controlled_handBack6 {past : List Nat} {st st' : IpEvolvedState} {t : U64}
    {p : List UInt8} {link : StackBoundary.LinkCast} {why : HandBack} {owe : Option StackBoundary.Frame}
    {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.handBack6 t.val p link why owe) t address sg6) st')
    (six : version p = 6)
    (quiet : owe = none →
      QuietError6 (st.hostConfig c₀) st.routes4 st.routes6 st.q t.val p (link != .unicast))
    (routed : ∀ f, owe = some f → version f.bytes = 6 ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.routes4
        st.routes6 st.q.paths t.val (Whole.key6 f.bytes) f.nextHop) :
    Accounted c₀ past st (arrivalEv6 (.handBack6 t.val p link why owe) t address sg6) st' := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Explained
    rw [(arrivalEv6_reading ..).1]
    exact ⟨six, fun none => quietError6_reasons (quiet none)⟩
  · intro _ more added f member
    have goes := owed_only (handBack6_owed step) routed added f member
    refine ⟨t.val, .inr (by rw [arrivalEv6_time]; rfl), ?_⟩
    rw [(arrivalEv6_reading ..).2, ite_eq_left goes.1]
    exact goes.2
  · unfold Arrived
    rw [(arrivalEv6_reading ..).1]
    trivial

#print axioms controlled_handBack6

end StackGlue.Poll
