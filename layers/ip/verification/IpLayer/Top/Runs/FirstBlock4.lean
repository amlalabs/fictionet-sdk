import IpLayer.Top.Routed.At

/-! The first 8 octets of an ICMPv4 message that is put together and answered. The rules let two fragments at
offset 0 give them, one the identifier of an Echo and the other its sequence number; IP takes them from one. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The ICMPv4 message that an event puts together and answers has its first 8 octets, with the identifier and
the sequence number of an Echo (RFC 792), from one of its fragments: the data is cut "on 8 octet boundaries"
(RFC 791 3.2). -/
def FirstBlock4 (q : Whole.State) : Whole.Ev → Prop
  | .completeReasmIcmp4 _ k full _ _ _ (_ :: _) =>
      ∃ r, (k, r) ∈ q.reasm ∧ ∃ f ∈ r.fragments, f.start = 0 ∧ (payload4 full).take 8 = f.bytes.take 8
  | _ => True

/-- `FirstBlock4` of the event of the rules inside. -/
def IpNativeRoutedEv.FirstBlock4 (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev address, e.rule = some (ev, address) → IpLayerTop.FirstBlock4 st.q ev

/-- The end of a reassembly by its timeout answers no message. -/
theorem IpNativeRoutedEv.firstBlock4_of_end {st : IpEvolvedState} {e : IpNativeRoutedEv} {ended : Nat × Key}
    (named : e.reasmEnd = some ended) : e.FirstBlock4 st := by
  intro ev _ is_
  cases ev with
  | completeReasmIcmp4 =>
    cases e with
    | evolved e => cases e <;> cases is_ <;> cases named
    | _ => cases is_
  | _ => trivial

end IpLayerTop
