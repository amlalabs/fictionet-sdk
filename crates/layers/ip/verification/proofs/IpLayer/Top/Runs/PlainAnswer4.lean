import IpLayer.Top.Routed.At

/-! What the rules leave open of an answer to an ICMPv4 message, and IP does not. A host may answer an Information
Request (RFC 1122 3.2.2.7); IP does not. Of a message put together, two fragments at offset 0 may give the first 8
octets, one the identifier of an Echo and the other its sequence number; IP takes them from one. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- An event answers no Information Request (RFC 792, type 15). An ICMPv4 message that it puts together and answers has
its first 8 octets, with the identifier and the sequence number of an Echo, from one of its fragments: the data is cut
"on 8 octet boundaries" (RFC 791 3.2). -/
def PlainAnswer4 (q : Whole.State) : Whole.Ev → Prop
  | .icmp4 _ p _ _ _ (_ :: _) => byteAt (payload4 p) 0 ≠ 15
  | .completeReasmIcmp4 _ k full _ _ _ (_ :: _) => byteAt (payload4 full) 0 ≠ 15 ∧
      ∃ r, (k, r) ∈ q.reasm ∧ ∃ f ∈ r.fragments, f.start = 0 ∧ (payload4 full).take 8 = f.bytes.take 8
  | _ => True

theorem PlainAnswer4.icmp4 {q : Whole.State} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {up}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} (other : byteAt (payload4 p) 0 ≠ 15) :
    PlainAnswer4 q (.icmp4 now p link up act owe) := by
  cases owe with
  | nil => trivial
  | cons => exact other

/-- `PlainAnswer4` of the event of the rules inside. -/
def IpNativeRoutedEv.PlainAnswer4 (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  ∀ ev address, e.rule = some (ev, address) → IpLayerTop.PlainAnswer4 st.q ev

/-- The end of a reassembly by its timeout answers no message. -/
theorem IpNativeRoutedEv.plainAnswer4_of_end {st : IpEvolvedState} {e : IpNativeRoutedEv} {ended : Nat × Key}
    (named : e.reasmEnd = some ended) : e.PlainAnswer4 st := by
  intro ev _ is_
  cases ev with
  | completeReasmIcmp4 | icmp4 =>
    cases e with
    | evolved e => cases e <;> cases is_ <;> cases named
    | inHost => cases is_; cases named
    | _ => cases is_
  | _ => trivial

end IpLayerTop
