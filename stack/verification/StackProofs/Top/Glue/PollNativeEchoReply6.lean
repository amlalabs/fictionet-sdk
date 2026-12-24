import StackProofs.Top.Glue.PollNativeOwedHop6

/-! # What becomes of the Echo Reply a host has made -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The host has made an Echo Reply to the packet `p`, whose ICMPv6 header is at `position`. The reply is
owed over `selected`, the longest static route to the asker, or it is not owed: the asker has no first
hop, or the reply is longer than `most`, what its path takes. The rules say which address it goes from. -/
structure EchoReply6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (redirect : Option (U32 × U32 × U8 × U32)) (now most : Nat)
    (p : Bytes) (position : Nat) (selected : Option U128) (owe : List StackBoundary.Frame) : Prop where
  specified : source6 p ≠ List.replicate 16 0
  remote : loopback6 (source6 p) = false
  longest : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (source6 p)) now (selected.map UScalar.bv)
  silent : owe = [] → (selected = none ∧ ∃ asker : U128, source6 p = natBytes 16 asker.val ∧
      hop6Of c.gateway6 e6 asker = none) ∨ most < 40 + (limit6 p - position)
  owed : ∀ f ∈ owe, RoutedFrame6 c e4 e6 r6 g4 g6 redirect now selected f ∧
    (∃ source, Whole.key6 f.bytes = ⟨true, source, source6 p, 0⟩) ∧ 40 + (limit6 p - position) ≤ most

/-- The ICMPv6 message at `position` of `p` is an Echo Request without an error. -/
abbrev EchoAt6 (p : Bytes) (position : Nat) : Prop :=
  (∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e) ∧
    ∃ code id sq data, icmp6Meaning (slice p position (limit6 p - position)) = some (.echoRequest code id sq data)

/-- An ICMPv6 message of type 128 with no error in it is an Echo Request. -/
theorem echoAt6_of_type {p : Bytes} {position : Nat} (kind : byteAt p position = 128)
    (sound : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e) :
    EchoAt6 p position := by
  refine ⟨sound, ?_⟩
  have whole : ¬ (slice p position (limit6 p - position)).length <
      (if icmp6IsKnown (icmpType (slice p position (limit6 p - position))) then 8 else 4) :=
    fun short => sound .truncated short
  have type : icmpType (slice p position (limit6 p - position)) = 128 := by
    have some_ : 0 < (slice p position (limit6 p - position)).length := by
      split at whole <;> omega
    rw [← kind]
    unfold icmpType byteAt slice at *
    simp only [List.length_take] at some_
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
  rw [type] at whole
  unfold icmp6Meaning
  simp only [type, whole, ↓reduceIte]
  exact ⟨_, _, _, _, rfl⟩

/-- The host has made no Echo Reply to `p`: the asker is `::` or `::1`, or `p` is to a group and the host has
no address to reply from. -/
def NoEchoReply6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (p : Bytes) : Prop :=
  source6 p = List.replicate 16 0 ∨ loopback6 (source6 p) = true ∨
    (multicast6 (destination6 p) = true ∧ ¬ ∃ a, (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast a)

end StackGlue.Poll
