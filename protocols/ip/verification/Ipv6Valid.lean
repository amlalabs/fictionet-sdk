import Ipv6Walk
import Ip.Facts.Receive6

/-! # Which IPv6 packets the decoder must refuse and must accept

`ipv6::decode` refuses every packet that breaks a rule a node must reject
for (`Ipv6MustReject`) and accepts every packet that breaks no rule
(`Ipv6Valid`), for the node it is written for (`Ipv6Walk.C`).

On an accepted packet the walk over its headers ended with a tail and the
early Hop-by-Hop check found nothing (`Ipv6Walk.decode_spec`), so the only
errors the packet can break are the ones the walk records without stopping:
PadN data not zero, an option out of its alignment, a first fragment without
the whole header chain (`ipv6Walk_props`). A node may reject for those but
need not (`Ipv6Error.mandatory`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace Ipv6Valid

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- A packet the walk ended for, with no early Hop-by-Hop error and its
payload there, breaks no rule a node must reject for. -/
theorem not_mustReject {B : Bytes} {t : Ipv6Tail} (h40 : 40 ≤ B.length)
    (hfit : 40 + v6PacketPayloadLength B ≤ B.length) (v6 : v6Version B = 6)
    (hres : (ipv6Walk Ipv6Walk.C B).result = .ok t)
    (hearly : v6EarlyHbhError Ipv6Walk.C B = none) : ¬ Ipv6MustReject Ipv6Walk.C B := by
  intro ⟨e, he, hm⟩
  cases hk : walkKind e
  · cases e <;> simp [walkKind] at hk
    · rcases he with h | ⟨-, -, h⟩ <;> omega
    · exact he.2 v6
  · rcases (hasError_walk hk).mp he with ⟨-, -, hearly' | ⟨-, hs | ⟨es, hes, -⟩⟩⟩
    · rw [hearly] at hearly'; cases hearly'
    · have := List.all_eq_true.mp (ipv6Walk_props Ipv6Walk.C B).1 e hs
      simp [softOk, hm] at this
    · rw [hres] at hes; cases hes

/-- RFC 8200 4 and RFC 4443 3.4, the packets a node must discard and the
ones it must take: `ipv6::decode` refuses every packet that breaks a rule a
node must reject for (`Ipv6MustReject`: "it MUST discard the packet"), and
accepts every packet that breaks no rule (`Ipv6Valid`). A packet that
breaks only a rule a node may reject for (a first fragment without the
whole header chain, RFC 7112 5) it may refuse. -/
theorem ipv6_datagram_decode (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      (Ipv6MustReject ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) →
        ∃ e, r = .Err e) ∧
      (Ipv6Valid ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) →
        ipv6OptionLimitAt ⟨fun _ => false, fun _ => true, fun _ => 0⟩ 8 (wire p.val) = none →
        ∃ k, r = .Ok k) ⦄ := by
  apply WP.spec_mono (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
  intro r hr
  cases r with
  | Ok k =>
    obtain ⟨hres, h40, hfit, v6, -, -, -, hearly, -⟩ := hr
    exact ⟨fun m => absurd m (not_mustReject h40 hfit v6 hres hearly), fun _ _ => ⟨k, rfl⟩⟩
  | Err e =>
    cases e with
    | OptionLimit q =>
      exact ⟨fun _ => ⟨.OptionLimit q, rfl⟩, fun _ hlim => by
        change ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none at hlim
        rw [hr] at hlim; cases hlim⟩
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      exact ⟨fun _ => ⟨_, rfl⟩, fun v _ => absurd hr.1 (v _)⟩

end Ipv6Valid
