import Ipv6Walk
import Ip.Facts.Receive6

/-! # Which IPv6 packets the decoder must refuse and must accept

`ipv6::decode` refuses every packet that breaks a rule a node must reject
for (`Ipv6MustReject`) and accepts every packet that breaks no rule
(`Ipv6Valid`) under the receiver's option limits (`Ipv6OptionLimited`),
for the node it is written for (`Ipv6Walk.C`).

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
accepts every packet that breaks no rule (`Ipv6Valid`) and is under the
receiver's option limits (`Ipv6OptionLimited`: at most eight options other
than padding in a header, runs of at most seven octets of padding, PadN data
zero, Linux's `ip6_parse_tlv`). A packet that breaks only a rule a node may
reject for (a first fragment without the whole header chain, RFC 7112 5) it
may refuse. -/
theorem ipv6_datagram_decode (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      (Ipv6MustReject ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) →
        ∃ e, r = .Err e) ∧
      (Ipv6Valid ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (wire p.val) →
        (∀ q, ¬ Ipv6Walk.Ipv6OptionLimited ⟨fun _ => false, fun _ => true, fun _ => 0⟩ (fun _ => 8) (wire p.val) q) →
        ∃ k, r = .Ok k) ⦄ := by
  apply WP.spec_mono (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper
    Ipv6Walk.receiver_most p)
  intro r hr
  cases r with
  | Ok k =>
    obtain ⟨hres, h40, hfit, v6, -, -, -, hearly⟩ := hr
    exact ⟨fun m => absurd m (not_mustReject h40 hfit v6 hres hearly), fun _ _ => ⟨k, rfl⟩⟩
  | Err e =>
    refine ⟨fun _ => ⟨e, rfl⟩, fun v nl => ?_⟩
    simp only at hr
    cases e with
    | OptionLimit q =>
      have h8 : (8#usize : Usize).val = 8 := rfl
      simp only [Ipv6Walk.Refusal6, h8] at hr
      exact absurd hr (nl _)
    | _ =>
      simp only [Ipv6Walk.Refusal6] at hr
      exact absurd hr (v _)

end Ipv6Valid
