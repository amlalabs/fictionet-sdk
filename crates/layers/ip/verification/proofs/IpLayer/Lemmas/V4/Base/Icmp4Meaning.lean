import IpLayer.Lemmas.V4.Base.Icmp4Cases
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.Accept4

/-! # IP layer proofs: ICMPv4 message meaning

This file: `errorQuote4_icmp4Message_ne`, `delivered4_some`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v4.message_of` and `v4.quoted` -/

theorem errorQuote4_icmp4Message_ne (m : Bytes)
    (h3 : byteAt m 0 ≠ 3) (h11 : byteAt m 0 ≠ 11) (h12 : byteAt m 0 ≠ 12) :
    errorQuote4 (icmp4Message m) = none := by
  unfold icmp4Message errorQuote4
  generalize byteAt m 0 = t at h3 h11 h12 ⊢
  match t with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | _ + 17 => rfl
  | 3 => exact absurd rfl h3
  | 11 => exact absurd rfl h11
  | 12 => exact absurd rfl h12

/-- A delivered IPv4 quote names its quoted protocol. -/
theorem delivered4_some {q : Bytes} {pr : Nat} (h : deliveredQuotedProtocol4 q = some pr) :
    quotedProtocol q = some pr := by
  unfold deliveredQuotedProtocol4 at h
  cases hq : quotedProtocol q with
  | none => rw [hq] at h; cases h
  | some p =>
    rw [hq] at h
    by_cases he : quotedTransportEligible q p (v4HeaderLen q) = true
    · simp [Option.filter, he] at h; rw [h]
    · simp [Option.filter, he] at h

end IpLayerV4
