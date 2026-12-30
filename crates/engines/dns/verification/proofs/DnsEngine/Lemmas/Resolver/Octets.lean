import DnsEngine.Effect.Message.Be16
import DnsEngine.Lemmas.Responder.Decode
import DnsEngine.Record.Notation

/-! # The octets of a message, as the spec reads them -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

theorem octet_reads (octets : Slice U8) (at_ : Usize) :
    ∃ o, message.octet octets at_ = ok o ∧ o.val = Dns.octet wire(octets.val) at_.val := by
  refine ⟨_, DnsEffect.Message.octet_eq octets at_, ?_⟩
  simp only [Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases octets.val[at_.val]? <;> rfl

theorem be16_reads {octets : Slice U8} {at_ : Usize} (inside : at_.val + 2 ≤ octets.val.length) :
    ∃ v, message.be16 octets at_ = ok v ∧ v.val = Dns.be16 wire(octets.val) at_.val := by
  have spec := DnsResponderOverflow.be16_octets octets.val at_.val inside
  have hi := octets.val[at_.val].hBounds
  have lo := octets.val[at_.val + 1].hBounds
  simp only [UScalarTy.numBits] at hi lo
  refine ⟨UScalar.ofNatCore (Dns.be16 wire(octets.val) at_.val) (by simp; omega), ?_,
    UScalar.ofNatCore_val_eq _⟩
  refine (DnsEffect.Message.be16_effect ..).2 ⟨by scalar_tac, ?_⟩
  rw [UScalar.ofNatCore_val_eq, spec, List.getElem?_eq_getElem, List.getElem?_eq_getElem]
  rfl

end DnsResolver
