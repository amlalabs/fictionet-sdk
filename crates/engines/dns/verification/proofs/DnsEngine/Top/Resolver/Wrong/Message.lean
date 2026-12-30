import DnsEngine.Lemmas.Resolver.Read
import DnsEngine.Top.Loaded.Example

/-! # Replies for the wrong resolvers -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- A reply with this ID and no records. -/
def reply (id : Fin (2 ^ 16)) (tc : Bool) (rcode : Fin 16) (question : List Dns.Question) :
    Dns.Message where
  header := { id, qr := true, opcode := 0, aa := false, tc, rd := false, ra := false, z := 0, rcode }
  question
  answer := []
  authority := []
  additional := []

/-- The engine reads it. -/
theorem reads {id : Fin (2 ^ 16)} {tc : Bool} {rcode : Fin 16} {question : List Dns.Question}
    (decodes : Dns.decodeLenient ((Dns.Encode.message (reply id tc rcode question)).take 512) =
      .ok (reply id tc rcode question)) :
    ∃ octets msg, octets.val.length ≤ 512 ∧ ReadFrom octets msg (reply id tc rcode question) := by
  let octets := DnsLoaded.Example.octets (Dns.Encode.message (reply id tc rcode question))
  have short : octets.val.length ≤ 512 := by simp [octets, DnsLoaded.Example.octets]
  have decodes : Dns.decodeLenient (DnsResponderRun.wireOf octets.val) = _ :=
    DnsLoaded.Example.wireOf_octets _ ▸ decodes
  obtain ⟨answer, left, run, is_⟩ := read_meets octets (Slice.new _)
  match answer, is_ with
  | .Ok msg, _ => exact ⟨octets, msg, short, ⟨_, _, run⟩, decodes⟩
  | .Err .Malformed, .inl long => omega
  | .Err .Malformed, .inr ⟨_, fails⟩ => cases decodes.symm.trans fails
  | .Err (.Records _), ⟨_, _, decoded, few⟩ =>
    cases Except.ok.inj (decodes.symm.trans decoded)
    simp [reply] at few

end DnsResolver.Wrong
