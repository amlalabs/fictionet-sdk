import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Top.Loaded.Broken
import DnsEngine.Top.Loaded.WrongErrors

/-! # A server that fails for a message that does not decode

The message is a header alone, which says that one question follows. The server fails, though it is the client's message that is wrong. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongBroken

open Example WrongErrors

/-- The header of the query. -/
def header : Dns.Bytes := (Dns.Encode.message question).take 12

theorem header_broken : ∃ why, Dns.decodeLenient (wireOf (octets header).val) = .error why := by
  have broken : (Dns.decodeLenient (wireOf (octets header).val)).toOption = none := by rw [wireOf_octets]; decide +kernel
  cases read : Dns.decodeLenient (wireOf (octets header).val) with
  | error => exact ⟨_, rfl⟩
  | ok => simp [read, Except.toOption] at broken

theorem failing_refuted : ¬ SaysWhatIsWrong (server 2) := fun tells => by
  obtain ⟨_, broken⟩ := header_broken
  obtain ⟨_, reply, -, told⟩ := tells (loaded 2) (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl broken
  have sent : wireOf ((octets (Dns.Encode.message (empty 2))).val.take (octets (Dns.Encode.message (empty 2))).len.val) =
      Dns.Encode.message (empty 2) := by decide +kernel
  obtain ⟨⟨_, read, same⟩, -⟩ := sent ▸ told.encodes
  obtain rfl := Except.ok.inj (((by decide +kernel : Dns.decode (Dns.Encode.message (empty 2)) = .ok (empty 2))).symm.trans read)
  have opcode : Dns.Run.receivedOpcode (wireOf (octets header).val) = 0 := by rw [wireOf_octets]; decide +kernel
  obtain ⟨-, -, -, -, -, -, -, isFormErr, -⟩ := told.error.1 (by rw [opcode]; rfl)
  rw [← DnsResponderWrites.canon_rcode, ← same, DnsResponderWrites.canon_rcode] at isFormErr
  exact absurd isFormErr (by decide)

end DnsLoaded.WrongBroken
