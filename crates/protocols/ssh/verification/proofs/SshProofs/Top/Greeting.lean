import SshProofs.Top.Rfc
import SshProofs.Top.RfcCheck

/-! # The identification line as a greeting

`ident.ident_line` (`crates/protocols/ssh/src/ident.rs`) against the greeting
rules of the RFC spec (`rfc/ssh`, RFC 4253 section 4.2): the line it
writes is a greeting either side may send, a client's
(`ClientGreetingSendValid`) and a server's with no lines before it
(`ServerGreetingSendValid`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshGreeting

/-- The identification line writer against RFC 4253 section 4.2: the line
`ident_line` writes is a greeting both a client and a server may send
(`GreetingSendValid`), and it writes one for every identification that
follows the sender rules when `out` has room for the longest line. -/
theorem greeting_rfc (proto software : Slice U8) (comments : Option (Slice U8))
    (out : Slice U8) :
    ident.ident_line proto software comments out ⦃ r out' =>
      (∀ n, r = some n → ∀ side,
        Ssh.GreetingSendValid side ⟨proto.val.map (fun b => UInt8.ofBitVec b.bv),
          software.val.map (fun b => UInt8.ofBitVec b.bv),
          comments.map (fun t => t.val.map (fun b => UInt8.ofBitVec b.bv))⟩
          ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).take n.val)) ∧
      (Ssh.Ident.SendValid ⟨proto.val.map (fun b => UInt8.ofBitVec b.bv),
          software.val.map (fun b => UInt8.ofBitVec b.bv),
          comments.map (fun t => t.val.map (fun b => UInt8.ofBitVec b.bv))⟩ →
        255 ≤ out.length → r.isSome = true) ⦄ := by
  apply WP.spec_mono (SshRfc.ident_line_rfc proto software comments out)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨-, hok, hsome⟩ := h
  refine ⟨fun n hn side => ?_, hsome⟩
  obtain ⟨hv, hw⟩ := hok n hn
  cases side with
  | client => exact ⟨hv, hw⟩
  | server => exact ⟨[], Or.inl ⟨hv, by simp, by simpa using hw⟩⟩

theorem greeting_witness :
    ∃ (_ _ : Slice U8) (_ : Option (Slice U8)) (_ : Slice U8), True := by
  refine ⟨SshRfcCheck.sl [], SshRfcCheck.sl [], ?_⟩
  exact ⟨none, SshRfcCheck.sl [], trivial⟩

/-- A writer that claims a line of no octets. -/
def lineEmpty (_ _ : Slice U8) (_ : Option (Slice U8)) (out : Slice U8) :
    Result (Option Usize × Slice U8) :=
  ok (some 0#usize, out)

/-- Any statement that makes the line written a client's greeting is false
of `lineEmpty`: a greeting starts with "SSH-". -/
theorem empty_refuted
    (P : Slice U8 → Slice U8 → Option (Slice U8) → Slice U8 → Option Usize → Slice U8 → Prop)
    (hP : ∀ p s c o, P p s c o (some 0#usize) o →
      ∃ i, Ssh.GreetingSendValid .client i ((o.val.map (fun b => UInt8.ofBitVec b.bv)).take 0))
    (claim : ∀ p s c o, lineEmpty p s c o ⦃ r o' => P p s c o r o' ⦄) : False := by
  have h := claim (SshRfcCheck.sl []) (SshRfcCheck.sl []) none (SshRfcCheck.sl [])
  simp only [lineEmpty, WP.spec_ok, WP.uncurry'_pair] at h
  obtain ⟨i, -, hw⟩ := hP _ _ _ _ h
  have := congrArg List.length hw
  simp [Ssh.identLine, Ssh.identBody, Ssh.nm] at this

end SshGreeting
