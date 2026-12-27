import SshProofs.Lemmas.RfcMessages
import SshProofs.Top.RfcCheck

/-! # Witness and mutant for the transport message theorem

The payload `SSH_MSG_NEWKEYS` (21) and a `Message::parse` that refuses
every payload: the RFC spec reads that payload as a message that follows
the sender rules, so `RecvAllowed` lets no receiver refuse it, and
`message_parse_rfc` is false of the broken parser. `ProtoSshAcceptance.lean` hands
both to `#rfc_acceptance`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshRfcMessagesCheck

open SshRfcCheck

theorem message_witness : ∃ (_ : Slice U8), True := ⟨sl [21#u8], trivial⟩

/-- A parser that refuses every payload. -/
def parseNever (_ : Slice U8) : Result (core.result.Result (ssh.Message × Usize) ssh.Error) :=
  ok (.Err .Room)

theorem newkeys_payload : (sl [21#u8]).val.map (fun b => UInt8.ofBitVec b.bv) = [21] := by
  simp [sl_val]

/-- Any statement that makes the refusal of every payload claim
`RecvAllowed`'s refusal is false of `parseNever`. -/
theorem never_refutes
    (Post : Slice U8 → core.result.Result (ssh.Message × Usize) ssh.Error → Prop)
    (hP : ∀ s, Post s (.Err .Room) → s.length ≤ 32768 → ∀ ctx,
      (∃ e, Ssh.RecvAllowed ctx (s.val.map (fun b => UInt8.ofBitVec b.bv)) (.reject e)) ∨
      (∃ M, Ssh.RecvAllowed ctx (s.val.map (fun b => UInt8.ofBitVec b.bv)) (.rejectContent M)))
    (claim : ∀ s, parseNever s ⦃ r => Post s r ⦄) : False := by
  have h := claim (sl [21#u8])
  simp only [parseNever, WP.spec_ok] at h
  have h2 := hP _ h (by simp) ⟨none, .other, none⟩
  rw [newkeys_payload] at h2
  rcases h2 with ⟨e, he⟩ | ⟨M, hM, hnv⟩
  · simp only [Ssh.RecvAllowed] at he
    rw [SshDecodeFacts.dec_newkeys] at he
    cases he
  · rw [SshDecodeFacts.dec_newkeys] at hM
    cases hM
    exact hnv trivial

/-! ## The mpint check -/

theorem mpint_witness : ∃ (_ : Slice U8), True := ⟨sl [], trivial⟩

/-- A check that accepts every string. -/
def mpintAlways (_ : Slice U8) : Result (core.result.Result Unit ssh.Error) := ok (.Ok ())

/-- The string 00 has a needless leading zero: RFC 4251 section 5, "The
value zero MUST be stored as a string with zero bytes of data". -/
theorem mpint_refuted (P : Slice U8 → core.result.Result Unit ssh.Error → Prop)
    (hP : ∀ s, P s (.Ok ()) → ((.Ok () : core.result.Result Unit ssh.Error) = .Ok () ↔
      ∃ v, Ssh.MpintRep v (s.val.map (fun b => UInt8.ofBitVec b.bv))))
    (claim : ∀ s, mpintAlways s ⦃ r => P s r ⦄) : False := by
  have h := claim (sl [0#u8])
  simp only [mpintAlways, WP.spec_ok] at h
  obtain ⟨v, hv, -⟩ := (hP _ h).mp rfl
  have : (sl [0#u8]).val.map (fun b => UInt8.ofBitVec b.bv) = [0] := by simp [sl_val]
  rw [this] at hv
  exact absurd hv (by decide)

end SshRfcMessagesCheck
