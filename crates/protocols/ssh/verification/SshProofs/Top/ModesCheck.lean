import SshProofs.Lemmas.Modes
import SshProofs.Top.RfcCheck

/-! # Witness and mutant for the terminal modes theorem

No octets at all, and a `check_modes` that accepts every string as modes
ending at offset 0: `decodeModes` finds no stop in no octets, so
`check_modes_rfc` is false of the broken check. `ProtoSshAcceptance.lean` hands
both to `#rfc_acceptance`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshModesCheck

open SshRfcCheck

theorem modes_witness : ∃ (_ : Slice U8), True := ⟨sl [], trivial⟩

/-- A check that accepts every string as modes that end at once. -/
def modesAlways (_ : Slice U8) : Result (core.result.Result Usize ssh.Error) := ok (.Ok 0#usize)

/-- Any statement that makes an accepted string one `decodeModes` reads is
false of `modesAlways`: no octets hold no stop. -/
theorem modes_refuted (P : Slice U8 → core.result.Result Usize ssh.Error → Prop)
    (hP : ∀ s, P s (.Ok 0#usize) →
      ∃ x, Ssh.decodeModes (s.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok x)
    (claim : ∀ s, modesAlways s ⦃ r => P s r ⦄) : False := by
  have h := claim (sl [])
  simp only [modesAlways, WP.spec_ok] at h
  obtain ⟨x, hx⟩ := hP _ h
  have : (sl []).val.map (fun b => UInt8.ofBitVec b.bv) = [] := by simp [sl_val]
  rw [this] at hx
  simp [Ssh.decodeModes] at hx

end SshModesCheck
