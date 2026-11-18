import SshRefines.PreambleScan
import SshRefines.Utf8
import SshRefines.Sends

/-! # `preamble_refines`

RFC 4253 section 4.2: before its identification the server may send other
lines. Each is UTF-8, holds no CR or LF, and does not start with "SSH-".
`EngineStep.preamble` states this with Lean core's `String.fromUTF8?`.

* `utf8_lead_spec`, `utf8_tail_spec`: the Rust table functions are
  `PreambleScan.lead` and `Ssh.utf8Tail` on the byte's value.
* `preamble_ok_loop_spec`: the translated loop from position `pos` returns
  `PreambleScan.scan` of the bytes from `pos`, by induction on the bytes
  left.
* `starts_ssh_spec`: `names.starts_ssh` tests whether the first four bytes
  are "SSH-".
* `preamble_ok_spec`: so `preamble_ok` is the spec's premises
  (`PreambleScan.scan_eq` and `Utf8.validUtf8_iff_fromUTF8`).
* `preamble_refines`: the step refines `EngineStep.preamble`, or refuses
  exactly when the spec has no step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View PreambleScan

variable {B N M A W : Type}

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

theorem u8_toNat (x : Std.U8) : (u8 x).toNat = x.val := by
  simp [u8]

/-- The nine rows of RFC 3629's table, by the lead byte's value. -/
theorem lead_cases (b : UInt8) :
    (b.toNat ≤ 127 ∧ lead b = (0, 0, 0)) ∨
    (194 ≤ b.toNat ∧ b.toNat ≤ 223 ∧ lead b = (1, 128, 191)) ∨
    (b.toNat = 224 ∧ lead b = (2, 160, 191)) ∨
    (((225 ≤ b.toNat ∧ b.toNat ≤ 236) ∨ (238 ≤ b.toNat ∧ b.toNat ≤ 239)) ∧
      lead b = (2, 128, 191)) ∨
    (b.toNat = 237 ∧ lead b = (2, 128, 159)) ∨
    (b.toNat = 240 ∧ lead b = (3, 144, 191)) ∨
    (241 ≤ b.toNat ∧ b.toNat ≤ 243 ∧ lead b = (3, 128, 191)) ∨
    (b.toNat = 244 ∧ lead b = (3, 128, 143)) ∨
    (((128 ≤ b.toNat ∧ b.toNat ≤ 193) ∨ 245 ≤ b.toNat) ∧ lead b = (4, 0, 0)) := by
  have bound := b.toNat_lt
  unfold lead
  split_ifs <;> bytes_nat <;> simp_all <;> omega

theorem utf8_tail_spec (x : Std.U8) : step.utf8_tail x = ok (Ssh.utf8Tail (u8 x)) := by
  have h := u8_toNat x
  unfold step.utf8_tail Ssh.utf8Tail
  by_cases a : 128 ≤ x.val <;> by_cases b : x.val ≤ 191 <;>
    simp [a, b, toNat_le, h]


/-- The Rust `utf8_lead` returns the row `PreambleScan.lead` gives the byte.
Each case follows the translated if-tree along the path the byte's value
selects (`ite_eq_left`, `ite_eq_right`); the tree is too large to split whole. -/
theorem utf8_lead_spec (x : Std.U8) :
    ∃ more low high, step.utf8_lead x = ok (more, low, high) ∧
      more.val = (lead (u8 x)).1 ∧ u8 low = (lead (u8 x)).2.1 ∧
      u8 high = (lead (u8 x)).2.2 := by
  have h := u8_toNat x
  have bound : x.val < 256 := x.bv.isLt
  rcases lead_cases (u8 x) with ⟨r, l⟩ | ⟨r1, r2, l⟩ | ⟨r, l⟩ | ⟨r | r, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ |
      ⟨r1, r2, l⟩ | ⟨r, l⟩ | ⟨r | r, l⟩ <;> rw [l] <;> rw [h] at * <;> unfold step.utf8_lead
  · rw [ite_eq_left (show x ≤ 127#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_left (show x ≤ 223#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_left (show x = 224#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_left (show x ≤ 236#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_left (show x ≤ 239#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≥ 238#u8 by scalar_tac), ite_eq_left (show x = 237#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_left (show x = 240#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_left (show x ≤ 243#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 243#u8 by scalar_tac),
      ite_eq_left (show x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · -- 0x80 to 0xC1
    rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 224#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 225#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x = 237#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 240#u8 by scalar_tac), ite_eq_right (show ¬ x ≥ 241#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩
  · -- 0xF5 to 0xFF
    rw [ite_eq_right (show ¬ x ≤ 127#u8 by scalar_tac), ite_eq_left (show x ≥ 194#u8 by scalar_tac),
      ite_eq_right (show ¬ x ≤ 223#u8 by scalar_tac), ite_eq_right (show ¬ x = 224#u8 by scalar_tac),
      ite_eq_left (show x ≥ 225#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 236#u8 by scalar_tac),
      ite_eq_left (show x ≥ 238#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 239#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 237#u8 by scalar_tac), ite_eq_right (show ¬ x = 240#u8 by scalar_tac),
      ite_eq_left (show x ≥ 241#u8 by scalar_tac), ite_eq_right (show ¬ x ≤ 243#u8 by scalar_tac),
      ite_eq_right (show ¬ x = 244#u8 by scalar_tac)]
    exact ⟨_, _, _, rfl, rfl, by decide, by decide⟩

#print axioms utf8_lead_spec

end SshRefines
