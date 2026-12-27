import DhcpEngine.Effect.Server.Config.NoNul
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::boot_sound`, the one place proofs read it

`boot_sound config`: 'sname' fits its 64-octet field and 'file' its
128-octet field, each with its NUL, and neither holds a NUL (`no_nul`).

Form: a check answering a `Bool`. `boot_sound_true` is the iff for `true`
(`BootRun`); every other run answers `false`. `boot_sound_facts` reads a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `boot_sound` checks. -/
structure BootRun (c : server.config.Config) : Prop where
  nameShort : c.server_name.val.length ≤ 63
  fileShort : c.boot_file.val.length ≤ 127
  nameText : server.config.no_nul c.server_name = ok true
  fileText : server.config.no_nul c.boot_file = ok true

/-- The effect lemma of `config::boot_sound`. -/
theorem boot_sound_true (c : server.config.Config) :
    server.config.boot_sound c = ok true ↔ BootRun c := by
  unfold server.config.boot_sound
  have h63 : Slice.len c.server_name > 63#usize ↔ 63 < c.server_name.val.length := by
    show 63 < (Slice.len c.server_name).val ↔ _
    simp only [Slice.len_val, Slice.length]
  have h127 : Slice.len c.boot_file > 127#usize ↔ 127 < c.boot_file.val.length := by
    show 127 < (Slice.len c.boot_file).val ↔ _
    simp only [Slice.len_val, Slice.length]
  simp only [ite_false_true, guard_true, h63, h127, not_lt]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact { nameShort := h1, fileShort := h2, nameText := h3, fileText := h4 }
  · intro r
    exact ⟨r.nameShort, r.fileShort, r.nameText, r.fileText⟩

/-- 'sname' and 'file' as `boot_sound` accepts them: short enough, no NUL. -/
theorem boot_sound_facts {c : server.config.Config} (h : server.config.boot_sound c = ok true) :
    (c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8) ∧
    (c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8) := by
  have r := (boot_sound_true c).1 h
  exact ⟨⟨r.nameShort, no_nul_true r.nameText⟩, ⟨r.fileShort, no_nul_true r.fileText⟩⟩

end DhcpServerEffect
