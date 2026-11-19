import DnsEngineRust.OptRead

/-! # Referral detection on a received reply (step 4, `classify`)

`classify`'s `missing` branch asks `referral` of the reply: NS in the
authority section, no SOA there, and AA clear (RFC 1034 section 4.3.1,
RFC 2308 section 2.2). `referral_spec`: on a message that fits
(`MessageFits`), `Message::referral` is the spec's `referral` of the
decoded message, through `authority_has_spec` (the authority rows' types,
`authority_row`) and `authoritative_spec` (AA). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

/-- From authority row `k` on, the scan finds a row of TYPE `kind` iff one
of the decoded authority records from `k` on has that type. -/
theorem authority_has_loop_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size)
    (kind : U16) :
    ∀ n (k : Nat) (at' end' : Usize), dm.authority.length - k = n →
      k ≤ dm.authority.length →
      at'.val = dm.answer.length + k →
      end'.val = dm.answer.length + dm.authority.length →
      message.Message.authority_has_loop m.records kind at' end' =
        ok ((dm.authority.drop k).any fun r => r.type.val == kind.val) := by
  intro n
  induction n with
  | zero =>
    intro k at' end' hn hk hat hend
    have hk' : k = dm.authority.length := by omega
    rw [message.Message.authority_has_loop]
    have : ¬ at' < end' := by scalar_tac
    simp only [this, ite_false]
    subst hk'
    simp
  | succ n ih =>
    intro k at' end' hn hk hat hend
    have hkl : k < dm.authority.length := by omega
    have hlt : at' < end' := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨bytes, r, -, hr, hreads⟩ := authority_row h k hkl
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hr
    have hRlen := m.records.length_eq
    rw [message.Message.authority_has_loop]
    have hltR : at' < R := by scalar_tac
    simp only [hlt, hltR, ite_true]
    obtain ⟨row, hrow, hrowv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec m.records at' (by simp only [Array.length]; omega))
    have hrr : row = r := by
      rw [hrowv, ← hget]
      simp only [hat]
    subst hrr
    simp only [hrow, bind_ok]
    rw [List.drop_eq_getElem_cons hkl, List.any_cons]
    have hkind := hreads.2.1
    by_cases hk2 : row.kind = kind
    · have : (dm.authority[k].type.val == kind.val) = true := by
        rw [← hkind, hk2]; simp
      simp only [hk2, ite_true, this, Bool.true_or]
    · have : (dm.authority[k].type.val == kind.val) = false := by
        rw [← hkind]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        exact hk2 (UScalar.eq_of_val_eq e)
      simp only [hk2, ite_false, this, Bool.false_or, ha1, bind_ok]
      exact ih (k + 1) a1 end' (by omega) (by omega) (by simp at ha1v; omega) hend

/-- `authority_has kind`: some decoded authority record has TYPE `kind`. -/
theorem authority_has_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size)
    (kind : U16) :
    message.Message.authority_has inst m kind =
      ok (dm.authority.any fun r => r.type.val == kind.val) := by
  have h' := h
  obtain ⟨bytes, -, -, -, -, -, hna, hns, -, -⟩ := h'
  unfold message.Message.authority_has
  simp only [lift, bind_ok]
  obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := UScalar.cast .Usize m.answers) (y := UScalar.cast .Usize m.authorities)
      (by rw [cast_u16_usize, cast_u16_usize]; scalar_tac))
  simp only [he, bind_ok]
  rw [cast_u16_usize, cast_u16_usize] at hev
  have := authority_has_loop_spec h kind _ 0 (UScalar.cast .Usize m.answers) e rfl
    (Nat.zero_le _) (by rw [cast_u16_usize]; omega) (by omega)
  rw [this, List.drop_zero]

/-- `Message::referral` is the spec's `referral` of the decoded message. -/
theorem referral_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    message.Message.referral inst m = ok (DnsEngine.referral dm) := by
  have h' := h
  obtain ⟨bytes, hb, -, -, hd, -⟩ := h'
  have haa := authoritative_spec inst m hb
  rw [← decodeWith_header hd] at haa
  unfold message.Message.referral DnsEngine.referral
  rw [authority_has_spec h 2#u16, authority_has_spec h 6#u16]
  simp only [bind_ok]
  cases h2 : dm.authority.any (fun r => r.type.val == (2#u16).val) <;>
    cases h6 : dm.authority.any (fun r => r.type.val == (6#u16).val) <;>
    simp_all

end DnsEngineRust

#print axioms DnsEngineRust.authority_has_loop_spec
#print axioms DnsEngineRust.authority_has_spec
#print axioms DnsEngineRust.referral_spec
