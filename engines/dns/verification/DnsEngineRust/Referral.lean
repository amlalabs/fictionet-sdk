import DnsEngineRust.OptRead

/-! # Referral detection on a received reply (step 4, `classify`)

`classify`'s `missing` branch asks `referral` of the reply: NS in the
authority section, no SOA there, and AA clear (RFC 1034 section 4.3.1,
RFC 2308 section 2.2). `referral_spec`: on a message that fits
(`MessageFits`), `Message::referral` is the spec's `referral` of the
decoded message. The Rust tests AA first and then makes one pass over the
authority rows (`referral_loop_spec`, the rows' types through
`authority_row`), stopping at an SOA; its end is kept within the table,
which a decoded message never exceeds. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

/-- From authority row `k` on, the pass is false at an SOA, and otherwise
whether an NS was seen before `k` or is seen from `k` on. -/
theorem referral_loop_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    ∀ n (k : Nat) (at' end' : Usize) (ns : Bool), dm.authority.length - k = n →
      k ≤ dm.authority.length →
      at'.val = dm.answer.length + k →
      end'.val = dm.answer.length + dm.authority.length →
      message.Message.referral_loop m.records at' end' ns =
        ok (if (dm.authority.drop k).any (fun r => r.type.val == 6) then false
          else ns || (dm.authority.drop k).any fun r => r.type.val == 2) := by
  intro n
  induction n with
  | zero =>
    intro k at' end' ns hn hk hat hend
    have hk' : k = dm.authority.length := by omega
    rw [message.Message.referral_loop]
    have : ¬ at' < end' := by scalar_tac
    simp only [this, ite_false]
    subst hk'
    simp
  | succ n ih =>
    intro k at' end' ns hn hk hat hend
    have hkl : k < dm.authority.length := by omega
    have hlt : at' < end' := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨bytes, r, -, hr, hreads⟩ := authority_row h k hkl
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hr
    rw [message.Message.referral_loop]
    simp only [hlt, ite_true]
    obtain ⟨row, hrow, hrowv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec m.records at' (by simp only [Array.length]; omega))
    have hrr : row = r := by
      rw [hrowv, ← hget]
      simp only [hat]
    subst hrr
    simp only [hrow, bind_ok]
    rw [List.drop_eq_getElem_cons hkl, List.any_cons, List.any_cons]
    have hkind := hreads.2.1
    have hrest := fun ns' => ih (k + 1) a1 end' ns' (by omega) (by omega) (by simp at ha1v; omega) hend
    by_cases h6 : row.kind = 6#u16
    · have : (dm.authority[k].type.val == 6) = true := by
        rw [← hkind, h6]; rfl
      simp only [h6, ite_true, this, Bool.true_or]
    · have h6' : (dm.authority[k].type.val == 6) = false := by
        rw [← hkind]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        exact h6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h6, ite_false, h6', Bool.false_or, ha1, bind_ok]
      by_cases h2 : row.kind = 2#u16
      · have h2' : (dm.authority[k].type.val == 2) = true := by
          rw [← hkind, h2]; rfl
        simp only [h2, ite_true, h2', Bool.true_or, Bool.or_true, bind_ok]
        rw [hrest true]
        simp
      · have h2' : (dm.authority[k].type.val == 2) = false := by
          rw [← hkind]
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e
          exact h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [h2, ite_false, h2', Bool.false_or, bind_ok]
        exact hrest ns

/-- `Message::referral` is the spec's `referral` of the decoded message. -/
theorem referral_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (h : MessageFits inst m dm size) :
    message.Message.referral inst m = ok (DnsEngine.referral dm) := by
  have h' := h
  obtain ⟨bytes, hb, -, -, hd, -, hna, hns, -, -⟩ := h'
  have haa := authoritative_spec inst m hb
  rw [← decodeWith_header hd] at haa
  unfold message.Message.referral DnsEngine.referral
  rw [haa, bind_ok]
  cases hA : dm.header.aa with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, Bool.not_false, Bool.and_true]
    obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize m.answers) (y := UScalar.cast .Usize m.authorities)
        (by rw [cast_u16_usize, cast_u16_usize]; scalar_tac))
    rw [cast_u16_usize, cast_u16_usize] at hev
    simp only [he, bind_ok]
    by_cases hz : dm.authority.length = 0
    · have hnil : dm.authority = [] := List.eq_nil_of_length_eq_zero hz
      -- No authority row: the pass is empty whatever the end.
      have hstop : ∀ end' : Usize, end'.val ≤ dm.answer.length →
          message.Message.referral_loop m.records (UScalar.cast .Usize m.answers) end' false =
            ok false := by
        intro end' hle
        rw [message.Message.referral_loop]
        have : ¬ UScalar.cast .Usize m.answers < end' := by
          have := cast_u16_usize m.answers
          scalar_tac
        simp [this]
      rw [hnil]
      by_cases hgt : e > R
      · simp only [hgt, ↓reduceIte, bind_ok]
        rw [hstop R (by scalar_tac)]
        rfl
      · simp only [hgt, ↓reduceIte, bind_ok]
        rw [hstop e (by rw [hnil] at hns; simp at hns; omega)]
        rfl
    · -- The last authority row is in the table, so the end needs no cap.
      obtain ⟨-, r, -, hr, -⟩ := authority_row h (dm.authority.length - 1) (by omega)
      obtain ⟨hidx, -⟩ := List.getElem?_eq_some_iff.mp hr
      have hRlen : m.records.val.length = R.val := m.records.property
      have hle : ¬ e > R := by scalar_tac
      simp only [hle, ↓reduceIte, bind_ok]
      rw [referral_loop_spec h _ 0 (UScalar.cast .Usize m.answers) e false rfl (Nat.zero_le _)
        (by rw [cast_u16_usize]; omega) (by omega)]
      simp only [List.drop_zero, Bool.false_or]
      cases dm.authority.any (fun r => r.type.val == 6) <;> simp

end DnsEngineRust

#print axioms DnsEngineRust.referral_loop_spec
#print axioms DnsEngineRust.referral_spec
