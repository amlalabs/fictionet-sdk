import DnsEngineRust.Message

/-! # A received name compared with the engine's name (step 4)

`name_is` walks a name field of the received octets (RFC 1035 section
4.1.4): a length octet of 192 or more is a pointer to
`(tag & 63) * 256 + next octet`, any other is a label of that many octets,
and the zero octet ends the name. Each label is compared with the engine's
name without ASCII case (RFC 1035 section 2.3.3, `label_is_spec`).

`walk` is that walk in Lean, with the same fuel, and `name_is_spec` says
the translation computes it. The message is at most 65,535 octets (RFC 1035
section 4.2.2's two-octet length), so no position overflows. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

open Classical in
/-- One label of the engine's name matches the label at `here`: the
condition of `label_is_spec`. -/
def LabelMatch (msg : Dns.Bytes) (wire : List U8) (len here mine : Nat) : Prop :=
  mine < len ∧ (wire.getD mine 0#u8).val = Dns.octet msg here ∧
    ∀ j, 1 ≤ j → j ≤ Dns.octet msg here →
      theirOctet msg (here + j) = ourOctet wire (mine + j)

open Classical in
/-- The walk of `name_is`, with fuel: the received name from `here`
matches the engine's name from `mine`. -/
noncomputable def walk (msg : Dns.Bytes) (wire : List U8) (len : Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, here, mine =>
    if 192 ≤ Dns.octet msg here then
      walk msg wire len fuel ((Dns.octet msg here % 64) * 256 + Dns.octet msg (here + 1)) mine
    else if LabelMatch msg wire len here mine then
      if Dns.octet msg here = 0 then true
      else walk msg wire len fuel (here + Dns.octet msg here + 1) (mine + Dns.octet msg here + 1)
    else false

theorem octet_lt (msg : Dns.Bytes) (i : Nat) : Dns.octet msg i < 256 := by
  unfold Dns.octet
  exact UInt8.toNat_lt _

/-- A nonzero octet is inside the message. -/
theorem lt_of_octet_ne {msg : Dns.Bytes} {i : Nat} (h : Dns.octet msg i ≠ 0) : i < msg.length := by
  by_contra hc
  apply h
  unfold Dns.octet
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem octetsView_length (bytes : Slice U8) : (octetsView bytes).length = bytes.length := by
  simp [octetsView]

/-- The pointer target the Rust computes is the decoder's
`(b - 192) * 256 + next`. -/
theorem pointer_val (tag next : U8) (htag : 192 ≤ tag.val) :
    (((UScalar.cast .Usize (tag &&& 63#u8)).val <<< 8) % Usize.size |||
      (UScalar.cast .Usize next).val) = (tag.val % 64) * 256 + next.val ∧
    (tag.val % 64) * 256 + next.val = (tag.val - 192) * 256 + next.val := by
  have ht : tag.val < 256 := by scalar_tac
  have hn : next.val < 256 := by scalar_tac
  have hand : (tag &&& 63#u8).val = tag.val % 64 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod tag.val 6
  have hc1 : (UScalar.cast .Usize (tag &&& 63#u8)).val = tag.val % 64 := by
    rw [UScalar.cast_val_eq, hand]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  have hc2 : (UScalar.cast .Usize next).val = next.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
  rw [hc1, hc2, Nat.shiftLeft_eq]
  have hsz : (tag.val % 64) * 2 ^ 8 < Usize.size := by
    have : tag.val % 64 < 64 := Nat.mod_lt _ (by decide)
    have : 2 ^ 16 ≤ Usize.size := by scalar_tac
    omega
  rw [Nat.mod_eq_of_lt hsz]
  refine ⟨?_, by omega⟩
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show next.val < 2 ^ 8 by omega) (tag.val % 64)
  rw [Nat.shiftLeft_eq] at this
  simpa using this.symm

/-- `name_is`'s loop computes `walk`, from any position at most 16,384
octets past the end of a message of at most 65,535 octets. -/
theorem name_is_loop_spec {B : Type} {R : Usize} (inst : message.Octets B) (t : B)
    (qa qe : U16) (rows : Array message.Record R) (na ns nr : U16) (nm : names.Name)
    {bytes : Slice U8} (hb : inst.octets t = ok bytes) (hlen : bytes.length < 2 ^ 16) :
    ∀ n (fuel here mine : Usize), fuel.val = n → here.val ≤ bytes.length + 2 ^ 14 →
      mine.val ≤ 512 →
      message.Message.name_is_loop inst t qa qe rows na ns nr nm bytes here mine fuel =
        ok (walk (octetsView bytes) nm.wire.val nm.len.val n here.val mine.val) := by
  have hmax : 2 ^ 17 + 1024 ≤ Usize.max := by scalar_tac
  intro n
  induction n with
  | zero =>
    intro fuel here mine hf hh hm
    rw [message.Message.name_is_loop]
    have : ¬ fuel > 0#usize := by scalar_tac
    simp only [this, ite_false, walk]
  | succ n ih =>
    intro fuel here mine hf hh hm
    rw [message.Message.name_is_loop]
    have hpos : fuel > 0#usize := by scalar_tac
    simp only [hpos, ite_true]
    obtain ⟨f1, hf1, hf1v⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := fuel) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨tag, htag, htagv⟩ := octet_spec bytes here
    simp only [hf1, htag, bind_ok]
    have hf1n : f1.val = n := by simp at hf1v; omega
    rw [walk]
    by_cases hp : tag ≥ 192#u8
    · have hp' : 192 ≤ Dns.octet (octetsView bytes) here.val := by rw [← htagv]; scalar_tac
      simp only [hp, ite_true, hp', lift, bind_ok]
      obtain ⟨i6, hi6, hi6v, -⟩ := TableProofs.ok_of_spec
        (Usize.ShiftLeft_IScalar_spec (UScalar.cast .Usize (tag &&& 63#u8)) 8#i32 (by decide)
          (by rcases System.Platform.numBits_eq with h | h <;> simp [h]))
      obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := here) (y := 1#usize) (by scalar_tac))
      obtain ⟨nx, hnx, hnxv⟩ := octet_spec bytes i7
      simp only [hi6, hi7, hnx, bind_ok]
      obtain ⟨hpv, -⟩ := pointer_val tag nx (by scalar_tac)
      have hto : (i6 ||| UScalar.cast .Usize nx).val =
          Dns.octet (octetsView bytes) here.val % 64 * 256 +
            Dns.octet (octetsView bytes) (here.val + 1) := by
        rw [UScalar.val_or, hi6v]
        simp only [IScalar.toNat, Usize.size] at hpv ⊢
        rw [show (8#i32).val.toNat = 8 from rfl]
        rw [hpv, ← htagv, hnxv, hi7v]
        simp
      rw [ih f1 _ mine hf1n (by
        rw [hto]
        have := octet_lt (octetsView bytes) (here.val + 1)
        have : Dns.octet (octetsView bytes) here.val % 64 < 64 := Nat.mod_lt _ (by decide)
        omega) hm, hto]
    · have hp' : ¬ 192 ≤ Dns.octet (octetsView bytes) here.val := by rw [← htagv]; scalar_tac
      simp only [hp, ite_false, hp']
      obtain ⟨b, hbq, hbiff⟩ := label_is_spec inst
        { octets := t, question_at := qa, question_end := qe, records := rows, answers := na, authorities := ns,
          additionals := nr } hb here mine nm (by scalar_tac) (by scalar_tac)
      simp only [hbq, bind_ok]
      by_cases hmatch : LabelMatch (octetsView bytes) nm.wire.val nm.len.val here.val mine.val
      · have hbt : b = true := hbiff.mpr hmatch
        simp only [hbt, ite_true, hmatch]
        by_cases h0 : tag = 0#u8
        · have h0' : Dns.octet (octetsView bytes) here.val = 0 := by rw [← htagv, h0]; rfl
          simp [h0, h0']
        · have h0' : ¬ Dns.octet (octetsView bytes) here.val = 0 := by
            rw [← htagv]; intro h; apply h0; scalar_tac
          simp only [h0, ite_false, h0', lift, bind_ok]
          have hcast : (UScalar.cast .Usize tag).val = tag.val := by
            rw [UScalar.cast_val_eq]
            exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; scalar_tac)
          have hin : here.val < bytes.length := by
            have := lt_of_octet_ne h0'
            rwa [octetsView_length] at this
          have hmine : mine.val < 255 := by
            have := hmatch.1
            have := nm.len.hBounds
            scalar_tac
          obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
          obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := here) (y := i5) (by scalar_tac))
          obtain ⟨m1, hm1, hm1v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := mine) (y := i5) (by scalar_tac))
          simp only [hi5, hh1, hm1, bind_ok]
          have hlt : tag.val < 192 := by scalar_tac
          rw [ih f1 h1 m1 hf1n (by simp at hi5v; scalar_tac) (by simp at hi5v; scalar_tac)]
          congr 2
          · simp at hi5v; rw [hh1v, hi5v, htagv]; omega
          · simp at hi5v; rw [hm1v, hi5v, htagv]; omega
      · have hbf : b = false := by
          cases b
          · rfl
          · exact absurd (hbiff.mp rfl) hmatch
        simp [hbf, hmatch]

/-- `name_is`: the walk from `at` with the message length as fuel. -/
theorem name_is_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) (hlen : bytes.length < 2 ^ 16)
    (at' : Usize) (hat : at'.val ≤ bytes.length + 2 ^ 14) (nm : names.Name) :
    message.Message.name_is inst m at' nm =
      ok (walk (octetsView bytes) nm.wire.val nm.len.val bytes.length at'.val 0) := by
  unfold message.Message.name_is
  simp only [hb, bind_ok]
  exact name_is_loop_spec inst m.octets m.question_at m.question_end m.records m.answers m.authorities
    m.additionals nm hb hlen _ (Slice.len bytes) at' 0#usize (by simp) hat (by simp)

end DnsEngineRust

#print axioms DnsEngineRust.pointer_val
#print axioms DnsEngineRust.name_is_loop_spec
#print axioms DnsEngineRust.name_is_spec
