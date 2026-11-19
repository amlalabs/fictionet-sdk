import DnsEngineRust.Views

/-! # A received message: the header as the decoder reads it (step 4 spike)

The engine will hold a received message as the octets the codec decoded,
behind the owned handle `B` (`message::Octets`), and positions into them.
Its view is the decoded message, so each read must be the decoder's read
of the same octets. These are the header reads: each is the field of
`Dns.decodeHeader` (RFC 1035 section 4.1.1) of the handle's octets. No law
about the codec is assumed; only that the handle hands its octets over.

`label_is_spec` is one label of `name_is`, compared without ASCII case as
`Dns.foldCase` compares (RFC 1035 section 2.3.3, `foldNat_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

/-- The octets as the spec reads them. -/
def octetsView (s : Slice U8) : Dns.Bytes := s.val.map fun b => UInt8.ofNat b.val

theorem octet_spec (bytes : Slice U8) (at' : Usize) :
    ∃ v : U8, message.octet bytes at' = ok v ∧ v.val = Dns.octet (octetsView bytes) at'.val := by
  unfold message.octet Dns.octet octetsView
  by_cases h : at'.val < bytes.length
  · have hlt : at' < Slice.len bytes := by scalar_tac
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec bytes at' (by scalar_tac))
    refine ⟨v, by simp [hlt, hv], ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    have : bytes.val[at'.val]? = some v := by
      rw [List.getElem?_eq_getElem (by scalar_tac)]
      simp [hvv]
    rw [this]
    simp
  · have hlt : ¬ at' < Slice.len bytes := by scalar_tac
    refine ⟨0#u8, by simp [hlt], ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by have : bytes.length = bytes.val.length := rfl; omega)]
    rfl

/-- Bit 1 of an octet, read the decoder's way. -/
theorem bit1 (x : U8) : (x.val >>> 1 &&& 1 = 1) ↔ x.val / 2 % 2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- TC is the decoder's `tc`. -/
theorem truncated_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) :
    message.Message.truncated inst m = ok (Dns.decodeHeader (octetsView bytes)).tc := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 2#usize
  unfold message.Message.truncated
  simp only [hb, hv, bind_ok]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U8.ShiftRight_IScalar_spec v 1#i32 (by decide) (by decide))
  simp only [hw, bind_ok, lift]
  have hand : (w &&& 1#u8).val = w.val &&& 1 := by simp
  simp only [Dns.decodeHeader]
  have h2 : Dns.octet (octetsView bytes) 2 = v.val := hvv.symm
  rw [h2]
  have hwv' : w.val = v.val >>> 1 := by simpa using hwv
  by_cases h : v.val / 2 % 2 = 1
  · have : w &&& 1#u8 = 1#u8 := by
      apply UScalar.eq_of_val_eq
      rw [hand, hwv']
      exact (bit1 v).mpr h
    simp [this, h]
  · have : w &&& 1#u8 ≠ 1#u8 := by
      intro he
      have := congrArg UScalar.val he
      rw [hand, hwv'] at this
      exact h ((bit1 v).mp this)
    simp [this, h]

/-- Bit 2 of an octet, read the decoder's way. -/
theorem bit2 (x : U8) : (x.val >>> 2 &&& 1 = 1) ↔ x.val / 4 % 2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- AA is the decoder's `aa`. -/
theorem authoritative_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) :
    message.Message.authoritative inst m = ok (Dns.decodeHeader (octetsView bytes)).aa := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 2#usize
  unfold message.Message.authoritative
  simp only [hb, hv, bind_ok]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U8.ShiftRight_IScalar_spec v 2#i32 (by decide) (by decide))
  simp only [hw, bind_ok, lift]
  have hand : (w &&& 1#u8).val = w.val &&& 1 := by simp
  simp only [Dns.decodeHeader]
  have h2 : Dns.octet (octetsView bytes) 2 = v.val := hvv.symm
  rw [h2]
  have hwv' : w.val = v.val >>> 2 := by simpa using hwv
  by_cases h : v.val / 4 % 2 = 1
  · have : w &&& 1#u8 = 1#u8 := by
      apply UScalar.eq_of_val_eq
      rw [hand, hwv']
      exact (bit2 v).mpr h
    simp [this, h]
  · have : w &&& 1#u8 ≠ 1#u8 := by
      intro he
      have := congrArg UScalar.val he
      rw [hand, hwv'] at this
      exact h ((bit2 v).mp this)
    simp [this, h]

/-- QR is the decoder's `qr`: the top bit of the third octet. -/
theorem response_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) :
    message.Message.response inst m = ok (Dns.decodeHeader (octetsView bytes)).qr := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 2#usize
  unfold message.Message.response
  simp only [hb, hv, bind_ok]
  simp only [Dns.decodeHeader]
  have h2 : Dns.octet (octetsView bytes) 2 = v.val := hvv.symm
  rw [h2]
  have hlt : v.val < 256 := by scalar_tac
  by_cases h : 128 ≤ v.val
  · have hq : v.val / 128 % 2 = 1 := by omega
    have hge : v ≥ 128#u8 := by scalar_tac
    simp [hge, hq]
  · have hq : v.val / 128 % 2 = 0 := by omega
    have hge : ¬ v ≥ 128#u8 := by scalar_tac
    simp [hge, hq]

/-- RCODE is the decoder's `rcode`: the low four bits of the fourth octet. -/
theorem rcode_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) :
    ∃ r : U8, message.Message.rcode inst m = ok r ∧
      r.val = (Dns.decodeHeader (octetsView bytes)).rcode.val := by
  obtain ⟨v, hv, hvv⟩ := octet_spec bytes 3#usize
  unfold message.Message.rcode
  simp only [hb, hv, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Dns.decodeHeader, Dns.bits, UScalar.val_and]
  rw [show Dns.octet (octetsView bytes) 3 = v.val from hvv.symm]
  exact Nat.and_two_pow_sub_one_eq_mod v.val 4

/-- The ID is the decoder's `id`, for a message of at least two octets
(a decoded message has a 12-octet header). -/
theorem id_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) (hlen : 2 ≤ bytes.length) :
    ∃ r : U16, message.Message.id inst m = ok r ∧
      r.val = (Dns.decodeHeader (octetsView bytes)).id.val := by
  obtain ⟨v0, hv0, hvv0⟩ := octet_spec bytes 0#usize
  obtain ⟨v1, hv1, hvv1⟩ := octet_spec bytes 1#usize
  unfold message.Message.id
  simp only [hb, hv0, hv1, bind_ok, lift]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 v0) 8#i32 (by decide) (by decide))
  simp only [hw, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h0 : v0.val < 256 := by scalar_tac
  have h1 : v1.val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 v0).val = v0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hc1 : (UScalar.cast .U16 v1).val = v1.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hwv' : w.val = v0.val * 256 := by
    rw [hwv, hc0]
    simp only [IScalar.toNat, Nat.shiftLeft_eq, U16.size, U16.numBits]
    simp
    omega
  rw [UScalar.val_or, hwv', hc1]
  have hor : v0.val * 256 ||| v1.val = v0.val * 256 + v1.val := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (show v1.val < 2 ^ 8 by omega) v0.val
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  rw [hor]
  simp only [Dns.decodeHeader, Dns.bits, Dns.be16, Dns.beNat, Dns.slice]
  have hb0 : (octetsView bytes).length = bytes.length := by simp [octetsView]
  obtain ⟨x0, x1, rest, hx⟩ : ∃ x0 x1 rest, octetsView bytes = x0 :: x1 :: rest := by
    match hm : octetsView bytes with
    | [] => rw [hm, List.length_nil] at hb0; omega
    | [_] => rw [hm, List.length_singleton] at hb0; omega
    | x0 :: x1 :: rest => exact ⟨x0, x1, rest, rfl⟩
  have e0 : Dns.octet (octetsView bytes) 0 = x0.toNat := by rw [hx]; rfl
  have e1 : Dns.octet (octetsView bytes) 1 = x1.toNat := by rw [hx]; rfl
  rw [hx]
  simp only [List.drop_zero, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil]
  rw [← e0, ← e1, show Dns.octet (octetsView bytes) 0 = v0.val from hvv0.symm,
    show Dns.octet (octetsView bytes) 1 = v1.val from hvv1.symm]
  omega

/-! ## Labels compared without ASCII case -/

/-- An octet value folded as `Dns.foldCase` folds it (RFC 1035 section
2.3.3). -/
def foldNat (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

theorem foldNat_eq (x : UInt8) : foldNat x.toNat = (Dns.foldCase x).toNat := by
  unfold foldNat Dns.foldCase
  by_cases h : 65 ≤ x.toNat ∧ x.toNat ≤ 90
  · simp only [h, and_self, ite_true, UInt8.toNat_add]
    have : x.toNat < 256 := x.toNat_lt
    simp only [UInt8.reduceToNat]
    omega
  · simp only [h, ite_false]

/-- The core's ASCII case fold (`fictionet_core::domain_names::fold_case`),
which the name comparison calls, is `foldNat`. -/
theorem fold_spec (b : U8) :
    ∃ v : U8, fictionet_core.domain_names.fold_case b = ok v ∧ v.val = foldNat b.val := by
  unfold fictionet_core.domain_names.fold_case foldNat
  by_cases h : 65 ≤ b.val ∧ b.val ≤ 90
  · have h1 : ¬ b < 65#u8 := by scalar_tac
    have h2 : ¬ b > 90#u8 := by scalar_tac
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (U8.add_spec (x := b) (y := 32#u8) (by scalar_tac))
    refine ⟨v, by simp [h1, h2, hv], ?_⟩
    simp only [h, and_self, ite_true]
    simpa using hvv
  · refine ⟨b, ?_, by simp [h]⟩
    by_cases h1 : b < 65#u8
    · simp [h1]
    · have h2 : b > 90#u8 := by
        have : ¬ b.val < 65 := by scalar_tac
        have : 90 < b.val := by omega
        scalar_tac
      simp [h1, h2]

/-- The engine's name octet at `i`, folded; 0 past the 255-octet wire. -/
def ourOctet (wire : List U8) (i : Nat) : Nat :=
  if i < 255 then foldNat (wire.getD i 0#u8).val else 0

/-- The received octet at `i`, folded. -/
def theirOctet (msg : Dns.Bytes) (i : Nat) : Nat := foldNat (Dns.octet msg i)

/-- The loop of `label_is`: octets `k` to `tag` of the label at `here`
equal those of the engine's name at `mine`, without ASCII case. -/
theorem label_is_loop_spec (here mine : Usize) (a : Array U8 255#usize) (bytes : Slice U8)
    (tag : U8) (hh : here.val + tag.val ≤ Usize.max) (hm : mine.val + tag.val ≤ Usize.max) :
    ∀ n (k : Usize), tag.val + 1 - k.val = n → k.val ≤ tag.val + 1 →
    message.Message.label_is_loop here a mine bytes tag k =
      ok (decide (∀ j, k.val ≤ j → j ≤ tag.val →
        theirOctet (octetsView bytes) (here.val + j) = ourOctet a.val (mine.val + j))) := by
  have hcast : (UScalar.cast .Usize tag).val = tag.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := tag.hBounds; simp [UScalarTy.numBits] at *; scalar_tac)
  intro n
  induction n with
  | zero =>
    intro k hn hk
    rw [message.Message.label_is_loop]
    have hnot : ¬ k ≤ UScalar.cast .Usize tag := by scalar_tac
    simp only [lift, bind_ok, hnot, ite_false]
    congr 1
    symm
    simp only [decide_eq_true_eq]
    intro j h1 h2
    omega
  | succ n ih =>
    intro k hn hk
    rw [message.Message.label_is_loop]
    have hle : k ≤ UScalar.cast .Usize tag := by scalar_tac
    simp only [lift, bind_ok, hle, ite_true]
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := here) (y := k) (by scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := octet_spec bytes i1
    obtain ⟨th, hth, hthv⟩ := fold_spec i2
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := mine) (y := k) (by scalar_tac))
    simp only [hi1, hi2, hth, hi3, bind_ok]
    -- The engine's octet.
    obtain ⟨ou, hou, houv⟩ : ∃ ou : U8, (if i3 < 255#usize then do
        let i4 ← Array.index_usize a i3
        fictionet_core.domain_names.fold_case i4 else ok 0#u8) = ok ou ∧ ou.val = ourOctet a.val (mine.val + k.val) := by
      by_cases h3 : i3 < 255#usize
      · have h3' : i3.val < 255 := by scalar_tac
        obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
          (Array.index_usize_spec a i3 (by simp; exact h3'))
        obtain ⟨ou, hou, houv⟩ := fold_spec i4
        refine ⟨ou, by simp [h3, hi4, hou], ?_⟩
        rw [houv, hi4v, ourOctet, ← hi3v]; simp only [h3', ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact h3')]
        rfl
      · have h3' : ¬ i3.val < 255 := by scalar_tac
        refine ⟨0#u8, by simp [h3], ?_⟩
        rw [ourOctet, ← hi3v]; simp only [h3', ↓reduceIte]
        rfl
    simp only [hou, bind_ok]
    have hthe : th.val = theirOctet (octetsView bytes) (here.val + k.val) := by
      rw [hthv, hi2v, hi1v]; rfl
    by_cases heq : th = ou
    · obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp only [heq, bne_self_eq_false, Bool.false_eq_true, ite_false, hk1, bind_ok]
      rw [ih k1 (by simp at hk1v; omega) (by simp at hk1v; omega)]
      congr 1
      simp only [decide_eq_decide]
      have hkk : theirOctet (octetsView bytes) (here.val + k.val) =
          ourOctet a.val (mine.val + k.val) := by
        rw [← hthe, ← houv, heq]
      simp at hk1v
      constructor
      · intro hall j h1 h2
        by_cases hj : j = k.val
        · subst hj; exact hkk
        · exact hall j (by omega) h2
      · intro hall j h1 h2
        exact hall j (by omega) h2
    · have hne : (th != ou) = true := by simpa using heq
      simp only [hne, ite_true]
      congr 1
      symm
      simp only [decide_eq_false_iff_not, not_forall]
      refine ⟨k.val, le_refl _, by omega, ?_⟩
      intro hall
      apply heq
      apply UScalar.eq_of_val_eq
      rw [hthe, houv, hall]

/-- `label_is`: the label at `here` is the label at `mine` of the engine's
name: `mine` is inside the name, the length octets are equal, and every
octet of the label is equal without ASCII case. -/
theorem label_is_spec {B : Type} {R : Usize} (inst : message.Octets B) (m : message.Message B R)
    {bytes : Slice U8} (hb : inst.octets m.octets = ok bytes) (here mine : Usize) (nm : names.Name)
    (hh : here.val + 255 ≤ Usize.max) (hm : mine.val + 255 ≤ Usize.max) :
    ∃ b, message.Message.label_is inst m here nm mine = ok b ∧
      (b = true ↔ mine.val < nm.len.val ∧
        (nm.wire.val.getD mine.val 0#u8).val = Dns.octet (octetsView bytes) here.val ∧
        ∀ j, 1 ≤ j → j ≤ Dns.octet (octetsView bytes) here.val →
          theirOctet (octetsView bytes) (here.val + j) = ourOctet nm.wire.val (mine.val + j)) := by
  unfold message.Message.label_is
  simp only [hb, bind_ok, lift]
  have hlen : (UScalar.cast .Usize nm.len).val = nm.len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := nm.len.hBounds; simp [UScalarTy.numBits] at *; scalar_tac)
  by_cases hin : mine ≥ UScalar.cast .Usize nm.len
  · simp only [hin, ite_true]
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    exfalso
    scalar_tac
  · simp only [hin, ite_false]
    have hlt : mine.val < nm.len.val := by scalar_tac
    have hl255 : mine.val < 255 := by have := nm.len.hBounds; scalar_tac
    obtain ⟨tag, htag, htagv⟩ := octet_spec bytes here
    obtain ⟨w, hw, hwv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec nm.wire mine (by simp; exact hl255))
    simp only [htag, hw, bind_ok]
    have hwd : nm.wire.val.getD mine.val 0#u8 = w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hl255), hwv]
      rfl
    by_cases heq : w = tag
    · have hne : (w != tag) = false := by simp [heq]
      simp only [hne, Bool.false_eq_true, ite_false]
      have htb : tag.val ≤ 255 := by scalar_tac
      rw [label_is_loop_spec here mine nm.wire bytes tag (by omega) (by omega) _ 1#usize rfl
        (by simp)]
      refine ⟨_, rfl, ?_⟩
      rw [decide_eq_true_iff, hwd, heq, ← htagv]
      constructor
      · intro hall
        exact ⟨hlt, rfl, fun j h1 h2 => hall j (by simpa using h1) h2⟩
      · intro ⟨_, _, hall⟩ j h1 h2
        exact hall j (by simpa using h1) h2
    · have hne : (w != tag) = true := by simpa using heq
      simp only [hne, ite_true]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hv
      exfalso
      apply heq
      apply UScalar.eq_of_val_eq
      rw [← hwd, hv, htagv]

end DnsEngineRust

#print axioms DnsEngineRust.octet_spec
#print axioms DnsEngineRust.truncated_spec
#print axioms DnsEngineRust.authoritative_spec
#print axioms DnsEngineRust.response_spec
#print axioms DnsEngineRust.rcode_spec
#print axioms DnsEngineRust.id_spec
#print axioms DnsEngineRust.foldNat_eq
#print axioms DnsEngineRust.fold_spec
#print axioms DnsEngineRust.label_is_loop_spec
#print axioms DnsEngineRust.label_is_spec
