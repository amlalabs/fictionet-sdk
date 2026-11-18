import DnsEngineRust.Views

/-! # A received message: the header as the decoder reads it (step 4 spike)

The engine will hold a received message as the octets the codec decoded,
behind the owned handle `B` (`message::Octets`), and positions into them.
Its view is the decoded message, so each read must be the decoder's read
of the same octets. These are the header reads: each is the field of
`Dns.decodeHeader` (RFC 1035 section 4.1.1) of the handle's octets. No law
about the codec is assumed; only that the handle hands its octets over. -/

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

end DnsEngineRust

#print axioms DnsEngineRust.octet_spec
#print axioms DnsEngineRust.truncated_spec
#print axioms DnsEngineRust.authoritative_spec
#print axioms DnsEngineRust.response_spec
#print axioms DnsEngineRust.rcode_spec
#print axioms DnsEngineRust.id_spec
