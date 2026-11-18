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

end DnsEngineRust

#print axioms DnsEngineRust.octet_spec
#print axioms DnsEngineRust.truncated_spec
