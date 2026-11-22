import LinkPz
import Library

/-! # What the ND encoder refuses to send

`PutMessage::new` checks a message's fields against the rules RFC 4861
puts on a sender before it writes a byte (`Nd.optionSenderOk` and the RA
bounds of `Nd.Encodes` in `LinkProtoSpec.lean`), as far as the message
alone shows them:

- Prefix Information (section 4.6.2): Reserved1 and Reserved2 zero, a
  Prefix Length of at most 128, no prefix bit set after the Prefix Length,
  and a Preferred Lifetime no greater than the Valid Lifetime (section
  6.2.1 AdvPreferredLifetime). `sent_prefix_accepts` and
  `sent_prefix_refuses` say `sent_prefix` keeps exactly these.
- Router Advertisement (section 6.2.1, RFC 8319 section 4): a Reachable
  Time of at most 3,600,000 ms, and a Router Lifetime that is zero or at
  least MaxRtrAdvInterval, which is at least 4 s. `sent_header_accepts`
  says every RA a sender with a valid MaxRtrAdvInterval may send passes;
  `sent_header_refuses` says the two bounds are enforced.

The prefix bits after the Prefix Length are the low `128 - length` bits of
the prefix read most significant octet first, so "zero" is
`prefix % 2 ^ (128 - length) = 0`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_link LinkPz

namespace LinkNdSender

/-- `u128::MAX >> length`, for a length below 128: the low `128 - length`
bits set. -/
theorem max_shift (length : Nat) (h : length < 128) :
    (2 ^ 128 - 1) >>> length = 2 ^ (128 - length) - 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (128 - length) * 2 ^ length = 2 ^ 128 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hb : 1 ≤ 2 ^ length := Nat.one_le_two_pow
  have ha : 1 ≤ 2 ^ (128 - length) := Nat.one_le_two_pow
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_one_mul, hpow]; omega
  · rw [Nat.sub_add_cancel ha, hpow]; omega

/-- The prefix as a number, most significant octet first. -/
def prefixValue (wire : ndp.option_fixed.PrefixBody) : Nat :=
  (core.num.U128.from_be_bytes wire.prefix).val

/-- The bits of a prefix after its length are zero. -/
def HostBitsClear (wire : ndp.option_fixed.PrefixBody) : Prop :=
  wire.prefix_len.val < 128 → prefixValue wire % 2 ^ (128 - wire.prefix_len.val) = 0

/-- The mask test `sent_prefix` makes, for a length below 128: it is zero
exactly when the bits after the length are. -/
theorem host_bits_spec (wire : ndp.option_fixed.PrefixBody) (h : wire.prefix_len < 128#u8) :
    ∃ v : U128, core.num.U128.MAX >>> core.convert.num.FromU32U8.from wire.prefix_len = ok v ∧
      (core.num.U128.from_be_bytes wire.prefix &&& v).val =
        prefixValue wire % 2 ^ (128 - wire.prefix_len.val) := by
  have hl : wire.prefix_len.val < 128 := by scalar_tac
  have hc : (core.convert.num.FromU32U8.from wire.prefix_len).val = wire.prefix_len.val :=
    core.convert.num.FromU32U8.from_val_eq _
  obtain ⟨v, hv, vv⟩ := Library.ok_of_spec (U128.ShiftRight_spec core.num.U128.MAX
    (core.convert.num.FromU32U8.from wire.prefix_len) (by rw [hc]; omega))
  refine ⟨v, hv, ?_⟩
  have hmax : core.num.U128.MAX.val = 2 ^ 128 - 1 := rfl
  rw [UScalar.val_and, vv.1, hmax, hc, max_shift _ hl, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- Every Prefix Information body that meets RFC 4861 section 4.6.2's
sender rules passes. -/
theorem sent_prefix_accepts (wire : ndp.option_fixed.PrefixBody)
    (flags : wire.flags.val % 64 = 0) (reserved : (num32 wire.reserved).val = 0)
    (length : wire.prefix_len.val ≤ 128) (bits : HostBitsClear wire)
    (lifetimes : (num32 wire.preferred_lifetime).val ≤ (num32 wire.valid_lifetime).val) :
    ndp.option_fixed.sent_prefix wire = ok (.Ok ()) := by
  have hf : (wire.flags &&& 63#u8) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using flags
  have hr : core.num.U32.from_be_bytes wire.reserved = 0#u32 :=
    UScalar.eq_of_val_eq (by rw [show (core.num.U32.from_be_bytes wire.reserved).val = 0 from reserved]; rfl)
  have hlen : ¬ wire.prefix_len > 128#u8 := by scalar_tac
  have hpl : ¬ core.num.U32.from_be_bytes wire.preferred_lifetime >
      core.num.U32.from_be_bytes wire.valid_lifetime := by simp only [num32] at *; scalar_tac
  unfold ndp.option_fixed.sent_prefix
  simp only [lift, Pz.u32_get, hf, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, bind_ok, hpl]
  by_cases hs : wire.prefix_len < 128#u8
  · obtain ⟨v, hv, vv⟩ := host_bits_spec wire hs
    have hz : (core.num.U128.from_be_bytes wire.prefix &&& v) = 0#u128 := by
      apply UScalar.eq_of_val_eq
      rw [vv, bits (by scalar_tac)]
      rfl
    simp only [hs, ↓reduceIte, hv, bind_ok, hz, bne_self_eq_false, Bool.false_eq_true]
  · simp only [hs, ↓reduceIte]

/-- A Prefix Information body is refused, each fault with its own error:
a Prefix Length above 128, a bit set after the Prefix Length, and a
Preferred Lifetime above the Valid Lifetime. -/
theorem sent_prefix_refuses (wire : ndp.option_fixed.PrefixBody)
    (flags : wire.flags.val % 64 = 0) (reserved : (num32 wire.reserved).val = 0) :
    (128 < wire.prefix_len.val →
      ndp.option_fixed.sent_prefix wire = ok (.Err .PrefixLength)) ∧
    (wire.prefix_len.val < 128 → prefixValue wire % 2 ^ (128 - wire.prefix_len.val) ≠ 0 →
      ndp.option_fixed.sent_prefix wire = ok (.Err .PrefixBits)) ∧
    (wire.prefix_len.val ≤ 128 → HostBitsClear wire →
      (num32 wire.valid_lifetime).val < (num32 wire.preferred_lifetime).val →
      ndp.option_fixed.sent_prefix wire = ok (.Err .PreferredLifetime)) := by
  have hf : (wire.flags &&& 63#u8) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (63#u8).val = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simpa using flags
  have hr : core.num.U32.from_be_bytes wire.reserved = 0#u32 :=
    UScalar.eq_of_val_eq (by rw [show (core.num.U32.from_be_bytes wire.reserved).val = 0 from reserved]; rfl)
  refine ⟨fun big => ?_, fun small set => ?_, fun length bits late => ?_⟩
  · have hlen : wire.prefix_len > 128#u8 := by scalar_tac
    unfold ndp.option_fixed.sent_prefix
    simp only [lift, Pz.u32_get, hf, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, bind_ok]
  · have hlen : ¬ wire.prefix_len > 128#u8 := by scalar_tac
    have hs : wire.prefix_len < 128#u8 := by scalar_tac
    obtain ⟨v, hv, vv⟩ := host_bits_spec wire hs
    have hz : (core.num.U128.from_be_bytes wire.prefix &&& v) != 0#u128 := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      apply set
      rw [← vv, e]
      rfl
    unfold ndp.option_fixed.sent_prefix
    simp only [lift, Pz.u32_get, hf, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, bind_ok,
      hs, hv, hz]
  · have hlen : ¬ wire.prefix_len > 128#u8 := by scalar_tac
    have hpl : core.num.U32.from_be_bytes wire.preferred_lifetime >
      core.num.U32.from_be_bytes wire.valid_lifetime := by simp only [num32] at *; scalar_tac
    unfold ndp.option_fixed.sent_prefix
    simp only [lift, Pz.u32_get, hf, hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen, bind_ok, hpl]
    by_cases hs : wire.prefix_len < 128#u8
    · obtain ⟨v, hv, vv⟩ := host_bits_spec wire hs
      have hz : (core.num.U128.from_be_bytes wire.prefix &&& v) = 0#u128 := by
        apply UScalar.eq_of_val_eq
        rw [vv, bits (by scalar_tac)]
        rfl
      simp only [hs, ↓reduceIte, hv, bind_ok, hz, bne_self_eq_false, Bool.false_eq_true]
    · simp only [hs, ↓reduceIte]

/-- Every Router Advertisement header a sender may send passes: one whose
MaxRtrAdvInterval `interval` is at least 4 s, with a Router Lifetime of zero
or from `interval` to 65535 s and a Reachable Time of at most 3,600,000 ms
(RFC 4861 section 6.2.1, RFC 8319 section 4), on an envelope whose destination
is neither unspecified nor loopback and whose source is not loopback (RFC 4291
sections 2.5.2 and 2.5.3). -/
theorem sent_header_accepts (hop : U8) (managed other : Bool) (lifetime : U16)
    (reachable retrans : U32) (env : ndp.Envelope)
    (hd0 : env.destination ≠ 0#u128) (hd1 : env.destination ≠ 1#u128) (hs1 : env.source ≠ 1#u128)
    (interval : Nat) (hi : 4 ≤ interval)
    (hl : lifetime.val = 0 ∨ (interval ≤ lifetime.val ∧ lifetime.val ≤ 65535))
    (hr : reachable.val ≤ 3600000) :
    ndp.sent_header (.RouterAdvertisement hop managed other lifetime reachable retrans) env =
      ok (.Ok ()) := by
  have h1 : ¬ reachable > 3600000#u32 := by scalar_tac
  have h2 : ¬ (1 ≤ lifetime.val ∧ lifetime.val ≤ 3) := by
    rcases hl with hl | ⟨hl, -⟩ <;> omega
  unfold ndp.sent_header
  simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h1]
  have h3 : (decide (lifetime ≥ 1#u16) && decide (lifetime ≤ 3#u16)) = false := by
    by_cases ha : lifetime ≥ 1#u16
    · have hb : ¬ lifetime ≤ 3#u16 := by intro h; apply h2; constructor <;> scalar_tac
      simp [ha, hb]
    · simp [ha]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]

/-- A Router Advertisement header with a Reachable Time above 3,600,000 ms,
or a Router Lifetime of 1 to 3 s, is refused, each with its own error. -/
theorem sent_header_refuses (hop : U8) (managed other : Bool) (lifetime : U16)
    (reachable retrans : U32) (env : ndp.Envelope)
    (hd0 : env.destination ≠ 0#u128) (hd1 : env.destination ≠ 1#u128) (hs1 : env.source ≠ 1#u128) :
    (3600000 < reachable.val →
      ndp.sent_header (.RouterAdvertisement hop managed other lifetime reachable retrans) env =
        ok (.Err .ReachableTime)) ∧
    (reachable.val ≤ 3600000 → 1 ≤ lifetime.val → lifetime.val ≤ 3 →
      ndp.sent_header (.RouterAdvertisement hop managed other lifetime reachable retrans) env =
        ok (.Err .RouterLifetime)) := by
  refine ⟨fun big => ?_, fun small lo hi => ?_⟩
  · have h1 : reachable > 3600000#u32 := by scalar_tac
    unfold ndp.sent_header
    simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h1]
  · have h1 : ¬ reachable > 3600000#u32 := by scalar_tac
    have h2 : lifetime ≥ 1#u16 := by scalar_tac
    have h3 : lifetime ≤ 3#u16 := by scalar_tac
    unfold ndp.sent_header
    simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h1, h2, h3,
      decide_true, Bool.and_self]

/-- A Neighbor Solicitation header with the unspecified target `::` or loopback
`::1` is refused (RFC 4291 sections 2.5.2 and 2.5.3, RFC 4861 section 4.3). -/
theorem sent_header_ns_refuses (env : ndp.Envelope)
    (hd0 : env.destination ≠ 0#u128) (hd1 : env.destination ≠ 1#u128) (hs1 : env.source ≠ 1#u128) :
    ndp.sent_header (.NeighborSolicitation 0#u128) env = ok (.Err .Target) ∧
    ndp.sent_header (.NeighborSolicitation 1#u128) env = ok (.Err .Target) := by
  constructor <;> (unfold ndp.sent_header; simp only [hd0, hd1, hs1, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]; rfl)

/-- Only a Router Advertisement header (and an unspecified/loopback Neighbor
Solicitation target or invalid envelope source/destination) has bounds of its
own to check. -/
theorem sent_header_others (header : ndp.Header) (env : ndp.Envelope)
    (hd0 : env.destination ≠ 0#u128) (hd1 : env.destination ≠ 1#u128) (hs1 : env.source ≠ 1#u128)
    (h : ∀ hop managed other lifetime reachable retrans,
      header ≠ .RouterAdvertisement hop managed other lifetime reachable retrans)
    (hns0 : header ≠ .NeighborSolicitation 0#u128)
    (hns1 : header ≠ .NeighborSolicitation 1#u128) :
    ndp.sent_header header env = ok (.Ok ()) := by
  unfold ndp.sent_header
  simp only [hd0, hd1, hs1, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases header with
  | RouterAdvertisement hop managed other lifetime reachable retrans =>
    exact absurd rfl (h hop managed other lifetime reachable retrans)
  | NeighborSolicitation target =>
    have ht0 : target ≠ 0#u128 := fun ht => hns0 (by subst ht; rfl)
    have ht1 : target ≠ 1#u128 := fun ht => hns1 (by subst ht; rfl)
    dsimp only
    split
    · exact absurd rfl ht0
    · exact absurd rfl ht1
    · rfl
  | _ => rfl

/-- `sent_prefix` returns on every body. -/
theorem sent_prefix_total (wire : ndp.option_fixed.PrefixBody) :
    ∃ r, ndp.option_fixed.sent_prefix wire = ok r := by
  unfold ndp.option_fixed.sent_prefix
  simp only [lift, Pz.u32_get, bind_ok]
  by_cases h4 : wire.prefix_len < 128#u8
  · obtain ⟨v, hv, -⟩ := host_bits_spec wire h4
    simp only [h4, ↓reduceIte, hv, bind_ok]
    split_ifs <;> exact ⟨_, rfl⟩
  · simp only [h4, ↓reduceIte]
    split_ifs <;> exact ⟨_, rfl⟩

/-- For a body with zero flag and reserved bits, `sent_prefix` passes
exactly the bodies RFC 4861 section 4.6.2 lets a sender send: a Prefix
Length of at most 128, the bits after it clear, and a Preferred Lifetime
no greater than the Valid Lifetime. -/
theorem sent_prefix_ok_iff (wire : ndp.option_fixed.PrefixBody)
    (flags : wire.flags.val % 64 = 0) (reserved : (num32 wire.reserved).val = 0) :
    ndp.option_fixed.sent_prefix wire = ok (.Ok ()) ↔
      (wire.prefix_len.val ≤ 128 ∧ prefixValue wire % 2 ^ (128 - wire.prefix_len.val) = 0 ∧
        (num32 wire.preferred_lifetime).val ≤ (num32 wire.valid_lifetime).val) := by
  obtain ⟨big, bits, late⟩ := sent_prefix_refuses wire flags reserved
  constructor
  · intro h
    have hlen : wire.prefix_len.val ≤ 128 := by
      by_contra hc
      rw [big (by omega)] at h
      simp at h
    have hbits : prefixValue wire % 2 ^ (128 - wire.prefix_len.val) = 0 := by
      by_cases h128 : wire.prefix_len.val < 128
      · by_contra hc
        rw [bits h128 hc] at h
        simp at h
      · rw [show 128 - wire.prefix_len.val = 0 by omega]
        exact Nat.mod_one _
    refine ⟨hlen, hbits, ?_⟩
    by_contra hc
    rw [late hlen (fun _ => hbits) (by omega)] at h
    simp at h
  · rintro ⟨hlen, hbits, hlife⟩
    exact sent_prefix_accepts wire flags reserved hlen (fun _ => hbits) hlife

/-- Reading back what `u128::to_be_bytes` wrote gives the number. -/
theorem be128_from_to (x : Std.U128) :
    core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  rw [UScalar.eq_equiv_bv_eq]
  unfold core.num.U128.from_be_bytes
  simp only [BitVec.fromBEBytes]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_cast]
  have hv : (core.num.U128.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
    simp only [core.num.U128.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
  rw [hv]
  simp only [BitVec.toBEBytes]
  have hm : ∀ l : List (BitVec 8), List.map U8.bv (List.map (@UScalar.mk UScalarTy.U8) l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, ih]
  rw [hm, List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

#print axioms sent_prefix_accepts
#print axioms sent_prefix_refuses
#print axioms sent_header_accepts
#print axioms sent_header_refuses
#print axioms sent_header_others
#print axioms sent_prefix_total
#print axioms sent_prefix_ok_iff
#print axioms be128_from_to

end LinkNdSender
