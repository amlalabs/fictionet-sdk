import FictionetInterfaceDatagrams.Groups.too_big_of
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Effect.Octet
import DatagramsInterface.Lemmas.Read
import Library

/-! # `IcmpMessage::too_big`, `too_big_of`, and `Errored::too_big`

States the exact boolean predicate of `IcmpMessage::too_big` and proves
totality and field readback for `too_big_of` and `Errored::too_big`.
This is the only file that unfolds `IcmpMessage.too_big`, `too_big_of`,
or `ErroredSharedASliceU8.too_big`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

private theorem nat_mul_two_pow_or (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  induction k generalizing b with
  | zero =>
    have h0 : b = 0 := by omega
    subst h0; simp
  | succ n ih =>
    have hb2 : b / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow : a * 2 ^ (n + 1) = 2 * (a * 2 ^ n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_left_comm]
    rw [hpow]
    have hrec := ih (b / 2) hb2
    by_cases hodd : b % 2 = 0
    · have hbe : b = 2 * (b / 2) := by omega
      conv_lhs => rw [hbe]
      change Nat.bitwise or (Nat.bit false (a * 2 ^ n)) (Nat.bit false (b / 2)) = _
      rw [Nat.bitwise_bit (by simp), Bool.or_false, Nat.bit_false]
      change 2 * ((a * 2 ^ n) ||| (b / 2)) = _
      rw [hrec]; omega
    · have hbo : b = 2 * (b / 2) + 1 := by omega
      conv_lhs => rw [hbo]
      change Nat.bitwise or (Nat.bit false (a * 2 ^ n)) (Nat.bit true (b / 2)) = _
      rw [Nat.bitwise_bit (by simp), Bool.false_or, Nat.bit_true]
      change 2 * ((a * 2 ^ n) ||| (b / 2)) + 1 = _
      rw [hrec]; omega

private theorem pack_be32 (a b c d : Nat) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    (((a * 2 ^ 24) ||| (b * 2 ^ 16)) ||| (c * 2 ^ 8)) ||| d =
      a * 16777216 + b * 65536 + c * 256 + d := by
  have h1lt : b * 2 ^ 16 < 2 ^ 24 := by
    rw [show (2 : Nat) ^ 24 = 256 * 2 ^ 16 from by decide]
    exact Nat.mul_lt_mul_of_pos_right hb (by decide)
  have h2lt : c * 2 ^ 8 < 2 ^ 16 := by
    rw [show (2 : Nat) ^ 16 = 256 * 2 ^ 8 from by decide]
    exact Nat.mul_lt_mul_of_pos_right hc (by decide)
  have h3lt : d < 2 ^ 8 := Nat.lt_of_lt_of_le hd (by decide)
  rw [nat_mul_two_pow_or a (b * 2 ^ 16) 24 h1lt]
  have he1 : a * 2 ^ 24 + b * 2 ^ 16 = (a * 256 + b) * 2 ^ 16 := by
    rw [show (2 : Nat) ^ 24 = 256 * 2 ^ 16 from by decide, ← Nat.mul_assoc, ← Nat.add_mul]
  rw [he1, nat_mul_two_pow_or (a * 256 + b) (c * 2 ^ 8) 16 h2lt]
  have he2 : (a * 256 + b) * 2 ^ 16 + c * 2 ^ 8 = (a * 65536 + b * 256 + c) * 2 ^ 8 := by
    rw [show (2 : Nat) ^ 16 = 256 * 2 ^ 8 from by decide,
      ← Nat.mul_assoc (a * 256 + b) 256 (2 ^ 8), ← Nat.add_mul,
      Nat.add_mul (a * 256) b 256, Nat.mul_assoc a 256 256,
      show (256 : Nat) * 256 = 65536 from rfl]
  rw [he2, nat_mul_two_pow_or (a * 65536 + b * 256 + c) d 8 h3lt,
    show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc,
    show (65536 : Nat) * 256 = 16777216 from rfl, show (256 : Nat) * 256 = 65536 from rfl]

/-- Whether `self` is a Packet Too Big (`ipv6 = true`, type 2) or
Fragmentation Needed (`ipv6 = false`, type 3, code 4). -/
def isTooBigMessage (self : IcmpMessage) (ipv6 : Bool) : Bool :=
  if ipv6 then decide (self.kind = 2#u8)
  else decide (self.kind = 3#u8) && decide (self.code = 4#u8)

/-- `IcmpMessage::too_big` always returns `isTooBigMessage self ipv6`. -/
theorem icmp_message_too_big_eq (self : IcmpMessage) (ipv6 : Bool) :
    IcmpMessage.too_big self ipv6 = ok (isTooBigMessage self ipv6) := by
  unfold IcmpMessage.too_big isTooBigMessage
  cases ipv6 <;> rfl

/-- IPv6 field readback for a Packet Too Big record built by `too_big_of`. -/
structure TooBigV6 (message : IcmpMessage) (original : Slice U8) (tb : TooBig) : Prop where
  dest : ∃ a : Std.Array U8 16#usize,
    tb.destination = .V6 a ∧
    a.val = if 24 + 16 ≤ original.length then (original.val.drop 24).take 16
            else List.replicate 16 0#u8
  mtu : tb.mtu.val = (message.rest.val.getD 0 0#u8).val * 16777216 +
    (message.rest.val.getD 1 0#u8).val * 65536 +
    (message.rest.val.getD 2 0#u8).val * 256 +
    (message.rest.val.getD 3 0#u8).val
  quoted : tb.quoted = (0#u16, 0#u16)

/-- IPv4 field readback for a Fragmentation Needed record built by `too_big_of`. -/
structure TooBigV4 (message : IcmpMessage) (original : Slice U8) (tb : TooBig) : Prop where
  dest : ∃ a : Std.Array U8 4#usize,
    tb.destination = .V4 a ∧
    a.val = if 16 + 4 ≤ original.length then (original.val.drop 16).take 4
            else List.replicate 4 0#u8
  mtu : tb.mtu.val = (message.rest.val.getD 2 0#u8).val * 256 +
    (message.rest.val.getD 3 0#u8).val
  quotedTotal : tb.quoted.1.val = (original.val.getD 2 0#u8).val * 256 +
    (original.val.getD 3 0#u8).val
  quotedHeader : tb.quoted.2.val = 4 * ((original.val.getD 0 0#u8).val % 16)

/-- Field readback for a Packet Too Big / Fragmentation Needed record
built by `too_big_of`. -/
def TooBigMatches (message : IcmpMessage) (ipv6 : Bool) (original : Slice U8)
    (tb : TooBig) : Prop :=
  if ipv6 then TooBigV6 message original tb
  else TooBigV4 message original tb

private structure TooBigFields
    (dest : fictionet_core.addresses.Address) (mtu : U32) (quoted : U16 × U16)
    (tb : TooBig) : Prop where
  dest_eq : tb.destination = dest
  mtu_eq : tb.mtu = mtu
  quoted_eq : tb.quoted = quoted

/-- Outcome of `too_big_of message ipv6 original`. -/
structure TooBigOfPost (message : IcmpMessage) (ipv6 : Bool) (original : Slice U8)
    (r : Option TooBig) : Prop where
  run : too_big_of message ipv6 original = ok r
  none_of_false : isTooBigMessage message ipv6 = false → r = none
  some_of_true : isTooBigMessage message ipv6 = true →
    ∃ tb, r = some tb ∧ TooBigMatches message ipv6 original tb

/-- `too_big_of` always succeeds: returns `none` when `isTooBigMessage` is false,
and otherwise `some tb` satisfying `TooBigMatches`. -/
theorem too_big_of_total (message : IcmpMessage) (ipv6 : Bool) (original : Slice U8) :
    ∃ r, TooBigOfPost message ipv6 original r := by
  have hrestLen : message.rest.val.length = 4 := message.rest.property
  cases htb : isTooBigMessage message ipv6 with
  | false =>
    refine ⟨none, { run := ?_, none_of_false := fun _ => rfl, some_of_true := fun h => by rw [htb] at h; cases h }⟩
    unfold too_big_of
    rw [icmp_message_too_big_eq, bind_ok, htb]
    rfl
  | true =>
    cases ipv6 with
    | true =>
      obtain ⟨r0, hr0, hr0v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 0#usize (by simp))
      obtain ⟨r1, hr1, hr1v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 1#usize (by simp))
      obtain ⟨r2, hr2, hr2v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 2#usize (by simp))
      obtain ⟨r3, hr3, hr3v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 3#usize (by simp))
      obtain ⟨s0, hs0, hs0v, -⟩ := Library.ok_of_spec
        (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 r0) 24#i32 (by decide) (by decide))
      obtain ⟨s1, hs1, hs1v, -⟩ := Library.ok_of_spec
        (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 r1) 16#i32 (by decide) (by decide))
      obtain ⟨s2, hs2, hs2v, -⟩ := Library.ok_of_spec
        (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 r2) 8#i32 (by decide) (by decide))
      obtain ⟨a, ha, hav⟩ := DatagramsInterface.sixteen_total original 24#usize (by scalar_tac)
      have hstep : ∃ tb, too_big_of message true original = ok (some tb) ∧
          TooBigFields (.V6 a) (((s0 ||| s1) ||| s2) ||| UScalar.cast .U32 r3) (0#u16, 0#u16) tb := by
        unfold too_big_of
        rw [icmp_message_too_big_eq, bind_ok, htb]
        simp only [↓reduceIte, hr0, hr1, hr2, hr3, hs0, hs1, hs2, ha, lift, bind_ok]
        exact ⟨_, rfl, { dest_eq := rfl, mtu_eq := rfl, quoted_eq := rfl }⟩
      obtain ⟨tb, hrun_eq, hfields⟩ := hstep
      have hmtu_val : tb.mtu.val =
          (message.rest.val.getD 0 0#u8).val * 16777216 +
          (message.rest.val.getD 1 0#u8).val * 65536 +
          (message.rest.val.getD 2 0#u8).val * 256 +
          (message.rest.val.getD 3 0#u8).val := by
        rw [hfields.mtu_eq]
        have hr0g : message.rest.val.getD 0 0#u8 = r0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < message.rest.val.length)]
          simpa using hr0v.symm
        have hr1g : message.rest.val.getD 1 0#u8 = r1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < message.rest.val.length)]
          simpa using hr1v.symm
        have hr2g : message.rest.val.getD 2 0#u8 = r2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 2 < message.rest.val.length)]
          simpa using hr2v.symm
        have hr3g : message.rest.val.getD 3 0#u8 = r3 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 3 < message.rest.val.length)]
          simpa using hr3v.symm
        rw [hr0g, hr1g, hr2g, hr3g]
        have h0 : r0.val < 256 := r0.hBounds
        have h1 : r1.val < 256 := r1.hBounds
        have h2 : r2.val < 256 := r2.hBounds
        have h3 : r3.val < 256 := r3.hBounds
        have hsz : U32.size = 4294967296 := by rw [U32.size, U32.numBits]; rfl
        have hs0' : s0.val = r0.val * 2 ^ 24 := by
          have hc : (UScalar.cast .U32 r0).val = r0.val := by scalar_tac
          rw [hs0v, hc, show (24#i32).toNat = 24 from rfl, Nat.shiftLeft_eq, hsz]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0 (by decide)) (by decide))
        have hs1' : s1.val = r1.val * 2 ^ 16 := by
          have hc : (UScalar.cast .U32 r1).val = r1.val := by scalar_tac
          rw [hs1v, hc, show (16#i32).toNat = 16 from rfl, Nat.shiftLeft_eq, hsz]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by decide)) (by decide))
        have hs2' : s2.val = r2.val * 2 ^ 8 := by
          have hc : (UScalar.cast .U32 r2).val = r2.val := by scalar_tac
          rw [hs2v, hc, show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, hsz]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (by decide)) (by decide))
        have hc3 : (UScalar.cast .U32 r3).val = r3.val := by scalar_tac
        simp only [UScalar.val_or, hs0', hs1', hs2', hc3]
        exact pack_be32 r0.val r1.val r2.val r3.val h1 h2 h3
      refine ⟨some tb, {
        run := hrun_eq,
        none_of_false := (fun h => by rw [htb] at h; cases h),
        some_of_true := fun _ => ⟨tb, rfl, ({
          dest := ⟨a, hfields.dest_eq, by simpa using hav⟩,
          mtu := hmtu_val,
          quoted := hfields.quoted_eq } : TooBigV6 message original tb)⟩ }⟩
    | false =>
      let b2 := original.val.getD 2 0#u8
      let b3 := original.val.getD 3 0#u8
      let b0 := original.val.getD 0 0#u8
      have ho2 : octet original 2#usize = ok b2 := by simpa [b2] using octet_eq original 2#usize
      have ho3 : octet original 3#usize = ok b3 := by simpa [b3] using octet_eq original 3#usize
      have ho0 : octet original 0#usize = ok b0 := by simpa [b0] using octet_eq original 0#usize
      obtain ⟨st, hst, hstv, -⟩ := Library.ok_of_spec
        (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 b2) 8#i32 (by decide) (by decide))
      have hi7 : (UScalar.cast .U16 (b0 &&& 15#u8)).val = b0.val % 16 := by
        have h1 : (UScalar.cast .U16 (b0 &&& 15#u8)).val = (b0 &&& 15#u8).val := by scalar_tac
        rw [h1, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod b0.val 4
      obtain ⟨hdr, hhdr, hhdrv⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 4#u16) (y := UScalar.cast .U16 (b0 &&& 15#u8))
          (by have : (4#u16 : U16).val = 4 := rfl; rw [this, hi7]; scalar_tac))
      obtain ⟨a, hfour, hav⟩ := DatagramsInterface.four_run_val original 16#usize (by scalar_tac)
      have ha : four original 16#usize = ok a := DatagramsEffect.four_of_run hfour
      obtain ⟨r2, hr2, hr2v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 2#usize (by simp))
      obtain ⟨r3, hr3, hr3v⟩ := Library.ok_of_spec
        (Array.index_usize_spec message.rest 3#usize (by simp))
      obtain ⟨sm, hsm, hsmv, -⟩ := Library.ok_of_spec
        (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 r2) 8#i32 (by decide) (by decide))
      have hstep : ∃ tb, too_big_of message false original = ok (some tb) ∧
          TooBigFields (.V4 a) (sm ||| UScalar.cast .U32 r3) (st ||| UScalar.cast .U16 b3, hdr) tb := by
        unfold too_big_of
        rw [icmp_message_too_big_eq, bind_ok, htb]
        simp only [Bool.false_eq_true, ↓reduceIte, ho2, ho3, ho0, hst, hhdr, ha,
          hr2, hr3, hsm, lift, bind_ok]
        exact ⟨_, rfl, { dest_eq := rfl, mtu_eq := rfl, quoted_eq := rfl }⟩
      obtain ⟨tb, hrun_eq, hfields⟩ := hstep
      have hmtu_val : tb.mtu.val =
          (message.rest.val.getD 2 0#u8).val * 256 + (message.rest.val.getD 3 0#u8).val := by
        rw [hfields.mtu_eq]
        have hr2g : message.rest.val.getD 2 0#u8 = r2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 2 < message.rest.val.length)]
          simpa using hr2v.symm
        have hr3g : message.rest.val.getD 3 0#u8 = r3 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 3 < message.rest.val.length)]
          simpa using hr3v.symm
        rw [hr2g, hr3g]
        have h2 : r2.val < 256 := r2.hBounds
        have h3 : r3.val < 256 := r3.hBounds
        have hsz : U32.size = 4294967296 := by rw [U32.size, U32.numBits]; rfl
        have hp8 : (2 : Nat) ^ 8 = 256 := rfl
        have hsm' : sm.val = r2.val * 2 ^ 8 := by
          have hc : (UScalar.cast .U32 r2).val = r2.val := by scalar_tac
          rw [hsmv, hc, show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, hsz]
          exact Nat.mod_eq_of_lt (by omega)
        have hc3 : (UScalar.cast .U32 r3).val = r3.val := by scalar_tac
        rw [UScalar.val_or, hsm', hc3, nat_mul_two_pow_or r2.val r3.val 8 (by omega)]
        omega
      have htot_val : tb.quoted.1.val = b2.val * 256 + b3.val := by
        rw [hfields.quoted_eq]
        have h2 : b2.val < 256 := b2.hBounds
        have h3 : b3.val < 256 := b3.hBounds
        have hsz : U16.size = 65536 := by rw [U16.size, U16.numBits]; rfl
        have hp8 : (2 : Nat) ^ 8 = 256 := rfl
        have hst' : st.val = b2.val * 2 ^ 8 := by
          have hc : (UScalar.cast .U16 b2).val = b2.val := by scalar_tac
          rw [hstv, hc, show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, hsz]
          exact Nat.mod_eq_of_lt (by omega)
        have hc3 : (UScalar.cast .U16 b3).val = b3.val := by scalar_tac
        rw [UScalar.val_or, hst', hc3, nat_mul_two_pow_or b2.val b3.val 8 (by omega)]
        omega
      have hhdr_val : tb.quoted.2.val = 4 * (b0.val % 16) := by
        rw [hfields.quoted_eq, hhdrv, hi7]; rfl
      refine ⟨some tb, {
        run := hrun_eq,
        none_of_false := (fun h => by rw [htb] at h; cases h),
        some_of_true := fun _ => ⟨tb, rfl, ({
          dest := ⟨a, hfields.dest_eq, by simpa using hav⟩,
          mtu := hmtu_val,
          quotedTotal := htot_val,
          quotedHeader := hhdr_val } : TooBigV4 message original tb)⟩ }⟩

/-- The reported path size and destination encoded by the carrier's validated metadata. -/
def erroredTooBigOf (self : Errored (Slice U8)) : Option TooBig :=
  if isTooBigMessage self.icmp (erroredIsIpv6 self) then
    let destination :=
      match self.quoted_endpoints with
      | .V4 _ destination => fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes destination)
      | .V6 _ destination => fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes destination)
    let mtu := if erroredIsIpv6 self then core.num.U32.from_be_bytes self.icmp.rest
      else UScalar.cast .U32 (core.num.U16.from_be_bytes (Std.Array.make 2#usize
        [self.icmp.rest.val.getD 2 0#u8, self.icmp.rest.val.getD 3 0#u8]))
    let quoted := if erroredIsIpv6 self then (0#u16, 0#u16)
      else (self.quoted_ip_len, self.quoted_header_len)
    some (TooBig.mk (destination := destination) (mtu := mtu) (quoted := quoted))
  else none

/-- `Errored::too_big` returns the metadata from the carrier's control message and quote. -/
theorem errored_too_big_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.too_big self = ok (erroredTooBigOf self) := by
  unfold ErroredSharedASliceU8.too_big erroredTooBigOf
  rw [errored_ipv6_eq, bind_ok, icmp_message_too_big_eq, bind_ok]
  by_cases h : isTooBigMessage self.icmp (erroredIsIpv6 self)
  · simp only [h, ↓reduceIte]
    cases fam : erroredIsIpv6 self with
    | true =>
      cases self.quoted_endpoints <;>
        simp [DatagramEndpoints.addresses, fictionet_core.addresses.Address.v4,
          fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair]
    | false =>
      have hlen : self.icmp.rest.val.length = 4 := self.icmp.rest.property
      obtain ⟨b2, hb2, hb2v⟩ := Library.ok_of_spec
        (Std.Array.index_usize_spec self.icmp.rest 2#usize (by simp))
      obtain ⟨b3, hb3, hb3v⟩ := Library.ok_of_spec
        (Std.Array.index_usize_spec self.icmp.rest 3#usize (by simp))
      have v2 : b2 = self.icmp.rest.val.getD 2 0#u8 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa using hb2v
      have v3 : b3 = self.icmp.rest.val.getD 3 0#u8 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simpa using hb3v
      rw [hb2, bind_ok, hb3, bind_ok, v2, v3]
      cases self.quoted_endpoints <;>
        simp [DatagramEndpoints.addresses, fictionet_core.addresses.Address.v4,
          fictionet_core.addresses.Address.v6, lift, bind_ok, uncurry_apply_pair]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `Errored::too_big` always succeeds. -/
theorem errored_too_big_total (self : Errored (Slice U8)) :
    ∃ r, ErroredSharedASliceU8.too_big self = ok r :=
  ⟨_, errored_too_big_eq self⟩

end DatagramsEffect
