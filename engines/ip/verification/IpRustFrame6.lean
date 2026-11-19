import IpFragmentsPlanned6
import IpRustTransmitFragments4

/-! # The frames `fragment_frame6` writes are the planned fragments

`fragment_frame6_spec`: frame `j` of a send's plan (no ICMP header) holds
the octets of `fragment6Packet`, the planned fragment
`planned_fragments6` (`IpFragmentsPlanned6.lean`) shows `Fragments6`
admits. With no Per-Fragment headers the frame is the 48-octet head
`write_head6` writes for a Fragment header, its offset word set, and a
span of the body (`inline_frame6_spec`); with some, the whole fragment is
written into a draft of its own (`prefixed_frame6_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes byteAt slice)

set_option linter.unusedSimpArgs false

namespace IpRust

section Head

theorem take40_set (a : Array U8 72#usize) (j : Usize) (x : U8) (hj : 40 ≤ j.val)
    (hj' : j.val < 72) : (octets (a.set j x).val).take 40 = (octets a.val).take 40 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, octets_getElem?, octets_getElem?]
  split
  · rw [set_get_val a j x i hj', ite_no (by omega)]
  · rfl

theorem take40_put {a b : Array U8 72#usize} {at_ n v : Nat} (p : Put a.val b.val at_ n v)
    (h40 : 40 ≤ at_) : (octets b.val).take 40 = (octets a.val).take 40 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take, octets_getElem?, octets_getElem?]
  split
  · rw [p i, ite_no (by omega)]
  · rfl

/-- Octets 40 to 47 after the Fragment header is written in the order
`prefixed_frame6` writes it: Next Header `x`, a zero octet, the offset word
and the Identification. -/
theorem nb2_eq (x : Nat) : natBytes 2 x = [UInt8.ofNat (x / 256 ^ 1 % 256), UInt8.ofNat (x / 256 ^ 0 % 256)] := rfl

theorem nb4_eq (x : Nat) : natBytes 4 x =
    [UInt8.ofNat (x / 256 ^ 3 % 256), UInt8.ofNat (x / 256 ^ 2 % 256),
      UInt8.ofNat (x / 256 ^ 1 % 256), UInt8.ofNat (x / 256 ^ 0 % 256)] := rfl

theorem frag8_octets (a o2 o3 : Array U8 72#usize) (x : U8) (off : U16) (id : U32)
    (p2 : Put ((a.set 40#usize x).set 41#usize 0#u8).val o2.val 42 2 off.val)
    (p3 : Put o2.val o3.val 44 4 id.val) :
    ((octets o3.val).drop 40).take 8 =
      [octet x, 0] ++ natBytes 2 off.val ++ natBytes 4 id.val := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop, octets_getElem?]
  by_cases hi : i < 8
  · rw [ite_yes hi, p3 (40 + i), p2 (40 + i),
      set_get_val _ 41#usize _ _ (by simp), set_get_val _ 40#usize _ _ (by simp)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      e | e | e | e | e | e | e | e <;> subst e <;> simp [nb2_eq, nb4_eq, octet_eq]
  · rw [ite_no hi]
    symm
    apply List.getElem?_eq_none
    simp [natBytes_length]
    omega

/-- Octets 40 to 47 after a second write of the offset word. -/
theorem frag8_reput (o3 o4 : Array U8 72#usize) (x : U8) (z off : U16) (id : U32)
    (w : ((octets o3.val).drop 40).take 8 = [octet x, 0] ++ natBytes 2 z.val ++ natBytes 4 id.val)
    (p4 : Put o3.val o4.val 42 2 off.val) :
    ((octets o4.val).drop 40).take 8 =
      [octet x, 0] ++ natBytes 2 off.val ++ natBytes 4 id.val := by
  apply List.ext_getElem?
  intro i
  have wi := congrArg (fun l => l[i]?) w
  simp only [List.getElem?_take, List.getElem?_drop, octets_getElem?] at wi
  rw [List.getElem?_take, List.getElem?_drop, octets_getElem?]
  by_cases hi : i < 8
  · rw [ite_yes hi] at wi ⊢
    by_cases h42 : i = 2 ∨ i = 3
    · rcases h42 with rfl | rfl <;> rw [p4] <;> simp [nb2_eq, nb4_eq]
    · rw [p4 (40 + i), ite_no (by omega), wi]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        e | e | e | e | e | e <;> subst e <;> simp [nb2_eq, nb4_eq]
  · rw [ite_no hi]
    symm
    apply List.getElem?_eq_none
    simp [natBytes_length]
    omega

theorem take48_split (l : List UInt8) : l.take 48 = l.take 40 ++ (l.drop 40).take 8 := by
  rw [show 48 = 40 + 8 from rfl, List.take_add]

/-- `write_head6` of a fresh head for a fragment (`Ext6::Fragment`), then
the offset word at 42 (`fragment_frame6`): the IPv6 header with Next Header
44 and Payload Length `body + 8`, then the Fragment header. -/
theorem write_head6_frag_spec (h : send.Head) (src dst : U128) (body : Usize) (id : U32)
    (hext : h.ext6 = .Fragment id) (small : body.val + 8 < 65536) :
    ∃ out', send6.write_head6 (Array.repeat 72#usize 0#u8) h src dst body = ok (48#usize, out') ∧
      ∀ (off : U16) (head : Array U8 72#usize), Put out'.val head.val 42 2 off.val →
        (octets head.val).take 48 =
          [UInt8.ofNat (96 + h.tos.val / 16), UInt8.ofNat (h.tos.val % 16 * 16), 0, 0,
            UInt8.ofNat ((body.val + 8) / 256 % 256), UInt8.ofNat ((body.val + 8) % 256),
            44, UInt8.ofNat h.hop_limit.val] ++ a16 src ++ a16 dst ++
          [UInt8.ofNat h.protocol.val, 0] ++ natBytes 2 off.val ++ natBytes 4 id.val := by
  obtain ⟨i, i1, i2, i3, hi, hi1, hi2, hi3, i1v, i3v⟩ := tos_octets h.tos
  let o5 := (((((Array.repeat 72#usize 0#u8).set 0#usize i1).set 1#usize i3).set 2#usize
    0#u8).set 3#usize 0#u8).set 7#usize h.hop_limit
  obtain ⟨o6, h6, p6⟩ := put128_spec o5 8#usize src (by simp)
  obtain ⟨o7, h7, p7⟩ := put128_spec o6 24#usize dst (by simp)
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := body)
    (by scalar_tac))
  have i4v : i4.val = body.val + 8 := by rw [hi4v]; simp; omega
  have c16 : (UScalar.cast .U16 i4).val = body.val + 8 := by rw [cast16_val, i4v]; omega
  obtain ⟨o8, h8, p8⟩ := put16_spec o7 4#usize (UScalar.cast .U16 i4) (by simp)
  let o11 := ((o8.set 6#usize 44#u8).set 40#usize h.protocol).set 41#usize 0#u8
  obtain ⟨o12, h12, p12⟩ := put16_spec o11 42#usize 0#u16 (by simp)
  obtain ⟨o13, h13, p13⟩ := put32_spec o12 44#usize id (by simp)
  refine ⟨o13, ?_, ?_⟩
  · unfold send6.write_head6
    simp only [hi, hi1, hi2, hi3, bind_ok]
    simp (disch := simp) only [update_ok, bind_ok]
    simp only [o5] at h6
    rw [h6, bind_ok, h7, bind_ok, hext]
    simp only [hi4, lift, bind_ok, h8]
    simp only [o11] at h12
    rw [h12, bind_ok, h13, bind_ok]
  · intro off head p
    have plain := plain6_octets (Array.repeat 72#usize 0#u8) o6 o7 o8 i1 i3 h.hop_limit 44#u8 src
      dst (UScalar.cast .U16 i4) p6 p7 p8
    have t40 : (octets head.val).take 40 = (octets (o8.set 6#usize 44#u8).val).take 40 := by
      rw [take40_put p (by omega), take40_put p13 (by simp), take40_put p12 (by simp)]
      simp only [o11]
      rw [take40_set _ _ _ (by simp) (by simp), take40_set _ _ _ (by simp) (by simp)]
    have w13 := frag8_octets (o8.set 6#usize 44#u8) o12 o13 h.protocol 0#u16 id
      (show Put o11.val o12.val 42 2 (0#u16).val from p12) (show Put o12.val o13.val 44 4 id.val from p13)
    have w := frag8_reput o13 head h.protocol 0#u16 off id w13 p
    rw [take48_split, t40, plain, w, c16]
    simp only [octet_eq, i1v, i3v, List.append_assoc, List.cons_append, List.singleton_append]
    rfl

/-- `write_head6` of a fresh head with no extension header: the IPv6 header
with Next Header the protocol and Payload Length `body`. -/
theorem write_head6_none_spec (h : send.Head) (src dst : U128) (body : Usize)
    (hext : h.ext6 = .None) (small : body.val ≤ 65535) :
    ∃ out', send6.write_head6 (Array.repeat 72#usize 0#u8) h src dst body = ok (40#usize, out') ∧
      (octets out'.val).take 40 =
        [UInt8.ofNat (96 + h.tos.val / 16), UInt8.ofNat (h.tos.val % 16 * 16), 0, 0,
          UInt8.ofNat (body.val / 256 % 256), UInt8.ofNat (body.val % 256),
          UInt8.ofNat h.protocol.val, UInt8.ofNat h.hop_limit.val] ++ a16 src ++ a16 dst := by
  obtain ⟨i, i1, i2, i3, hi, hi1, hi2, hi3, i1v, i3v⟩ := tos_octets h.tos
  let o5 := (((((Array.repeat 72#usize 0#u8).set 0#usize i1).set 1#usize i3).set 2#usize
    0#u8).set 3#usize 0#u8).set 7#usize h.hop_limit
  obtain ⟨o6, h6, p6⟩ := put128_spec o5 8#usize src (by simp)
  obtain ⟨o7, h7, p7⟩ := put128_spec o6 24#usize dst (by simp)
  have c16 : (UScalar.cast .U16 body).val = body.val := by rw [cast16_val]; omega
  have ng : ¬ body > 65535#usize := fun g => by have := (UScalar.lt_equiv _ _).mp g; simp at this; omega
  obtain ⟨o8, h8, p8⟩ := put16_spec o7 4#usize (UScalar.cast .U16 body) (by simp)
  refine ⟨o8.set 6#usize h.protocol, ?_, ?_⟩
  · unfold send6.write_head6
    simp only [hi, hi1, hi2, hi3, bind_ok]
    simp (disch := simp) only [update_ok, bind_ok]
    simp only [o5] at h6
    rw [h6, bind_ok, h7, bind_ok, hext]
    simp only [ng, ↓reduceIte, bind_ok, h8]
  · rw [plain6_octets (Array.repeat 72#usize 0#u8) o6 o7 o8 i1 i3 h.hop_limit h.protocol src dst
      (UScalar.cast .U16 body) p6 p7 p8, c16]
    simp only [octet_eq, i1v, i3v]

end Head

section Offset

theorem and_65528 (x : Nat) (hx : x < 65536) (h8 : x % 8 = 0) : x &&& 65528 = x := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 ^ 3 * q := ⟨x / 8, by omega⟩
  have q13 : q < 8192 := by omega
  rw [show (65528 : Nat) = 2 ^ 3 * (2 ^ 13 - 1) by norm_num]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one]
  by_cases h3 : 3 ≤ i
  · simp only [ge_iff_le, h3, decide_true, Bool.true_and]
    by_cases h16 : i - 3 < 13
    · simp [h16]
    · have big : q < 2 ^ (i - 3) :=
        lt_of_lt_of_le (show q < 2 ^ 13 by norm_num; omega)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [h16, Nat.testBit_lt_two_pow big]
  · simp [h3]

theorem or_low (x f : Nat) (h2 : x % 2 = 0) (hf : f < 2) : x ||| f = x + f := by
  obtain ⟨q, rfl⟩ : ∃ q, x = 2 ^ 1 * q := ⟨x / 2, by omega⟩
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := f) (by omega) q).symm

/-- The offset word `fragment_frame6` writes: the offset (a multiple of
eight below 2^16) with the M flag in its low bit. -/
theorem offset_word (st : U64) (hs : st.val < 65536) (h8 : st.val % 8 = 0) (fl : U16)
    (hf : fl.val < 2) :
    (((UScalar.cast .U16 st) &&& 65528#u16) ||| fl).val = st.val + fl.val := by
  simp only [UScalar.val_or, UScalar.val_and]
  rw [cast16_val, Nat.mod_eq_of_lt hs]
  show (st.val &&& 65528) ||| fl.val = st.val + fl.val
  rw [and_65528 _ hs h8, or_low _ _ (by omega) hf]

end Offset

section Draft

variable {B : Type} (bytes : B → List U8)

/-- A write right after what is already written, into zeros. -/
theorem write_zeros (A xs : List U8) (n : Nat) :
    (A ++ List.replicate n 0#u8).take A.length ++ xs ++
        (A ++ List.replicate n 0#u8).drop (A.length + xs.length) =
      A ++ xs ++ List.replicate (n - xs.length) 0#u8 := by
  rw [List.take_left, List.drop_append, List.drop_replicate, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show A.length + xs.length - A.length = xs.length by omega]


/-- A one-octet write inside what is already written. -/
theorem write_inside (X P R : List U8) (f : Nat) (v : U8) (hf : f < P.length) :
    (X ++ P ++ R).take (X.length + f) ++ [v] ++ (X ++ P ++ R).drop (X.length + f + 1) =
      X ++ P.set f v ++ R := by
  have e1 : (X ++ (P ++ R)).take (X.length + f) = X ++ P.take f := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by omega)]
  have e2 : (X ++ (P ++ R)).drop (X.length + f + 1) = P.drop (f + 1) ++ R := by
    rw [Nat.add_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega)]
  rw [List.append_assoc X P R, e1, e2, List.set_eq_take_append_cons_drop, ite_yes hf]
  simp

set_option maxHeartbeats 4000000 in
/-- A fragment with Per-Fragment headers (`prefixed_frame6`): the whole
fragment in a draft of its own, the IPv6 header with Next Header the
protocol, the body's first `k` octets with the octet at `f` set to 44, the
Fragment header (the octet at `f`, a zero octet, the offset word, the
Identification), then the body's octets from `k + start` to `k + end`. -/
theorem prefixed_frame6_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (first : send.Head)
    (src dst : U128) (next : types.Address) (body : types.Held B) (hb : HeldIn bytes body)
    (plan : send6.Plan6) (start en : U64) (offset : U16) (id : U32)
    (hext : first.ext6 = .Fragment id) (k f : Nat) (pk : plan.«prefix».val = k)
    (pf : plan.field.val = f) (kf : f + 8 ≤ k) (le : start.val ≤ en.val)
    (inside : k + en.val ≤ (held bytes body).length) (hlen : (held bytes body).length ≤ 65535)
    (small : 48 + k + (en.val - start.val) ≤ maxDraft) :
    ∃ fr, send6.prefixed_frame6 inst first src dst next body plan start en offset = ok fr ∧
      FrameIn bytes fr ∧ fr.next_hop = next ∧
      frameBytes bytes fr =
        [UInt8.ofNat (96 + first.tos.val / 16), UInt8.ofNat (first.tos.val % 16 * 16), 0, 0,
          UInt8.ofNat ((k + 8 + (en.val - start.val)) / 256 % 256),
          UInt8.ofNat ((k + 8 + (en.val - start.val)) % 256),
          UInt8.ofNat first.protocol.val, UInt8.ofNat first.hop_limit.val] ++ a16 src ++ a16 dst ++
        ((held bytes body).take k).set f 44 ++
        ([UInt8.ofNat (byteAt (held bytes body) f), 0] ++ natBytes 2 offset.val ++
          natBytes 4 id.val) ++
        slice (held bytes body) (k + start.val) (en.val - start.val) := by
  unfold maxDraft at small
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws body hb
  have sll : sl.length = (held bytes body).length := by
    rw [← slv, octets_length]
  have cp : (UScalar.cast .Usize plan.«prefix»).val = k := by
    rw [cast_usize_small _ (by omega), pk]
  have cf : (UScalar.cast .Usize plan.field).val = f := by
    rw [cast_usize_small _ (by omega), pf]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := en) (y := start) le)
  have iv : i.val = en.val - start.val := hiv.1
  have cd : (UScalar.cast .Usize i).val = en.val - start.val := by
    rw [cast_usize_small _ (by omega), iv]
  generalize hD : en.val - start.val = D at *
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := 48#usize)
    (y := UScalar.cast .Usize plan.«prefix») (by rw [cp]; scalar_tac))
  have i1v : i1.val = 48 + k := by rw [hi1v, cp]; rfl
  obtain ⟨total, htotal, totalv⟩ := ok_of_spec (Usize.add_spec (x := i1)
    (y := UScalar.cast .Usize i) (by rw [cd, i1v]; scalar_tac))
  have tv : total.val = 48 + k + D := by rw [totalv, i1v, cd]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec
    (x := UScalar.cast .Usize plan.«prefix») (y := 8#usize) (by rw [cp]; scalar_tac))
  have i2v : i2.val = k + 8 := by rw [hi2v, cp]; rfl
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := i2)
    (y := UScalar.cast .Usize i) (by rw [cd, i2v]; scalar_tac))
  have i3v : i3.val = k + 8 + D := by rw [hi3v, i2v, cd]
  obtain ⟨ip1, hw, hip1⟩ := write_head6_none_spec ⟨first.source, first.destination,
    first.protocol, first.tos, first.hop_limit, false, 0#u16, 0#u32, Array.repeat 40#usize 0#u8,
    0#usize, send.Ext6.None⟩ src dst i3 rfl (by omega)
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec sl
    (UScalar.cast .Usize plan.field) (by rw [cf]; omega))
  let ip3 := (ip1.set 40#usize i4).set 41#usize 0#u8
  obtain ⟨ip4, h4, p4⟩ := put16_spec ip3 42#usize offset (by simp)
  obtain ⟨ip5, h5, p5⟩ := put32_spec ip4 44#usize id (by simp)
  obtain ⟨d, hd, hdv⟩ := laws.fresh total (by rw [tv]; unfold maxDraft; omega)
  -- The five writes.
  obtain ⟨s, hs, hsv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 40#usize }
      ip5.to_slice (by simp))
  have sv : s.val = ip5.val.take 40 := by rw [hsv.1, Array.val_to_slice]; simp [List.slice]
  have sl40 : s.val.length = 40 := by rw [sv]; simp
  obtain ⟨d1, hd1, hd1v⟩ := laws.write d 0#usize s (by rw [hdv]; simp [Slice.length, sl40, tv]; omega)
  rw [hdv] at hd1v
  simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.nil_append,
    Slice.length, sl40, Nat.zero_add, List.drop_replicate] at hd1v
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := UScalar.cast .Usize plan.«prefix» } sl
      (by show (UScalar.cast .Usize plan.«prefix»).val ≤ sl.length; rw [cp, sll]; omega))
  have s1v : s1.val = sl.val.take k := by rw [hs1v.1, cp]; simp [List.slice]
  have s1l : s1.val.length = k := by rw [s1v]; simp [Slice.length] at sll; simp; omega
  obtain ⟨d2, hd2, hd2v⟩ := laws.write d1 40#usize s1
    (by rw [hd1v]; simp [Slice.length, s1l, sl40, tv]; omega)
  rw [hd1v, show (40#usize : Usize).val = s.val.length by rw [sl40]; rfl, Slice.length,
    write_zeros] at hd2v
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := 40#usize)
    (y := UScalar.cast .Usize plan.field) (by rw [cf]; scalar_tac))
  have i5v : i5.val = 40 + f := by rw [hi5v, cf]; rfl
  have s2v : (Array.make 1#usize [44#u8]).to_slice.val = [44#u8] := by
    simp [Array.val_to_slice, Array.make]
  obtain ⟨d3, hd3, hd3v⟩ := laws.write d2 i5 (Array.make 1#usize [44#u8]).to_slice
    (by rw [hd2v]; simp [Slice.length, s2v, s1l, sl40, i5v]; omega)
  rw [hd2v, Slice.length, s2v, i5v, show 40 + f = s.val.length + f by rw [sl40],
    show [44#u8].length = 1 from rfl, write_inside _ _ _ _ _ (by rw [s1l]; omega)] at hd3v
  obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := 40#usize)
    (y := UScalar.cast .Usize plan.«prefix») (by rw [cp]; scalar_tac))
  have i6v : i6.val = 40 + k := by rw [hi6v, cp]; rfl
  obtain ⟨s3, hs3, hs3v⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := 40#usize, «end» := 48#usize } ip5.to_slice (by simp) (by simp))
  have s3v : s3.val = (ip5.val.drop 40).take 8 := by
    rw [hs3v.1, Array.val_to_slice]; simp [List.slice]
  have s3l : s3.val.length = 8 := by rw [s3v]; simp
  have setl : (s1.val.set f 44#u8).length = k := by rw [List.length_set, s1l]
  obtain ⟨d4, hd4, hd4v⟩ := laws.write d3 i6 s3
    (by rw [hd3v]; simp [Slice.length, s3l, setl, sl40, i6v]; omega)
  rw [hd3v, Slice.length, i6v, show 40 + k = (s.val ++ s1.val.set f 44#u8).length by
      simp [sl40, setl], write_zeros] at hd4v
  have c7 : (UScalar.cast .Usize start).val = start.val := cast_usize_small _ (by omega)
  obtain ⟨fr, hfr, hfrv⟩ := ok_of_spec (Usize.add_spec
    (x := UScalar.cast .Usize plan.«prefix») (y := UScalar.cast .Usize start)
    (by rw [cp, c7]; scalar_tac))
  have frv : fr.val = k + start.val := by rw [hfrv, cp, c7]
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Usize.add_spec (x := fr)
    (y := UScalar.cast .Usize i) (by rw [frv, cd]; scalar_tac))
  have i8v : i8.val = k + start.val + D := by rw [hi8v, frv, cd]
  obtain ⟨s4, hs4, hs4v⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := fr, «end» := i8 } sl (by show fr.val ≤ i8.val; omega)
      (by show i8.val ≤ sl.length; rw [i8v, sll]; omega))
  have s4v : s4.val = (sl.val.drop (k + start.val)).take D := by
    rw [hs4v.1, frv, i8v]; simp [List.slice]
  have s4l : s4.val.length = D := by rw [s4v]; simp [Slice.length] at sll; simp; omega
  obtain ⟨d5, hd5, hd5v⟩ := laws.write d4 i1 s4
    (by rw [hd4v]; simp only [List.length_append, List.length_replicate, Slice.length, s4l, s3l,
      setl, sl40, i1v, tv]; omega)
  rw [hd4v, Slice.length, i1v, show 48 + k = (s.val ++ s1.val.set f 44#u8 ++ s3.val).length by
      simp [sl40, setl, s3l]; omega, write_zeros] at hd5v
  rw [show total.val - 40 - s1.val.length - s3.val.length - s4.val.length = 0 by
    rw [tv, s1l, s3l, s4l]; omega, List.replicate_zero, List.append_nil] at hd5v
  obtain ⟨t, ht, htv⟩ := laws.finish d5
  have tlen : (bytes t).length = total.val := by
    rw [htv, hd5v]; simp only [List.length_append, List.length_set, sl40, s1l, s3l, s4l]; omega
  refine ⟨⟨next, Array.repeat 72#usize 0#u8, 0#u8, ⟨t, ⟨0#usize, total⟩⟩⟩, ?_,
    ⟨by simp, by simp [HeldIn, tlen]⟩, rfl, ?_⟩
  · unfold send6.prefixed_frame6
    simp only [lift, bind_ok, hi, hi1, htotal, hsl, hi2, hi3]
    rw [hw]
    simp
    simp (disch := simp) only [hi4, update_ok, bind_ok, hext]
    simp only [ip3] at h4
    rw [h4, bind_ok, h5, bind_ok]
    simp only [Array.index_SliceIndexRangeToUsizeSlice, Array.index_SliceIndexRangeUsizeSlice,
      core.slice.index.Slice.index, hd, hs, hd1, hs1, hd2, hi5, hd3, hi6, hs3, hd4, hfr, hi8, hs4,
      hd5, ht, bind_ok]
  · -- The octets.
    have oa : ∀ a b : List U8, octets (a ++ b) = octets a ++ octets b :=
      fun a b => List.map_append ..
    have otake : ∀ (a : List U8) (n : Nat), octets (a.take n) = (octets a).take n :=
      fun a n => List.map_take ..
    have odrop : ∀ (a : List U8) (n : Nat), octets (a.drop n) = (octets a).drop n :=
      fun a n => List.map_drop ..
    have head40 : octets s.val = [UInt8.ofNat (96 + first.tos.val / 16),
        UInt8.ofNat (first.tos.val % 16 * 16), 0, 0, UInt8.ofNat ((k + 8 + D) / 256 % 256),
        UInt8.ofNat ((k + 8 + D) % 256), UInt8.ofNat first.protocol.val,
        UInt8.ofNat first.hop_limit.val] ++ a16 src ++ a16 dst := by
      rw [sv, otake, take40_put p5 (by simp), take40_put p4 (by simp)]
      simp only [ip3]
      rw [take40_set _ _ _ (by simp) (by simp), take40_set _ _ _ (by simp) (by simp), hip1, i3v]
    have frag : octets s3.val = [octet i4, 0] ++ natBytes 2 offset.val ++ natBytes 4 id.val := by
      rw [s3v, otake, odrop]
      exact frag8_octets ip1 ip4 ip5 i4 offset id
        (show Put ((ip1.set 40#usize i4).set 41#usize 0#u8).val ip4.val 42 2 offset.val from p4)
        (show Put ip4.val ip5.val 44 4 id.val from p5)
    have i4b : octet i4 = UInt8.ofNat (byteAt (held bytes body) f) := by
      have lt : (UScalar.cast .Usize plan.field).val < sl.val.length := by
        rw [cf]; simp only [Slice.length] at sll; omega
      rw [← slv, hi4v]
      simp only [byteAt, octets, List.getElem?_map, ← cf, List.getElem?_eq_getElem lt,
        Option.map_some, Option.getD_some, octet_toNat, octet_eq]
      rw [u8_ofNat_toNat, Nat.mod_eq_of_lt (by scalar_tac)]
    have whole : ((bytes t).drop (0#usize : Usize).val).take (total.val - (0#usize : Usize).val) =
        bytes t := by
      rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.sub_zero,
        List.take_of_length_le (le_of_eq tlen)]
    show octets ((Array.repeat 72#usize 0#u8).val.take (0#u8 : U8).val) ++
      octets (((bytes t).drop (0#usize : Usize).val).take (total.val - (0#usize : Usize).val)) = _
    rw [whole, show (0#u8 : U8).val = 0 from rfl, List.take_zero, htv, hd5v,
      show octets [] = [] from rfl, List.nil_append]
    simp only [oa]
    rw [head40, octets_set, frag, i4b,
      s1v, otake, slv, s4v, otake, odrop, slv]
    simp only [List.append_assoc, slice]
    rfl

end Draft

section Frame

variable {B : Type} (bytes : B → List U8)

theorem nb2_word (x : Nat) : natBytes 2 x = [UInt8.ofNat (x / 256 % 256), UInt8.ofNat (x % 256)] := by
  rw [nb2_eq]; simp

set_option maxHeartbeats 4000000 in
/-- Frame `j` of a send's plan (`fragment_frame6`, no ICMP header) holds the
planned fragment `fragment6Packet`: the plan's Per-Fragment headers, its
offset and M flag, the Identification of the Fragment header in `first`,
and the piece from `j * chunk` to its end. -/
theorem fragment_frame6_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (first : send.Head)
    (next : types.Address) (body : types.Held B) (hb : HeldIn bytes body) (plan : send6.Plan6)
    (j : U64) (src dst : U128) (id : U32) (hs : first.source = .V6 src)
    (hd : first.destination = .V6 dst) (hext : first.ext6 = .Fragment id)
    (req : IpSpec.Send) (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = first.tos.val) (rproto : req.protocol = first.protocol.val)
    (rpay : req.payload = held bytes body) (k f C c : Nat) (pk : plan.«prefix».val = k)
    (pf : plan.field.val = f) (pc : plan.chunk.val = C) (pn : plan.count.val = c)
    (kf : (k = 0 ∧ f = 0) ∨ f + 8 ≤ k) (hj : j.val < c)
    (hlen : (held bytes body).length ≤ 65535) (pl : k + plan.length.val = (held bytes body).length)
    (st en : Nat) (hst : st = j.val * C)
    (hen : en = if j.val + 1 = c then plan.length.val else (j.val + 1) * C)
    (lt : st < en) (le : en ≤ plan.length.val) (st8 : st % 8 = 0)
    (small : 48 + k + (en - st) ≤ 65575) :
    ∃ fr, send6.fragment_frame6 inst first next none body plan j = ok fr ∧ FrameIn bytes fr ∧
      fr.next_hop = next ∧
      frameBytes bytes fr = fragment6Packet req first.hop_limit.val k f id.val st en
        (decide (j.val + 1 < c)) := by
  have cL : plan.length.val ≤ 65535 := by omega
  -- The piece's start and end, and the offset word.
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.mul_spec (x := j) (y := plan.chunk) (by
    have : j.val * C ≤ 65535 := by omega
    rw [pc]; scalar_tac))
  have av : a.val = st := by rw [hav, pc, hst]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := j) (y := 1#u64) (by scalar_tac))
  have iv : i.val = j.val + 1 := by simpa using hiv
  obtain ⟨b, hb', bv⟩ : ∃ b : U64, send6.Plan6.«end» plan j = ok b ∧ b.val = en := by
    unfold send6.Plan6.«end»
    rw [hi, bind_ok]
    by_cases last : j.val + 1 = c
    · have e : i = plan.count := UScalar.eq_of_val_eq (by rw [iv, pn, last])
      refine ⟨plan.length, by simp [e], ?_⟩
      rw [hen, ite_yes last]
    · have ne : ¬ i = plan.count := fun e => last (by rw [← pn, ← e, iv])
      obtain ⟨p, hp, hpv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := plan.chunk) (by
        have : (j.val + 1) * C ≤ 65535 := by rw [hen, ite_no last] at le; omega
        rw [iv, pc]; scalar_tac))
      refine ⟨p, by simp [ne, hp], ?_⟩
      rw [hpv, iv, pc, hen, ite_no last]
  obtain ⟨fl, hfl, flv⟩ : ∃ fl : U16,
      (if i < plan.count then ok 1#u16 else ok 0#u16 : Result U16) = ok fl ∧
        fl.val = if decide (j.val + 1 < c) then 1 else 0 := by
    by_cases m : j.val + 1 < c
    · have : i < plan.count := (UScalar.lt_equiv _ _).mpr (by rw [iv, pn]; exact m)
      exact ⟨1#u16, by simp [this], by simp [m]⟩
    · have : ¬ i < plan.count := fun h => m (by have := (UScalar.lt_equiv _ _).mp h; omega)
      exact ⟨0#u16, by simp [this], by simp [m]⟩
  have offv : (((UScalar.cast .U16 a) &&& 65528#u16) ||| fl).val =
      st + if decide (j.val + 1 < c) then 1 else 0 := by
    rw [offset_word a (by omega) (by rw [av]; exact st8) fl (by rw [flv]; split <;> omega), av,
      flv]
  unfold send6.fragment_frame6
  simp only [send6.Plan6.start, ha, hb', hi, hs, hd, bind_ok, hfl, lift]
  show ∃ fr, (if plan.«prefix» > 0#u64 then send6.prefixed_frame6 inst first src dst next body plan
      a b ((UScalar.cast .U16 a &&& 65528#u16) ||| fl) else _) = ok fr ∧ _
  by_cases pre : k = 0
  swap
  · -- Per-Fragment headers: the frame of its own.
    have kpos : plan.«prefix» > 0#u64 := (UScalar.lt_equiv _ _).mpr (by rw [pk]; simp; omega)
    rw [ite_yes kpos]
    have kf' : f + 8 ≤ k := by omega
    obtain ⟨fr, run, fin, nx, octs⟩ := prefixed_frame6_spec bytes inst laws first src dst next
      body hb plan a b ((UScalar.cast .U16 a &&& 65528#u16) ||| fl) id hext k f pk pf kf' (by omega) (by rw [bv]; omega) hlen
      (by unfold maxDraft; rw [av, bv]; omega)
    refine ⟨fr, run, fin, nx, ?_⟩
    rw [octs, av, bv, nb2_word, offv]
    unfold fragment6Packet
    simp only [rs, rd, rtos, rproto, rpay, pre, ↓reduceIte, List.cons_append, List.nil_append]
  · -- No Per-Fragment headers: the head written inline and a span of the body.
    have npos : ¬ plan.«prefix» > 0#u64 := fun g => by
      have := (UScalar.lt_equiv _ _).mp g; simp at this; omega
    rw [ite_no npos]
    subst pre
    have f0 : f = 0 := by omega
    subst f0
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.sub_spec (x := b) (y := a) (by omega))
    have c4 : (UScalar.cast .Usize i3).val = en - st := by
      rw [cast_usize_small _ (by omega), hi3v.1, av, bv]
    obtain ⟨h1, hw, hhead⟩ := write_head6_frag_spec first src dst (UScalar.cast .Usize i3) id hext
      (by omega)
    obtain ⟨h2, hp2, pp2⟩ := put16_spec h1 42#usize ((UScalar.cast .U16 a &&& 65528#u16) ||| fl)
      (by simp)
    have h48 := hhead _ h2 pp2
    obtain ⟨z1, hz1, z1v⟩ := sat_sub_spec a 0#u64
    obtain ⟨z2, hz2, z2v⟩ := sat_sub_spec b 0#u64
    simp only [show (0#u64 : U64).val = 0 from rfl, Nat.sub_zero, av, bv] at z1v z2v
    obtain ⟨t, i7, i9, ht, h7, h9, hin, hheld⟩ := body_part bytes inst laws body hb z1 z2
      (by omega) (by rw [z2v]; omega) (by omega)
    have c5 : (UScalar.cast .U8 (48#usize : Usize)).val = 48 := by
      rw [cast_u8_small _ (by simp)]; rfl
    refine ⟨⟨next, h2, UScalar.cast .U8 (48#usize : Usize), ⟨t, ⟨i7, i9⟩⟩⟩, ?_,
      ⟨by rw [c5]; omega, hin⟩, rfl, ?_⟩
    · simp only [hi3, lift, bind_ok, hw, hp2, hz1, hz2, ht, h7, h9]
      simp
      rw [hp2, bind_ok]
    · show octets (h2.val.take (UScalar.cast .U8 (48#usize : Usize)).val) ++ held bytes _ = _
      rw [c5, hheld, z1v, z2v, octets, List.map_take, ← octets, h48, c4, nb2_word, offv]
      unfold fragment6Packet
      simp only [rs, rd, rtos, rproto, rpay, ite_yes, List.take_zero, List.set_nil,
        List.append_nil, Nat.zero_add]
      simp only [List.append_assoc, List.cons_append, List.singleton_append]
      rw [show en - st + 8 = 8 + (en - st) by omega]
      rfl

end Frame

end IpRust

#print axioms IpRust.write_head6_frag_spec
#print axioms IpRust.write_head6_none_spec
#print axioms IpRust.offset_word
#print axioms IpRust.prefixed_frame6_spec
#print axioms IpRust.fragment_frame6_spec
