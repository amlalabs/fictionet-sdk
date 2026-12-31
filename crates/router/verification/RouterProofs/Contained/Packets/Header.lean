import RouterAcceptance.Packets
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Effect.Header.Read
import RouterProofs.Effect.Header.MayBeCut
import RouterProofs.Effect.Options.Fault
import Ipv4Decode
import Ipv6Write
import CodecMeaning.Checksum.Folding
import FictionetRouter.Groups.cuts_seal
import FictionetRouter.Groups.cuts_blank_options_loop
import CodecMeaning.Checksum.Internet
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.Valid
import Library

/-! # Reading IPv4 and IPv6 packet headers

Semantic specifications for `header.{ipv4_header_len, header4, may_be_cut,
read4, read6, read}` against `RouterAccept.{IsV4, Whole, source, destination,
headerLength, body, Holds}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open FictionetSpec.Ip FictionetSpec.Ip.Witness

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## `cuts.seal` -> `RouterAccept.Holds` -/

private theorem setSlice_eq (l w : List U8) (a : Nat) (h : a + w.length ≤ l.length) :
    l.setSlice! a w = l.take a ++ w ++ l.drop (a + w.length) := by
  simp [List.setSlice!, Nat.min_eq_left (by omega : w.length ≤ l.length - a)]

private theorem u16_to_be_bytes_beNat (x : U16) :
    Wire.beNat (core.num.U16.to_be_bytes x).val = x.val := by
  have digits := core.num.U16.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at digits
  have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
    rw [List.map_map]
    exact List.map_id _
  rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
  rw [BitVec.fromLEBytes_toLEBytes (w := 16) (by decide)]
  rfl

private theorem onesSum_written (A B : List U8) (hA : A.length % 2 = 0) (c0 c1 : U8)
    (hc : c0.val * 256 + c1.val = Wire.internetChecksum (A ++ [0#u8, 0#u8] ++ B)) :
    Wire.onesSum (A ++ [c0, c1] ++ B) = 65535 := by
  unfold Wire.internetChecksum Wire.onesSum at hc
  unfold Wire.onesSum
  rw [List.append_assoc, Wire.words16_sum_append _ _ hA,
    Wire.words16_sum_append [c0, c1] B (by simp)]
  rw [List.append_assoc, Wire.words16_sum_append _ _ hA,
    Wire.words16_sum_append [0#u8, 0#u8] B (by simp)] at hc
  simp only [Wire.words16, List.sum_cons, List.sum_nil] at hc ⊢
  have z : (0#u8 : U8).val = 0 := by decide
  rw [z] at hc
  generalize (Wire.words16 A).sum = a at hc ⊢
  generalize (Wire.words16 B).sum = b at hc ⊢
  rw [Wire.foldCarries_eq] at hc ⊢
  split_ifs at hc ⊢ <;> omega

/-- `cuts.seal` preserves the header length and every octet outside 10..12, and
produces a header whose RFC 1071 checksum holds. -/
theorem seal_holds_spec (header : Slice U8) (h12 : 12 ≤ header.length) :
    cuts.seal header ⦃ out =>
      out.length = header.length ∧
      (∀ i < header.length, i ≠ 10 → i ≠ 11 → out.val[i]! = header.val[i]!) ∧
      RouterAccept.Holds out.val ⦄ := by
  have hlen_val : header.val.length = header.length := rfl
  unfold cuts.seal
  step as ⟨s, back, hs, hsl, hback⟩
  simp only [lift, bind_ok]
  have hrep : (Array.to_slice (Array.repeat 2#usize 0#u8)).val = [0#u8, 0#u8] := by
    rw [Array.val_to_slice, Array.repeat_val]
    rfl
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (Array.repeat 2#usize 0#u8))
    (by simp [hsl, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  have h1val : (back s2).val = header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12 := by
    rw [hback s2, Slice.setSlice!_val, hs2, hrep]
    exact setSlice_eq header.val [0#u8, 0#u8] 10 (by simp; omega)
  have h1len : (back s2).length = header.length := by
    show (back s2).val.length = header.val.length
    rw [h1val]; simp; omega
  step with CodecMeaning.internet_spec (back s2) as ⟨sum, hsum⟩
  step as ⟨s3, back1, hs3, hsl1, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3
    (Array.to_slice (core.num.U16.to_be_bytes sum))
    (by simp [hsl1, Array.to_slice, Slice.length]) as ⟨s5, hs5⟩
  have hbe_len : (core.num.U16.to_be_bytes sum).val.length = 2 :=
    (core.num.U16.to_be_bytes sum).property
  have hbe_nat : Wire.beNat (core.num.U16.to_be_bytes sum).val = sum.val :=
    u16_to_be_bytes_beNat sum
  match hbe : (core.num.U16.to_be_bytes sum).val, hbe_len with
  | [c0, c1], _ =>
    have hc_sum : c0.val * 256 + c1.val = Wire.internetChecksum
        (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12) := by
      rw [hbe] at hbe_nat
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hbe_nat
      rw [← h1val, ← hsum]
      exact hbe_nat
    have h2val : (back1 s5).val = header.val.take 10 ++ [c0, c1] ++ header.val.drop 12 := by
      rw [hback1 s5, Slice.setSlice!_val, hs5, Array.val_to_slice, hbe]
      rw [setSlice_eq (back s2).val [c0, c1] 10 (by show 10 + 2 ≤ (back s2).length; omega)]
      rw [h1val]
      have ht10 : (header.val.take 10).length = 10 := by simp; omega
      have ht10_eq : (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).take 10 =
          header.val.take 10 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hd12_eq : (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).drop 12 =
          header.val.drop 12 := by
        have ht12 : (header.val.take 10 ++ [0#u8, 0#u8]).length = 12 := by simp [ht10]
        rw [List.drop_append_of_le_length (by omega), ← ht12, List.drop_length, List.nil_append]
      rw [ht10_eq, show 10 + [c0, c1].length = 12 from rfl, hd12_eq]
    have hout_len : (back1 s5).length = header.length := by
      show (back1 s5).val.length = header.val.length
      rw [h2val]; simp; omega
    refine ⟨hout_len, ?_, ?_⟩
    · intro i hi h10 h11
      have hi_out : i < (back1 s5).val.length := by show i < (back1 s5).length; omega
      rw [getElem!_pos (back1 s5).val i hi_out, getElem!_pos header.val i hi]
      have ht10 : (header.val.take 10).length = 10 := by simp; omega
      have ht12 : (header.val.take 10 ++ [c0, c1]).length = 12 := by simp [ht10]
      by_cases hlt10 : i < 10
      · simp only [h2val, List.append_assoc,
          List.getElem_append_left (by omega : i < (header.val.take 10).length),
          List.getElem_take]
      · simp only [h2val,
          List.getElem_append_right (by omega : (header.val.take 10 ++ [c0, c1]).length ≤ i),
          ht12, List.getElem_drop]
        congr 1; omega
    · unfold RouterAccept.Holds
      rw [h2val]
      exact onesSum_written (header.val.take 10) (header.val.drop 12)
        (by simp; omega) c0 c1 hc_sum

/-- `cuts.seal` leaves the IPv4 options area (from octet 20 onward) unchanged. -/
theorem seal_preserves_drop20 (header out : Slice U8)
    (hlen : out.length = header.length)
    (hsame : ∀ i < header.length, i ≠ 10 → i ≠ 11 → out.val[i]! = header.val[i]!) :
    out.val.drop 20 = header.val.drop 20 := by
  have hlen_val : header.val.length = header.length := rfl
  apply List.ext_getElem
  · simp only [List.length_drop]; exact congrArg (· - 20) hlen
  · intro i hi1 hi2
    simp only [List.getElem_drop]
    have hlt : 20 + i < header.length := by simp only [List.length_drop] at hi2; omega
    have hlt_out : 20 + i < out.val.length := by show 20 + i < out.length; omega
    have := hsame (20 + i) hlt (by omega) (by omega)
    rw [getElem!_pos out.val (20 + i) hlt_out, getElem!_pos header.val (20 + i) hlt] at this
    exact this

/-! ## Option framing and `cuts.blank_options` -> `RouterAccept.Options none true` -/

/-- Structural framing of an IPv4 options area: every multi-octet option before
any End of Option List has a length octet of at least 2 that fits inside the
remaining octets. -/
def OptionsFramed : List U8 → Prop
  | [] => True
  | b :: rest =>
    if b.val = 0 then True
    else if b.val = 1 then OptionsFramed rest
    else
      match rest with
      | [] => False
      | len :: tail =>
        2 ≤ len.val ∧ len.val - 2 ≤ tail.length ∧ OptionsFramed (tail.drop (len.val - 2))
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- `OptionsFramed` matches error-free framing in `rfc/ip`. -/
theorem optionsFramed_iff_frame_error_none (opts : List U8) :
    ∀ pos, OptionsFramed opts ↔
      (FictionetSpec.Ip.frameIpv4Options pos (RouterAccept.spec opts)).error = none := by
  generalize hk : opts.length = k
  induction k using Nat.strong_induction_on generalizing opts with
  | _ k ih =>
    subst hk
    intro pos
    match opts with
    | [] =>
      unfold OptionsFramed RouterAccept.spec
      simp [FictionetSpec.Ip.frameIpv4Options]
    | b :: rest =>
      have hb : (⟨b.bv⟩ : UInt8).toNat = b.val := rfl
      unfold OptionsFramed
      rw [RouterAccept.spec, List.map_cons, FictionetSpec.Ip.frameIpv4Options.eq_def]
      simp only [hb]
      by_cases h0 : b.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : b.val = 1
        · simp only [h1, ↓reduceIte]
          exact ih rest.length (by simp) rest rfl (pos + 1)
        · simp only [h1, ↓reduceIte]
          match rest with
          | [] => simp
          | len :: tail =>
            have hlen_eq : (⟨len.bv⟩ : UInt8).toNat = len.val := rfl
            simp only [List.map_cons, hlen_eq, List.length_map]
            by_cases hbad : len.val < 2 ∨ len.val - 2 > tail.length
            · simp only [hbad, ↓reduceIte, reduceCtorEq, iff_false]; omega
            · simp only [hbad, ↓reduceIte]
              have hdrop : (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) tail).drop (len.val - 2) =
                  RouterAccept.spec (tail.drop (len.val - 2)) := by
                simp [RouterAccept.spec, List.map_drop]
              rw [hdrop]
              have hrec := ih (tail.drop (len.val - 2)).length (by simp; omega)
                (tail.drop (len.val - 2)) rfl (pos + len.val)
              constructor
              · intro h; exact hrec.mp h.2.2
              · intro h; exact ⟨by omega, by omega, hrec.mpr h⟩

theorem sourceRoutesOkFrom_to_optionsFramed (header : Slice U8) (j : Nat)
    (hok : RouterProofs.Effect.Options.SourceRoutesOkFrom header j) :
    OptionsFramed (header.val.drop j) := by
  have hlen_val : header.val.length = header.length := rfl
  generalize hk : header.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold RouterProofs.Effect.Options.SourceRoutesOkFrom at hok
    by_cases hj : j < header.length
    · simp only [hj, ↓reduceDIte] at hok
      have hdrop : header.val.drop j = header.val[j]! :: header.val.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hj, getElem!_pos header.val j hj]
      rw [hdrop]
      unfold OptionsFramed
      by_cases h0 : header.val[j]!.val = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte] at hok ⊢
        by_cases h1 : header.val[j]!.val = 1
        · simp only [h1, ↓reduceIte] at hok ⊢
          exact ih (header.length - (j + 1)) (by omega) (j + 1) hok rfl
        · simp only [h1, ↓reduceIte] at hok ⊢
          obtain ⟨h1lt, h2, hfit, _, hrest⟩ := hok
          have hdrop1 : header.val.drop (j + 1) =
              header.val[j + 1]! :: header.val.drop (j + 2) := by
            rw [List.drop_eq_getElem_cons h1lt, getElem!_pos header.val (j + 1) h1lt]
          rw [hdrop1]
          refine ⟨h2, by simp only [List.length_drop]; omega, ?_⟩
          have hdd : (header.val.drop (j + 2)).drop (header.val[j + 1]!.val - 2) =
              header.val.drop (j + header.val[j + 1]!.val) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hdd]
          exact ih (header.length - (j + header.val[j + 1]!.val)) (by omega) _ (hrest h2) rfl
    · have hnil : header.val.drop j = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]; unfold OptionsFramed; trivial

theorem optionsOkFrom_to_optionsFramed (header : Slice U8) (j : Nat)
    (hok : RouterProofs.Effect.Options.OptionsOkFrom header j) :
    OptionsFramed (header.val.drop j) :=
  sourceRoutesOkFrom_to_optionsFramed header j
    (RouterProofs.Effect.Options.optionsOkFrom_to_sourceRoutesOkFrom header j hok)



/-! ## Slice and octet helpers -/

/-- The octets of a `header.Seen` produced by `header.read` match the packet
fields of `RouterAccept`. -/
structure SeenSpec (bytes : Slice U8) (seen : header.Seen) : Prop where
  valid : RouterProofs.Effect.Header.ValidSeen seen
  prefix_of : seen.octets.val <+: bytes.val
  whole : Whole seen.octets.val
  source_eq : addrOctets seen.source = source seen.octets.val
  dest_eq : addrOctets seen.destination = destination seen.octets.val
  hops_eq : seen.hops.val =
    if IsV4 seen.octets.val then byte seen.octets.val 8 else byte seen.octets.val 7
  is_v4_iff : IsV4 seen.octets.val ↔ (addrOctets seen.source).length = 4
  v4_checksum : IsV4 seen.octets.val → Holds (seen.octets.val.take (headerLength seen.octets.val))
  is_plain_eq : seen.is_plain =
    if IsV4 seen.octets.val then decide (headerLength seen.octets.val = 20) else true
  v4_fault_eq : IsV4 seen.octets.val →
    ∀ hdr, header.header4 seen.octets = ok hdr → options.fault hdr = ok seen.fault
  v6_fault_none : ¬ IsV4 seen.octets.val → seen.fault = none

private theorem part_four_eq {l : Octets} {i : Nat} (h : i + 4 ≤ l.length) :
    part l i 4 = [l[i]!, l[i + 1]!, l[i + 2]!, l[i + 3]!] := by
  have hlen : (part l i 4).length = 4 := by
    simp [part, List.length_take, List.length_drop]; omega
  apply List.ext_getElem (by simp [hlen])
  intro k hk1 _
  have hk4 : k < 4 := by omega
  simp only [part, List.getElem_take, List.getElem_drop]
  match k, hk4 with
  | 0, _ => simp [getElem!_pos l i (by omega)]
  | 1, _ => simp [getElem!_pos l (i + 1) (by omega)]
  | 2, _ => simp [getElem!_pos l (i + 2) (by omega)]
  | 3, _ => simp [getElem!_pos l (i + 3) (by omega)]
  | _ + 4, h => exact absurd h (by omega)

private theorem part_succ {l : Octets} {i n : Nat} (h : i + n < l.length) :
    part l i (n + 1) = part l i n ++ [l[i + n]!] := by
  unfold part
  have hlt : n < (l.drop i).length := by simp [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hlt, List.getElem_drop, getElem!_pos l (i + n) h]

private theorem spec_beNat_eq_wire_beNat (l : Octets) (i n : Nat) (h : i + n ≤ l.length) :
    FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n = Wire.beNat (part l i n) := by
  induction n with
  | zero => simp [FictionetSpec.Ip.beNat, part, Wire.beNat]
  | succ n ih =>
    have hlt : i + n < l.length := by omega
    rw [FictionetSpec.Ip.beNat, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change FictionetSpec.Ip.beNat (l.map fun x => UInt8.ofBitVec x.bv) i n * 256 +
      byteAt (l.map fun x => UInt8.ofBitVec x.bv) (i + n) = _
    rw [ih (by omega), Ipv6Write.byteAt_w l (i + n) hlt, part_succ hlt, Wire.beNat_append_byte]

private theorem toWire_map_u8 (l : Octets) :
    FictionetSpec.Ip.toWire (l.map fun x => UInt8.ofBitVec x.bv) = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp only [FictionetSpec.Ip.toWire, List.map_cons] at ih ⊢
    exact congrArg (b :: ·) ih

private theorem byte_take {l : Octets} {k i : Nat} (hi : i < k) (hk : k ≤ l.length) :
    byte (l.take k) i = byte l i := by
  have h1 : i < (l.take k).length := by simp [List.length_take]; omega
  rw [byte_eq_getElem h1, byte_eq_getElem (by omega), List.getElem_take]

private theorem part_take {l : Octets} {k i n : Nat} (h : i + n ≤ k) :
    part (l.take k) i n = part l i n := by
  unfold part
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-! ## Header helpers -/

theorem ipv4_header_len_eq (p : Slice U8) (h0 : 0 < p.length) (hv4 : IsV4 p.val) :
    header.ipv4_header_len p ⦃ n => n.val = headerLength p.val ∧ n.val ≤ 60 ⦄ := by
  apply WP.spec_mono (RouterProofs.Effect.Header.ipv4_header_len_spec p h0)
  intro n ⟨hn, h60⟩
  refine ⟨?_, h60⟩
  simp only [hn, headerLength, hv4, ↓reduceIte, byte_eq_getElem! h0]

theorem header4_eq (p : Slice U8) (h0 : 0 < p.length) (hv4 : IsV4 p.val)
    (hle : headerLength p.val ≤ p.length) :
    header.header4 p ⦃ s =>
      s.length = headerLength p.val ∧ s.length ≤ 60 ∧ s.val = p.val.take (headerLength p.val) ⦄ := by
  have hhl : (p.val[0]!.val % 16) * 4 = headerLength p.val := by
    simp only [headerLength, hv4, ↓reduceIte, byte_eq_getElem! h0]
  apply WP.spec_mono (RouterProofs.Effect.Header.header4_spec p h0 (by rw [hhl]; exact hle))
  intro s ⟨hsl, h60, hval⟩
  rw [hhl] at hsl
  exact ⟨hsl, h60, by rw [hval, hsl]⟩

theorem may_be_cut_semantic (p : Slice U8) (h7 : 7 ≤ p.length) :
    ∃ b, header.may_be_cut p = ok b ∧
      (b = true ↔ IsV4 p.val ∧ pair p.val 6 / 0x4000 % 2 = 0) := by
  unfold header.may_be_cut
  have h0 : Slice.index_usize p 0#usize = ok p.val[0]! := by
    obtain ⟨v, hv, hveq⟩ := Library.ok_of_spec (Slice.index_usize_spec p 0#usize (by scalar_tac))
    rw [hv, hveq, getElem!_pos p.val 0 (by show 0 < p.length; omega)]
    congr 1
  have h6 : Slice.index_usize p 6#usize = ok p.val[6]! := by
    obtain ⟨v, hv, hveq⟩ := Library.ok_of_spec (Slice.index_usize_spec p 6#usize (by scalar_tac))
    rw [hv, hveq, getElem!_pos p.val 6 (by show 6 < p.length; omega)]
    congr 1
  obtain ⟨ver, hver, hver_v, _⟩ :=
    Library.ok_of_spec (U8.ShiftRight_IScalar_spec p.val[0]! 4#i32 (by decide) (by decide))
  refine ⟨_, by simp only [h0, hver, h6, lift, Std.bind_ok]; rfl, ?_⟩
  have hb0 : byte p.val 0 = p.val[0]!.val := byte_eq_getElem! (by show 0 < p.length; omega)
  have hb6 : byte p.val 6 = p.val[6]!.val := byte_eq_getElem! (by show 6 < p.length; omega)
  have hsh : ver.val = byte p.val 0 / 16 := by
    rw [hver_v, hb0, Nat.shiftRight_eq_div_pow]; rfl
  have hlt7 : byte p.val (6 + 1) < 256 := (p.val.getD (6 + 1) 0#u8).hBounds
  have hdiv : pair p.val 6 / 0x4000 % 2 = byte p.val 6 / 64 % 2 := by
    unfold pair
    omega
  have h64 : (p.val[6]! &&& 64#u8) = 0#u8 ↔ byte p.val 6 / 64 % 2 = 0 := by
    have hv : (p.val[6]! &&& 64#u8).val = p.val[6]!.val &&& 64 := by rw [UScalar.val_and]; rfl
    rw [hb6]
    constructor
    · intro heq
      have htb := congrArg (fun n => n.testBit 6) (by rw [← hv, heq]; rfl : p.val[6]!.val &&& 64 = 0)
      rw [Nat.testBit_and, show (64 : Nat).testBit 6 = true by decide, Bool.and_true,
        Nat.zero_testBit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
      omega
    · intro hmod
      apply UScalar.eq_of_val_eq
      rw [hv]; change p.val[6]!.val &&& 64 = 0
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
      by_cases hi : i = 6
      · subst hi
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false (by omega), Bool.false_and]
      · rw [show (64 : Nat) = 2 ^ 6 by decide, Nat.testBit_two_pow, decide_eq_false (Ne.symm hi),
          Bool.and_false]
  simp only [Bool.and_eq_true, decide_eq_true_eq, IsV4, hdiv, h64]
  constructor
  · rintro ⟨hv, hbit⟩
    exact ⟨by rw [← hsh, hv]; rfl, hbit⟩
  · rintro ⟨hv, hbit⟩
    exact ⟨UScalar.eq_of_val_eq (by rw [hsh, hv]; rfl), hbit⟩

/-! ## `header.read4` -/

private theorem agrees_ok_or_option_facts (p : Slice U8)
    (r : core.result.Result fictionet_proto_ip.ipv4.Header fictionet_proto_ip.ipv4.Error)
    (hag : Ipv4Decode.Agrees (p.val.map fun x => UInt8.ofBitVec x.bv) r)
    (hkeep : (∃ h, r = .Ok h) ∨ r = .Err .Option) :
    20 ≤ p.length ∧
    p.val[0]!.val / 16 = 4 ∧
    20 ≤ (p.val[0]!.val % 16) * 4 ∧
    (p.val[0]!.val % 16) * 4 ≤ p.length ∧
    (p.val[0]!.val % 16) * 4 ≤ p.val[2]!.val * 256 + p.val[3]!.val ∧
    p.val[2]!.val * 256 + p.val[3]!.val ≤ p.length ∧
    Holds (p.val.take ((p.val[0]!.val % 16) * 4)) := by
  set B := p.val.map fun x => UInt8.ofBitVec x.bv
  have hBlen : B.length = p.length := by simp [B, Slice.length]
  have hnot_pre : decode4 B ≠ .error .truncated ∧ decode4 B ≠ .error .badVersion ∧
      decode4 B ≠ .error .badIhl ∧ decode4 B ≠ .error .badChecksum ∧
      decode4 B ≠ .error .badTotalLength := by
    rcases hkeep with ⟨h, rfl⟩ | rfl
    · obtain ⟨d, hd, _⟩ := hag
      rw [hd]; simp
    · obtain ⟨e, he, hok, _⟩ := hag
      rw [he]
      cases e <;> simp [optionKind] at hok ⊢
  have h20 : 20 ≤ p.length := by
    by_contra hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_short (by omega))
  have hn20 : ¬ B.length < 20 := by omega
  have hv4 : v4Version B = 4 := by
    by_contra hne
    exact hnot_pre.2.1 (Ipv4Decode.decode4_bad_version hn20 hne)
  have hihl5 : ¬ v4Ihl B < 5 := by
    intro hlt
    exact hnot_pre.2.2.1 (Ipv4Decode.decode4_bad_ihl hn20 hv4 hlt)
  have hcut : ¬ B.length < v4HeaderLen B := by
    intro hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_header_cut hn20 hv4 hihl5 hlt)
  have hcs : ChecksumVerifies (B.take (v4HeaderLen B)) := by
    by_contra hbad
    exact hnot_pre.2.2.2.1 (Ipv4Decode.decode4_bad_checksum hn20 hv4 hihl5 hcut hbad)
  have htot_ge : ¬ v4TotalLength B < v4HeaderLen B := by
    intro hlt
    exact hnot_pre.2.2.2.2 (Ipv4Decode.decode4_bad_total_length hn20 hv4 hihl5 hcut hcs hlt)
  have htot_le : ¬ B.length < v4TotalLength B := by
    intro hlt
    exact hnot_pre.1 (Ipv4Decode.decode4_total_past_end hn20 hv4 hihl5 hcut hcs htot_ge hlt)
  have hplen : p.val.length = p.length := rfl
  have hb0 : byteAt B 0 = p.val[0]!.val := Ipv4Decode.byteAt_w p.val 0 (by omega)
  have hb2 : byteAt B 2 = p.val[2]!.val := Ipv4Decode.byteAt_w p.val 2 (by omega)
  have hb3 : byteAt B 3 = p.val[3]!.val := Ipv4Decode.byteAt_w p.val 3 (by omega)
  have hhl_eq : v4HeaderLen B = (p.val[0]!.val % 16) * 4 := by
    unfold v4HeaderLen v4Ihl; rw [hb0]
  have htl_eq : v4TotalLength B = p.val[2]!.val * 256 + p.val[3]!.val := by
    unfold v4TotalLength; rw [Ipv4Decode.be16_eq, hb2, hb3]
  have hholds : Holds (p.val.take ((p.val[0]!.val % 16) * 4)) := by
    unfold ChecksumVerifies at hcs
    have htw : FictionetSpec.Ip.toWire (B.take (v4HeaderLen B)) = p.val.take ((p.val[0]!.val % 16) * 4) := by
      rw [hhl_eq]
      unfold FictionetSpec.Ip.toWire
      rw [List.map_take]
      change (FictionetSpec.Ip.toWire B).take _ = _
      rw [toWire_map_u8]
    rw [htw] at hcs
    exact hcs
  refine ⟨h20, ?_, ?_, ?_, ?_, ?_, hholds⟩
  · unfold v4Version at hv4; rw [hb0] at hv4; exact hv4
  · unfold v4Ihl at hihl5; rw [hb0] at hihl5; omega
  · rw [← hhl_eq, ← hBlen]; omega
  · rw [← hhl_eq, ← htl_eq]; omega
  · rw [← htl_eq, ← hBlen]; omega

private theorem read4_tail_semantic (bytes : Slice U8)
    (h20 : 20 ≤ bytes.length)
    (hv4 : bytes.val[0]!.val / 16 = 4)
    (hihl20 : 20 ≤ (bytes.val[0]!.val % 16) * 4)
    (hihl_le : (bytes.val[0]!.val % 16) * 4 ≤ bytes.length)
    (htot_ge : (bytes.val[0]!.val % 16) * 4 ≤ bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (htot_le : bytes.val[2]!.val * 256 + bytes.val[3]!.val ≤ bytes.length)
    (hholds : Holds (bytes.val.take ((bytes.val[0]!.val % 16) * 4))) :
    (do
      let i ← Slice.index_usize bytes 2#usize
      let i1 ← Slice.index_usize bytes 3#usize
      let i2 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1]))
      let total ← lift (UScalar.cast .Usize i2)
      let hdr ← header.header4 bytes
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
          { «end» := total }
      let a ← options.quad bytes 12#usize
      let a1 ← options.quad bytes 16#usize
      let i3 ← Slice.index_usize bytes 8#usize
      let i4 := Slice.len hdr
      let o ← options.fault hdr
      ok (some
        {
          octets := s,
          source := (fictionet_core.addresses.Address.V4 a),
          destination := (fictionet_core.addresses.Address.V4 a1),
          hops := i3,
          is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN),
          fault := o
        } : Option header.Seen)) ⦃ r =>
      match r with
      | none => True
      | some seen => SeenSpec bytes seen ∧ IsV4 seen.octets.val ⦄ := by
  have hblen : bytes.val.length = bytes.length := rfl
  step as ⟨b2, hb2⟩
  have hb2_eq : b2 = bytes.val[2]! := by rw [hb2, getElem!_pos bytes.val 2 (by omega)]
  step as ⟨b3, hb3⟩
  have hb3_eq : b3 = bytes.val[3]! := by rw [hb3, getElem!_pos bytes.val 3 (by omega)]
  simp only [lift, Std.bind_ok]
  have htot_val : (UScalar.cast .Usize (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]))).val =
      bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    rw [U16.cast_Usize_val_eq, CodecMeaning.u16_from_be_bytes]
    simp [Array.make, Array.from_val, Wire.beNat, hb2_eq, hb3_eq]
  step with RouterProofs.Effect.Header.header4_spec bytes (by omega) hihl_le as ⟨hdr, hhdr_len, hhdr_60, hhdr_val⟩
  step as ⟨s, hs⟩
  have hs_take : s.val = bytes.val.take (bytes.val[2]!.val * 256 + bytes.val[3]!.val) := by
    rw [hs, htot_val]; simp [List.slice]
  have hsl : s.length = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    show s.val.length = _
    rw [hs_take, List.length_take]; omega
  have hslen : s.val.length = s.length := rfl
  have hs_idx : ∀ k, k < s.length → s.val[k]! = bytes.val[k]! := by
    intro k hk
    rw [hs_take, List.getElem!_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega), ← List.getElem!_eq_getElem?_getD]
  have hs0 : s.val[0]! = bytes.val[0]! := hs_idx 0 (by omega)
  have hisv4 : IsV4 s.val := by
    rw [IsV4, byte_eq_getElem! (by omega), hs0]; exact hv4
  have hhl_s : headerLength s.val = (bytes.val[0]!.val % 16) * 4 := by
    simp only [headerLength, hisv4, ↓reduceIte]
    rw [byte_eq_getElem! (by omega), hs0]
  step with RouterProofs.Effect.Options.quad_spec bytes 12#usize
    (by have : (12#usize).val = 12 := rfl; omega) as ⟨a, ha⟩
  step with RouterProofs.Effect.Options.quad_spec bytes 16#usize
    (by have : (16#usize).val = 16 := rfl; omega) as ⟨a1, ha1⟩
  step as ⟨i3, hi3⟩
  obtain ⟨o, ho_eq, ho_ok⟩ := Library.ok_of_spec (RouterProofs.Effect.Options.fault_spec hdr (by omega) hhdr_60)
  rw [ho_eq, Std.bind_ok, WP.spec_ok]
  have hplain : decide (Slice.len hdr = fictionet_proto_ip.ipv4.HEADER_MIN) =
      decide ((bytes.val[0]!.val % 16) * 4 = 20) := by
    have hmin : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
      unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    by_cases heq : (bytes.val[0]!.val % 16) * 4 = 20
    · rw [heq, show Slice.len hdr = fictionet_proto_ip.ipv4.HEADER_MIN from
        UScalar.eq_of_val_eq (by rw [Slice.len_val, hhdr_len, heq, hmin]),
        decide_eq_true rfl, decide_eq_true rfl]
    · simp only [heq, decide_false, decide_eq_false_iff_not]
      intro hc
      apply heq
      have := congrArg UScalar.val hc
      rw [Slice.len_val, hhdr_len, hmin] at this
      exact this
  have hhdr_same : ∀ h', header.header4 s = ok h' → h' = hdr := by
    intro h' hh'
    have hh'_spec := RouterProofs.Effect.Header.header4_spec s (by omega) (by rw [hs0]; omega)
    rw [hh', WP.spec_ok] at hh'_spec
    exact (Slice.eq_iff h' hdr).mpr <| by
      rw [hh'_spec.2.2, hh'_spec.1, hs0, ← hhdr_len, hhdr_val, hs_take, List.take_take,
        Nat.min_eq_left (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hisv4⟩
  · exact Or.inl ⟨a, a1, rfl, rfl, by show 20 ≤ s.length; omega,
      by have : bytes.val[2]!.val < 256 := bytes.val[2]!.hBounds
         have : bytes.val[3]!.val < 256 := bytes.val[3]!.hBounds
         show s.length ≤ 65535; omega,
      by show 20 ≤ (s.val[0]!.val % 16) * 4; rw [hs0]; exact hihl20,
      by show (s.val[0]!.val % 16) * 4 ≤ s.length; rw [hs0]; omega,
      by rw [hs0]; exact hplain,
      fun ho_none h' hh' => by rw [hhdr_same h' hh']; exact ho_ok ho_none⟩
  · rw [hs_take]; exact List.take_prefix _ _
  · simp only [Whole, hisv4, ↓reduceIte, hhl_s]
    have hp2 : pair s.val 2 = s.length := by
      unfold pair
      rw [byte_eq_getElem! (by omega), byte_eq_getElem! (by omega),
        hs_idx 2 (by omega), hs_idx 3 (by omega), hsl]
    exact ⟨hihl20, by omega, hp2⟩
  · simp only [source, hisv4, ↓reduceIte]
    rw [hs_take, part_take (by omega), addrOctets, ha, part_four_eq (by omega)]
  · simp only [destination, hisv4, ↓reduceIte]
    rw [hs_take, part_take (by omega), addrOctets, ha1, part_four_eq (by omega)]
  · simp only [hisv4, ↓reduceIte]
    rw [byte_eq_getElem! (by omega), hs_idx 8 (by omega), hi3,
      getElem!_pos bytes.val 8 (by omega)]
  · simp [hisv4, addrOctets_len_v4]
  · intro _
    rw [hhl_s, hs_take, List.take_take, Nat.min_eq_left htot_ge]
    exact hholds
  · simp only [hisv4, ↓reduceIte, hhl_s]; exact hplain
  · intro _ h' hh'
    rw [hhdr_same h' hh']
    exact ho_eq
  · intro hnot; exact absurd hisv4 hnot

theorem read4_semantic (bytes : Slice U8) :
    header.read4 bytes ⦃ r =>
      match r with
      | none => True
      | some seen => SeenSpec bytes seen ∧ IsV4 seen.octets.val ⦄ := by
  unfold header.read4
  step with Ipv4Decode.decode_spec bytes as ⟨r, hr⟩
  cases r with
  | Ok h =>
    obtain ⟨h20, hv4, hihl20, hihl_le, htot_ge, htot_le, hholds⟩ :=
      agrees_ok_or_option_facts bytes (.Ok h) hr (Or.inl ⟨h, rfl⟩)
    exact read4_tail_semantic bytes h20 hv4 hihl20 hihl_le htot_ge htot_le hholds
  | Err e =>
    cases e with
    | Option =>
      obtain ⟨h20, hv4, hihl20, hihl_le, htot_ge, htot_le, hholds⟩ :=
        agrees_ok_or_option_facts bytes (.Err .Option) hr (Or.inr rfl)
      exact read4_tail_semantic bytes h20 hv4 hihl20 hihl_le htot_ge htot_le hholds
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength =>
      simp [WP.spec_ok]

/-! ## `header.read6` and `header.read` -/

theorem read6_semantic (bytes : Slice U8) :
    header.read6 bytes ⦃ r =>
      match r with
      | none => True
      | some seen => SeenSpec bytes seen ∧ ¬ IsV4 seen.octets.val ⦄ := by
  unfold header.read6
  let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
  step with Ipv6Write.ipv6_fixed_read cfg bytes as ⟨o, ho⟩
  cases o with
  | none => simp [WP.spec_ok]
  | some h =>
    obtain ⟨h40', hv6, hpl_eq, _, hhl_eq, hsrc_eq, hdst_eq⟩ := ho
    have h40 : 40 ≤ bytes.length := by simpa [Slice.length] using h40'
    have hblen : bytes.val.length = bytes.length := rfl
    have hpl : h.payload_length.val < 65536 := h.payload_length.hBounds
    simp only [lift, Std.bind_ok]
    have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := by
      unfold fictionet_proto_ip.ipv6.HEADER; rfl
    rw [hh]
    have hpl_u : (UScalar.cast .Usize h.payload_length : Usize).val = h.payload_length.val :=
      U16.cast_Usize_val_eq h.payload_length
    step as ⟨len, hlen⟩
    have hlen_val : len.val = 40 + h.payload_length.val := by omega
    by_cases hbad : (decide (len > Slice.len bytes) ||
        decide (h.payload_length = 0#u16) && decide (h.next_header = 0#u8)) = true
    · rw [ite_eq_left hbad, WP.spec_ok]; trivial
    · rw [ite_eq_right hbad]
      have hle : len.val ≤ bytes.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        scalar_tac
      step as ⟨s, hs⟩
      have hs_take : s.val = bytes.val.take len.val := by
        rw [hs]; simp [List.slice]
      have hsl : s.length = len.val := by
        show s.val.length = len.val
        rw [hs_take, List.length_take]; omega
      have hslen : s.val.length = s.length := rfl
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, Std.bind_ok, WP.spec_ok]
      have hb0_s : byte s.val 0 = byte bytes.val 0 := by
        rw [hs_take]; exact byte_take (by omega) hle
      have hv6_b : byte bytes.val 0 / 16 = 6 := by
        unfold v6Version at hv6
        rw [Ipv6Write.byteAt_w bytes.val 0 (by omega), ← byte_eq_getElem! (by omega)] at hv6
        exact hv6
      have hnot4 : ¬ IsV4 s.val := by
        rw [IsV4, hb0_s, hv6_b]; decide
      have hpair4 : pair s.val 4 = h.payload_length.val := by
        unfold v6PayloadLength at hpl_eq
        rw [Ipv6Write.be16_eq, Ipv6Write.byteAt_w bytes.val 4 (by omega),
          Ipv6Write.byteAt_w bytes.val 5 (by omega),
          ← byte_eq_getElem! (by omega), ← byte_eq_getElem! (by omega)] at hpl_eq
        unfold pair
        rw [hs_take, byte_take (by omega) hle, byte_take (by omega) hle]
        exact hpl_eq.symm
      have hsrc_oct : (core.num.U128.to_be_bytes h.source).val = source s.val := by
        simp only [source, hnot4, ↓reduceIte]
        rw [hs_take, part_take (by omega),
          CodecMeaning.u128_to_be_bytes, hsrc_eq, v6Src,
          spec_beNat_eq_wire_beNat bytes.val 8 16 (by omega)]
        have hp16 : (part bytes.val 8 16).length = 16 := by
          simp [part, List.length_take, List.length_drop]; omega
        conv_rhs => rw [← Wire.beBytes_beNat (part bytes.val 8 16), hp16]
      have hdst_oct : (core.num.U128.to_be_bytes h.destination).val = destination s.val := by
        simp only [destination, hnot4, ↓reduceIte]
        rw [hs_take, part_take (by omega),
          CodecMeaning.u128_to_be_bytes, hdst_eq, v6Dst,
          spec_beNat_eq_wire_beNat bytes.val 24 16 (by omega)]
        have hp16 : (part bytes.val 24 16).length = 16 := by
          simp [part, List.length_take, List.length_drop]; omega
        conv_rhs => rw [← Wire.beBytes_beNat (part bytes.val 24 16), hp16]
      have hhops : h.hop_limit.val = byte s.val 7 := by
        unfold v6HopLimit at hhl_eq
        rw [Ipv6Write.byteAt_w bytes.val 7 (by omega), ← byte_eq_getElem! (by omega)] at hhl_eq
        rw [hs_take, byte_take (by omega) hle]
        exact hhl_eq
      refine ⟨⟨?_, ?_, ?_, hsrc_oct, hdst_oct, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnot4⟩
      · exact Or.inr ⟨_, _, rfl, rfl, by show 40 ≤ s.length; omega,
          by show s.length ≤ 65575; omega, rfl, rfl,
          by dsimp only; rw [← byte_eq_getElem! (b := s.val) (i := 0) (by omega), hb0_s]; exact hv6_b⟩
      · rw [hs_take]; exact List.take_prefix _ _
      · simp only [Whole, hnot4, ↓reduceIte, hb0_s, hpair4]
        exact ⟨hv6_b, by omega, by omega⟩
      · simp only [hnot4, ↓reduceIte]; exact hhops
      · simp [hnot4, addrOctets_len_v6]
      · intro hv; exact absurd hv hnot4
      · simp only [hnot4, ↓reduceIte]
      · intro hv; exact absurd hv hnot4
      · intro _; rfl

theorem read_semantic (bytes : Slice U8) :
    header.read bytes ⦃ r =>
      match r with
      | none => True
      | some seen => SeenSpec bytes seen ⦄ := by
  unfold header.read
  step as ⟨empty, hempty⟩
  by_cases he : empty = true
  · rw [ite_eq_left he, WP.spec_ok]; trivial
  · rw [ite_eq_right he]
    have hpos : 0 < bytes.length := by
      have : bytes.length ≠ 0 := fun hz => he (by rw [hempty]; simp [hz])
      omega
    step as ⟨b0, _⟩
    step as ⟨ver, _⟩
    split
    · apply WP.spec_mono (read4_semantic bytes)
      intro r hr
      cases r with
      | none => trivial
      | some seen => exact hr.1
    · apply WP.spec_mono (read6_semantic bytes)
      intro r hr
      cases r with
      | none => trivial
      | some seen => exact hr.1
    · simp [WP.spec_ok]

/-! ## Corollaries on `SeenSpec` -/

theorem seenSpec_octets_eq_of_whole {bytes : Slice U8} {seen : header.Seen}
    (hs : SeenSpec bytes seen) (hw : Whole bytes.val) :
    seen.octets.val = bytes.val := by
  obtain ⟨rest, hrest⟩ := hs.prefix_of
  have hle : seen.octets.length ≤ bytes.length := by
    have := congrArg List.length hrest
    simp [Slice.length] at this ⊢; omega
  have hsame_byte : ∀ i, i < seen.octets.length → byte seen.octets.val i = byte bytes.val i := by
    intro i hi
    have hlt : i < bytes.val.length := by show i < bytes.length; omega
    rw [byte_eq_getElem hi, byte_eq_getElem hlt]
    have hget : bytes.val[i] = seen.octets.val[i] := by
      have := congrArg (fun l => l[i]?) hrest
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hlt] at this
      exact (Option.some.inj this).symm
    rw [hget]
  have hlen_eq : seen.octets.length = bytes.length := by
    have hs_whole := hs.whole
    by_cases hv4 : IsV4 seen.octets.val
    · have hv4b : IsV4 bytes.val := by
        rw [IsV4, ← hsame_byte 0 (by have := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid; omega)]
        exact hv4
      simp only [Whole, hv4, ↓reduceIte] at hs_whole
      simp only [Whole, hv4b, ↓reduceIte] at hw
      have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
      have hp : pair seen.octets.val 2 = pair bytes.val 2 := by
        unfold pair
        rw [hsame_byte 2 (by omega), hsame_byte 3 (by omega)]
      show seen.octets.val.length = bytes.val.length
      omega
    · have hv4b : ¬ IsV4 bytes.val := by
        rw [IsV4, ← hsame_byte 0 (by have := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid; omega)]
        exact hv4
      simp only [Whole, hv4, ↓reduceIte] at hs_whole
      simp only [Whole, hv4b, ↓reduceIte] at hw
      have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
      have hp : pair seen.octets.val 4 = pair bytes.val 4 := by
        unfold pair
        rw [hsame_byte 4 (by omega), hsame_byte 5 (by omega)]
      show seen.octets.val.length = bytes.val.length
      omega
  have hnil : rest = [] := by
    have := congrArg List.length hrest
    simp [Slice.length] at this hlen_eq
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at hrest
  exact hrest

/-! ## `header.read` matches `RouterAccept.packetOf` -/

private theorem packetOf_of_v4_valid (bytes : Slice U8)
    (h20 : 20 ≤ bytes.length) (hv4 : bytes.val[0]!.val / 16 = 4)
    (hihl20 : 20 ≤ (bytes.val[0]!.val % 16) * 4)
    (htot_ge : (bytes.val[0]!.val % 16) * 4 ≤ bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (htot_le : bytes.val[2]!.val * 256 + bytes.val[3]!.val ≤ bytes.length)
    (hholds : Holds (bytes.val.take ((bytes.val[0]!.val % 16) * 4))) :
    packetOf bytes.val = some (bytes.val.take (bytes.val[2]!.val * 256 + bytes.val[3]!.val)) := by
  have hblen : bytes.val.length = bytes.length := rfl
  have his4 : IsV4 bytes.val := by rw [IsV4, byte_eq_getElem! (by omega)]; exact hv4
  have hhl : headerLength bytes.val = (bytes.val[0]!.val % 16) * 4 := by
    unfold headerLength; rw [ite_eq_left his4, byte_eq_getElem! (by omega)]
  have hp2 : pair bytes.val 2 = bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
    unfold pair; rw [byte_eq_getElem! (by omega), byte_eq_getElem! (by omega)]
  unfold packetOf
  rw [ite_eq_left his4]
  dsimp only
  rw [hhl, hp2, ite_eq_left ⟨hihl20, htot_ge, by omega, hholds⟩]

private theorem read4_packetOf_some (bytes : Slice U8) (_hv4 : IsV4 bytes.val) :
    header.read4 bytes ⦃ r =>
      match r with
      | none => True
      | some seen => packetOf bytes.val = some seen.octets.val ⦄ := by
  have hblen : bytes.val.length = bytes.length := rfl
  unfold header.read4
  obtain ⟨r, hr_ok, hr_ag⟩ := Library.ok_of_spec (Ipv4Decode.decode_spec bytes)
  rw [hr_ok, Std.bind_ok]
  have htail :
      ∀ (h20 : 20 ≤ bytes.length) (hv4' : bytes.val[0]!.val / 16 = 4)
        (hihl20 : 20 ≤ (bytes.val[0]!.val % 16) * 4)
        (hihl_le : (bytes.val[0]!.val % 16) * 4 ≤ bytes.length)
        (htot_ge : (bytes.val[0]!.val % 16) * 4 ≤ bytes.val[2]!.val * 256 + bytes.val[3]!.val)
        (htot_le : bytes.val[2]!.val * 256 + bytes.val[3]!.val ≤ bytes.length)
        (hholds : Holds (bytes.val.take ((bytes.val[0]!.val % 16) * 4))),
        (do
          let i ← Slice.index_usize bytes 2#usize
          let i1 ← Slice.index_usize bytes 3#usize
          let i2 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i, i1]))
          let total ← lift (UScalar.cast .Usize i2)
          let hdr ← header.header4 bytes
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» := total }
          let a ← options.quad bytes 12#usize
          let a1 ← options.quad bytes 16#usize
          let i3 ← Slice.index_usize bytes 8#usize
          let i4 := Slice.len hdr
          let o ← options.fault hdr
          ok (some
            { octets := s, source := fictionet_core.addresses.Address.V4 a,
              destination := fictionet_core.addresses.Address.V4 a1, hops := i3,
              is_plain := (i4 = fictionet_proto_ip.ipv4.HEADER_MIN), fault := o } : Option header.Seen))
        ⦃ res => match res with | none => True | some seen => packetOf bytes.val = some seen.octets.val ⦄ := by
    intro h20 hv4' hihl20 hihl_le htot_ge htot_le hholds
    step as ⟨b2, hb2⟩
    have hb2_eq : b2 = bytes.val[2]! := by rw [hb2, getElem!_pos bytes.val 2 (by omega)]
    step as ⟨b3, hb3⟩
    have hb3_eq : b3 = bytes.val[3]! := by rw [hb3, getElem!_pos bytes.val 3 (by omega)]
    simp only [lift, Std.bind_ok]
    have htot_val : (UScalar.cast .Usize (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]))).val =
        bytes.val[2]!.val * 256 + bytes.val[3]!.val := by
      rw [U16.cast_Usize_val_eq, CodecMeaning.u16_from_be_bytes]
      simp [Array.make, Array.from_val, Wire.beNat, hb2_eq, hb3_eq]
    step with RouterProofs.Effect.Header.header4_spec bytes (by omega) hihl_le as ⟨hdr, _, hhdr_60, _⟩
    step as ⟨s, hs⟩
    have hs_take : s.val = bytes.val.take (bytes.val[2]!.val * 256 + bytes.val[3]!.val) := by
      rw [hs, htot_val]; simp [List.slice]
    step with RouterProofs.Effect.Options.quad_spec bytes 12#usize
      (by have : (12#usize).val = 12 := rfl; omega) as ⟨a, _⟩
    step with RouterProofs.Effect.Options.quad_spec bytes 16#usize
      (by have : (16#usize).val = 16 := rfl; omega) as ⟨a1, _⟩
    step as ⟨i3, _⟩
    obtain ⟨o, ho_eq, _⟩ := Library.ok_of_spec (RouterProofs.Effect.Options.fault_spec hdr (by omega) hhdr_60)
    rw [ho_eq, Std.bind_ok, WP.spec_ok]
    dsimp only
    rw [hs_take]
    exact packetOf_of_v4_valid bytes h20 hv4' hihl20 htot_ge htot_le hholds
  cases r with
  | Ok h =>
    obtain ⟨h20, hv4', hihl20, hihl_le, htot_ge, htot_le, hholds⟩ :=
      agrees_ok_or_option_facts bytes (.Ok h) hr_ag (Or.inl ⟨h, rfl⟩)
    exact htail h20 hv4' hihl20 hihl_le htot_ge htot_le hholds
  | Err e =>
    cases e with
    | Option =>
      obtain ⟨h20, hv4', hihl20, hihl_le, htot_ge, htot_le, hholds⟩ :=
        agrees_ok_or_option_facts bytes (.Err .Option) hr_ag (Or.inr rfl)
      exact htail h20 hv4' hihl20 hihl_le htot_ge htot_le hholds
    | Truncated | BadVersion | BadIhl | BadChecksum | BadTotalLength =>
      simp [WP.spec_ok]

private theorem read6_packetOf_eq (bytes : Slice U8) (hv6 : byte bytes.val 0 / 16 = 6) :
    header.read6 bytes ⦃ r =>
      packetOf bytes.val = r.map (fun seen => seen.octets.val) ⦄ := by
  have hblen : bytes.val.length = bytes.length := rfl
  have hnot4 : ¬ IsV4 bytes.val := by rw [IsV4, hv6]; decide
  unfold header.read6
  let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
  step with Ipv6Write.ipv6_fixed_read cfg bytes as ⟨o, ho⟩
  cases o with
  | none =>
    rw [WP.spec_ok, Option.map_none]
    unfold packetOf; rw [ite_eq_right hnot4, ite_eq_left hv6]; dsimp only
    apply ite_eq_right; rintro ⟨hlen_le, _⟩
    rcases ho with ⟨hlt, _⟩ | ⟨h40w, herr⟩
    · simp only [List.length_map] at hlt; omega
    · have hb0 : byteAt (bytes.val.map fun x => UInt8.ofBitVec x.bv) 0 = byte bytes.val 0 := by
        rw [Ipv6Write.byteAt_w bytes.val 0 (by omega), byte_eq_getElem! (by omega)]
      unfold Ipv6HasError v6Version at herr; rw [hb0] at herr; exact herr.2 hv6
  | some h =>
    obtain ⟨h40', _, hpl_eq, hnh_eq, _, _, _⟩ := ho
    have h40 : 40 ≤ bytes.length := by simpa [Slice.length] using h40'
    have hpl : h.payload_length.val < 65536 := h.payload_length.hBounds
    simp only [lift, Std.bind_ok]
    have hh : fictionet_proto_ip.ipv6.HEADER = 40#usize := by
      unfold fictionet_proto_ip.ipv6.HEADER; rfl
    rw [hh]
    have hpl_u : (UScalar.cast .Usize h.payload_length : Usize).val = h.payload_length.val :=
      U16.cast_Usize_val_eq h.payload_length
    step as ⟨len, hlen⟩
    have hlen_val : len.val = 40 + h.payload_length.val := by omega
    have hpair4 : pair bytes.val 4 = h.payload_length.val := by
      unfold v6PayloadLength at hpl_eq
      rw [Ipv6Write.be16_eq, Ipv6Write.byteAt_w bytes.val 4 (by omega),
        Ipv6Write.byteAt_w bytes.val 5 (by omega),
        ← byte_eq_getElem! (by omega), ← byte_eq_getElem! (by omega)] at hpl_eq
      exact hpl_eq.symm
    have hb6 : byte bytes.val 6 = h.next_header.val := by
      unfold v6NextHeader at hnh_eq
      rw [Ipv6Write.byteAt_w bytes.val 6 (by omega), ← byte_eq_getElem! (by omega)] at hnh_eq
      exact hnh_eq.symm
    by_cases hbad : (decide (len > Slice.len bytes) ||
        decide (h.payload_length = 0#u16) && decide (h.next_header = 0#u8)) = true
    · rw [ite_eq_left hbad, WP.spec_ok, Option.map_none]
      unfold packetOf; rw [ite_eq_right hnot4, ite_eq_left hv6]; dsimp only
      apply ite_eq_right; rintro ⟨hle, hnj⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with hgt | ⟨hpz, hnz⟩
      · have : bytes.length < len.val := by scalar_tac
        omega
      · exact hnj ⟨by rw [hpair4, hpz]; rfl, by rw [hb6, hnz]; rfl⟩
    · rw [ite_eq_right hbad]
      have hle : len.val ≤ bytes.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; scalar_tac
      have hnj : ¬ (pair bytes.val 4 = 0 ∧ byte bytes.val 6 = 0) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hbad
        rintro ⟨hpz, hnz⟩
        exact hbad.2 (UScalar.eq_of_val_eq (by rw [← hpair4, hpz]; rfl))
          (UScalar.eq_of_val_eq (by rw [← hb6, hnz]; rfl))
      step as ⟨s, hs⟩
      have hs_take : s.val = bytes.val.take (40 + pair bytes.val 4) := by
        rw [hs, hlen_val, ← hpair4]; simp [List.slice]
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, Std.bind_ok, WP.spec_ok, Option.map_some, hs_take]
      unfold packetOf; rw [ite_eq_right hnot4, ite_eq_left hv6]; dsimp only
      rw [ite_eq_left ⟨by omega, hnj⟩]

theorem read_packetOf_some (bytes : Slice U8) :
    header.read bytes ⦃ r =>
      match r with
      | none => True
      | some seen => packetOf bytes.val = some seen.octets.val ⦄ := by
  unfold header.read
  step as ⟨empty, hempty⟩
  by_cases he : empty = true
  · simp [he, WP.spec_ok]
  · rw [ite_eq_right he]
    have hpos : 0 < bytes.length := Nat.pos_of_ne_zero (fun hz => he (hempty.mpr hz))
    step as ⟨b0, hb0⟩
    step as ⟨ver, hver, _⟩
    have hver_v : ver.val = byte bytes.val 0 / 16 := by
      rw [hver, hb0, Nat.shiftRight_eq_div_pow, byte_eq_getElem (by show 0 < bytes.val.length; exact hpos)]
    split
    · exact read4_packetOf_some bytes (by rw [IsV4, ← hver_v]; rfl)
    · obtain ⟨r, hr, hpo⟩ := Library.ok_of_spec (read6_packetOf_eq bytes (by rw [← hver_v]; rfl))
      rw [hr, WP.spec_ok]
      cases r with
      | none => trivial
      | some seen => simpa [Option.map_some] using hpo
    · simp [WP.spec_ok]

end RouterProofs.Contained.Packets
