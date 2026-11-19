import DnsLiteralRecord
import DnsDecodedNames
import DnsNameReads

/-! # Decoded RDATA loads from its literal form

`RDataOnLoad` (`DnsEngineSpec`) asks that a zone record's RDATA, written
out literally (`flatRData`: names in full, no pointers), is shorter than
2^16 octets and decodes back to itself. `ZonesValid` contains it, so the
engine's `replaceZones` must decide it, and an engine that holds zones as
literal octets sees only `flatRData r.rdata`, not `r.rdata`.

This file proves the decoding half for every RDATA the protocol decoder
returns from octets it read inside the message (`e ≤ msg.length`), with
the standard profile (`opq = false`, the profile of `Dns.decode`, which
`Encodes` and so `Provisioned` use): such RDATA decodes back to itself
from its literal form (`decodeRData_reloads`). Imports no translation. -/

namespace DnsEngine.Interface

/-! ## Character strings -/

theorem toUInt8_toNat_of_lt {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem octet_lt (msg : Dns.Bytes) (p : Nat) : Dns.octet msg p < 256 := by
  unfold Dns.octet
  exact UInt8.toNat_lt _

/-- A character string written as its length octet and its octets reads
back as itself (RFC 1035 section 3.3). -/
theorem decodeCharString_flat (cs before after : Dns.Bytes) (limit : Nat) (hcs : cs.length < 256)
    (hlimit : before.length + 1 + cs.length ≤ limit) :
    Dns.decodeCharString (before ++ (cs.length.toUInt8 :: cs) ++ after) limit before.length =
      .ok (cs, before.length + 1 + cs.length) := by
  have ho : Dns.octet (before ++ (cs.length.toUInt8 :: cs) ++ after) before.length = cs.length := by
    rw [List.append_assoc, List.cons_append, octet_after_prefix, toUInt8_toNat_of_lt hcs]
  have hs : Dns.slice (before ++ (cs.length.toUInt8 :: cs) ++ after) (before.length + 1) cs.length =
      cs := by
    have := slice_after_prefix (before ++ [cs.length.toUInt8]) cs after
    simpa [List.append_assoc] using this
  unfold Dns.decodeCharString
  rw [ho, ite_eq_left (by omega), hs]

/-- A character string the decoder read inside the message has at most 255
octets, and the decoder moved past exactly its length octet and its octets. -/
theorem decodeCharString_shape {msg : Dns.Bytes} {limit p : Nat} {cs : Dns.Bytes} {q : Nat}
    (hl : limit ≤ msg.length) (h : Dns.decodeCharString msg limit p = .ok (cs, q)) :
    cs.length < 256 ∧ q = p + 1 + cs.length ∧ q ≤ limit ∧ cs.length = Dns.octet msg p := by
  unfold Dns.decodeCharString at h
  split at h
  · rename_i hspan
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hlen : (Dns.slice msg (p + 1) (Dns.octet msg p)).length = Dns.octet msg p :=
      slice_length_of_fits (by omega)
    rw [hlen]
    exact ⟨octet_lt msg p, rfl, hspan.2, rfl⟩
  · cases h

theorem decodeCharStrings_shape {msg : Dns.Bytes} {limit : Nat} (hl : limit ≤ msg.length) :
    ∀ (p : Nat) {strings : List Dns.Bytes}, Dns.decodeCharStrings msg limit p = .ok strings →
      ∀ cs ∈ strings, cs.length < 256
  | p, strings, h => by
    rw [Dns.decodeCharStrings] at h
    split at h
    · split at h
      · rename_i hpos hspan
        split at h
        · rename_i rest hrest
          cases h
          intro cs hm
          rcases List.mem_cons.mp hm with rfl | hm
          · have hlen : (Dns.slice msg (p + 1) (Dns.octet msg p)).length = Dns.octet msg p :=
              slice_length_of_fits (by omega)
            rw [hlen]
            exact octet_lt msg p
          · exact decodeCharStrings_shape hl (p + 1 + Dns.octet msg p) hrest cs hm
        · cases h
      · cases h
    · cases h
      intro cs hm
      cases hm
termination_by p => limit - p
decreasing_by omega

/-- Character strings written one after another, each as its length octet
and its octets, read back as themselves (RFC 1035 section 3.3.14). -/
theorem decodeCharStrings_flat : ∀ (strings : List Dns.Bytes) (before after : Dns.Bytes),
    (∀ cs ∈ strings, cs.length < 256) →
    Dns.decodeCharStrings
      (before ++ strings.flatMap (fun cs => cs.length.toUInt8 :: cs) ++ after)
      (before.length + (strings.flatMap (fun cs => cs.length.toUInt8 :: cs)).length)
      before.length = .ok strings
  | [], before, after, _ => by
    rw [Dns.decodeCharStrings, dite_eq_right (by simp)]
  | cs :: rest, before, after, hall => by
    have hcs := hall cs (List.mem_cons_self ..)
    have ih := decodeCharStrings_flat rest (before ++ (cs.length.toUInt8 :: cs)) after
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    let msg := before ++ (cs :: rest).flatMap (fun cs => cs.length.toUInt8 :: cs) ++ after
    have hmsg : msg = before ++ (cs.length.toUInt8 :: cs) ++
        (rest.flatMap (fun cs => cs.length.toUInt8 :: cs) ++ after) := by
      simp [msg, List.append_assoc]
    have ho : Dns.octet msg before.length = cs.length := by
      rw [hmsg, List.append_assoc, List.cons_append, octet_after_prefix, toUInt8_toNat_of_lt hcs]
    have hs : Dns.slice msg (before.length + 1) cs.length = cs := by
      rw [hmsg]
      have := slice_after_prefix (before ++ [cs.length.toUInt8]) cs
        (rest.flatMap (fun cs => cs.length.toUInt8 :: cs) ++ after)
      simpa [List.append_assoc] using this
    have ih' : Dns.decodeCharStrings msg
        (before.length + ((cs :: rest).flatMap (fun cs => cs.length.toUInt8 :: cs)).length)
        (before.length + 1 + cs.length) = .ok rest := by
      have heq : msg = before ++ (cs.length.toUInt8 :: cs) ++
          rest.flatMap (fun cs => cs.length.toUInt8 :: cs) ++ after := by
        simp [msg, List.append_assoc]
      rw [heq]
      simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1] using ih
    change Dns.decodeCharStrings msg _ before.length = _
    rw [Dns.decodeCharStrings, dite_eq_left (by simp), ho, ite_eq_left (by simp; omega), ih', hs]

/-! ## The formats without names -/

theorem decodeRData_hinfo_flat (cpu os : Dns.Bytes) (hcpu : cpu.length < 256) (hos : os.length < 256) :
    Dns.decodeRData (flatRData (.hinfo cpu os)) false [] .hinfo 0 (flatRData (.hinfo cpu os)).length =
      .ok (.hinfo cpu os, []) := by
  have hflat : flatRData (.hinfo cpu os) = [] ++ (cpu.length.toUInt8 :: cpu) ++ (os.length.toUInt8 :: os) := by
    simp [flatRData]
  have hlen : (flatRData (.hinfo cpu os)).length = 1 + cpu.length + 1 + os.length := by
    simp [flatRData]
    omega
  have h1 := decodeCharString_flat cpu [] (os.length.toUInt8 :: os) (flatRData (.hinfo cpu os)).length hcpu
    (by simp only [List.length_nil]; omega)
  have h2 := decodeCharString_flat os (cpu.length.toUInt8 :: cpu) [] (flatRData (.hinfo cpu os)).length hos
    (by simp only [List.length_cons]; omega)
  rw [← hflat] at h1
  rw [show (cpu.length.toUInt8 :: cpu) ++ (os.length.toUInt8 :: os) ++ [] = flatRData (.hinfo cpu os) by
    simp [flatRData]] at h2
  simp only [List.length_nil, Nat.zero_add] at h1
  simp only [List.length_cons] at h2
  simp only [Dns.decodeRData, bind, Except.bind, h1, Dns.expectEnd]
  rw [show 1 + cpu.length = cpu.length + 1 by omega, h2]
  dsimp only
  rw [ite_eq_left (by omega)]
  rfl

theorem decodeRData_txt_flat (strings : List Dns.Bytes) (hne : strings ≠ [])
    (hall : ∀ cs ∈ strings, cs.length < 256) :
    Dns.decodeRData (flatRData (.txt strings)) false [] .txt 0 (flatRData (.txt strings)).length =
      .ok (.txt strings, []) := by
  have h := decodeCharStrings_flat strings [] [] hall
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at h
  have hpos : 0 < (flatRData (.txt strings)).length := by
    obtain ⟨cs, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [flatRData]
  simp only [Dns.decodeRData, bind, Except.bind]
  rw [ite_eq_right (by omega)]
  simp only [flatRData] at h ⊢
  rw [h]
  rfl

theorem decodeRData_wks_flat (addr : Fin (2^32)) (proto : Fin (2^8)) (bitmap : Dns.Bytes) :
    Dns.decodeRData (flatRData (.wks addr proto bitmap)) false [] .wks 0
      (flatRData (.wks addr proto bitmap)).length = .ok (.wks addr proto bitmap, []) := by
  have hflat : flatRData (.wks addr proto bitmap) =
      [] ++ Dns.beBytes 4 addr.val ++ (proto.val.toUInt8 :: bitmap) := by
    simp [flatRData]
  have hlen : (flatRData (.wks addr proto bitmap)).length = 5 + bitmap.length := by
    simp [flatRData, beBytes_length]
    omega
  have ha : Dns.be32 (flatRData (.wks addr proto bitmap)) 0 = addr.val := by
    rw [hflat]
    simpa using be32_after_prefix [] (proto.val.toUInt8 :: bitmap) addr
  have hp : Dns.octet (flatRData (.wks addr proto bitmap)) 4 = proto.val := by
    rw [hflat]
    have := octet_after_prefix (Dns.beBytes 4 addr.val) proto.val.toUInt8 bitmap
    rw [beBytes_length, toUInt8_toNat_of_lt (by have := proto.isLt; omega)] at this
    simpa using this
  have hb : Dns.slice (flatRData (.wks addr proto bitmap)) 5 bitmap.length = bitmap := by
    have := slice_after_prefix (Dns.beBytes 4 addr.val ++ [proto.val.toUInt8]) bitmap []
    rw [List.length_append, beBytes_length] at this
    simpa [flatRData, List.append_assoc] using this
  simp only [Dns.decodeRData, Nat.zero_add]
  rw [ite_eq_right (by omega), ha, hp, show (flatRData (.wks addr proto bitmap)).length - 5 = bitmap.length by
    omega, hb, bits_value, bits_value]
  rfl

/-! ## Reading through a window of the message -/

/-- The message around the `n` octets at `a`. -/
theorem split_window (msg : Dns.Bytes) (a n : Nat) (_h : a + n ≤ msg.length) :
    msg = msg.take a ++ Dns.slice msg a n ++ msg.drop (a + n) := by
  simp only [Dns.slice]
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem take_length_of_le {msg : Dns.Bytes} {a : Nat} (h : a ≤ msg.length) :
    (msg.take a).length = a := by
  simp only [List.length_take]
  omega

theorem octet_slice {msg : Dns.Bytes} {a n i : Nat} (h : a + n ≤ msg.length) (hi : i < n) :
    Dns.octet msg (a + i) = Dns.octet (Dns.slice msg a n) i := by
  have hw := octet_append_window (msg.take a) (Dns.slice msg a n) (msg.drop (a + n)) i
    (by rw [slice_length_of_fits h]; exact hi)
  rw [← split_window msg a n h, take_length_of_le (by omega)] at hw
  exact hw

theorem slice_slice {msg : Dns.Bytes} {a n i m : Nat} (h : a + n ≤ msg.length) (hi : i + m ≤ n) :
    Dns.slice msg (a + i) m = Dns.slice (Dns.slice msg a n) i m := by
  have hw := slice_append_window (msg.take a) (Dns.slice msg a n) (msg.drop (a + n)) i m
    (by rw [slice_length_of_fits h]; exact hi)
  rw [← split_window msg a n h, take_length_of_le (by omega)] at hw
  exact hw

theorem be16_slice {msg : Dns.Bytes} {a n i : Nat} (h : a + n ≤ msg.length) (hi : i + 2 ≤ n) :
    Dns.be16 msg (a + i) = Dns.be16 (Dns.slice msg a n) i := by
  unfold Dns.be16
  rw [slice_slice h hi]

theorem octet_prefix (x y : Dns.Bytes) (i : Nat) (hi : i < x.length) :
    Dns.octet (x ++ y) i = Dns.octet x i := by
  simpa using octet_append_window [] x y i hi

theorem slice_prefix (x y : Dns.Bytes) (i m : Nat) (hi : i + m ≤ x.length) :
    Dns.slice (x ++ y) i m = Dns.slice x i m := by
  simpa using slice_append_window [] x y i m hi

/-- A character string read where the octets agree reads the same. -/
theorem decodeCharString_move {A B : Dns.Bytes} {la lb a b : Nat} {cs : Dns.Bytes} {q : Nat}
    (h : Dns.decodeCharString A la a = .ok (cs, q))
    (hoct : Dns.octet B b = Dns.octet A a)
    (hsl : Dns.slice B (b + 1) (Dns.octet A a) = Dns.slice A (a + 1) (Dns.octet A a))
    (hb : b + 1 + Dns.octet A a ≤ lb) :
    q = a + 1 + Dns.octet A a ∧ Dns.decodeCharString B lb b = .ok (cs, b + 1 + Dns.octet A a) := by
  unfold Dns.decodeCharString at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    unfold Dns.decodeCharString
    rw [hoct, ite_eq_left (by omega), hsl]
  · cases h

theorem typeBitmaps_unappend (before data after : Dns.Bytes) (limit pos : Nat) (previous : Option Nat)
    (hlimit : limit ≤ data.length)
    (h : Dns.typeBitmaps (before ++ data ++ after) (before.length + limit)
      (before.length + pos) previous = true) :
    Dns.typeBitmaps data limit pos previous = true := by
  rw [Dns.typeBitmaps] at h
  split at h
  · rename_i hpos
    dsimp only at h
    split at h
    · rename_i hspan
      have hn := octet_append_window before data after (pos + 1) (by omega)
      simp only [Nat.add_assoc] at hspan h
      rw [hn] at hspan h
      have ho := octet_append_window before data after pos (by omega)
      have hl := octet_append_window before data after (pos + 1 + Dns.octet data (pos + 1)) (by omega)
      simp only [Nat.add_assoc] at hl
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hp, hlzero⟩, ht⟩ := h
      rw [ho] at hp ht
      rw [hl] at hlzero
      have ih := typeBitmaps_unappend before data after limit
        (pos + 2 + Dns.octet data (pos + 1)) (some (Dns.octet data pos)) hlimit
        (by simpa only [Nat.add_assoc] using ht)
      rw [Dns.typeBitmaps, dite_eq_left (by omega)]
      dsimp only
      rw [ite_eq_left (by omega)]
      simp only [Nat.add_assoc] at ih ⊢
      simp [hp, hlzero, ih]
    · cases h
  · rename_i hpos
    have heq : before.length + pos = before.length + limit := beq_iff_eq.mp h
    rw [Dns.typeBitmaps, dite_eq_right (by omega)]
    simp only [beq_iff_eq]
    omega
termination_by limit - pos
decreasing_by omega

theorem svcParams_unappend (before data after : Dns.Bytes) (limit pos : Nat) (previous : Option Nat)
    (hlimit : limit ≤ data.length)
    (h : Dns.svcParams (before ++ data ++ after) (before.length + limit)
      (before.length + pos) previous = true) :
    Dns.svcParams data limit pos previous = true := by
  rw [Dns.svcParams] at h
  split at h
  · rename_i hpos
    dsimp only at h
    split at h
    · rename_i hspan
      have hn := be16_append_window before data after (pos + 2) (by omega)
      simp only [Nat.add_assoc] at hspan h
      rw [hn] at hspan h
      have hk := be16_append_window before data after pos (by omega)
      simp only [Bool.and_eq_true] at h
      obtain ⟨hp, ht⟩ := h
      rw [hk] at hp ht
      have ih := svcParams_unappend before data after limit
        (pos + 4 + Dns.be16 data (pos + 2)) (some (Dns.be16 data pos)) hlimit
        (by simpa only [Nat.add_assoc] using ht)
      rw [Dns.svcParams, dite_eq_left (by omega)]
      dsimp only
      rw [ite_eq_left (by omega)]
      simp only [Nat.add_assoc] at ih ⊢
      simp [hp, ih]
    · cases h
  · rename_i hpos
    have heq : before.length + pos = before.length + limit := beq_iff_eq.mp h
    rw [Dns.svcParams, dite_eq_right (by omega)]
    simp only [beq_iff_eq]
    omega
termination_by limit - pos
decreasing_by omega

/-! ## Name fields without compression -/

theorem decodeRDataNames_span {msg : Dns.Bytes} {limit : Nat} (hl : limit ≤ msg.length) :
    ∀ (count : Nat) {pos e : Nat} {tbl tbl' : Dns.Table} {names : List Dns.Name}, pos ≤ limit →
    Dns.decodeRDataNames msg false limit count pos tbl = .ok (names, e, tbl') → pos ≤ e ∧ e ≤ limit
  | 0, _, _, _, _, _, hp, h => by
    simp only [Dns.decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, hp⟩
  | count + 1, pos, _, tbl, _, _, _, h => by
    simp only [Dns.decodeRDataNames, bind, Except.bind, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨n, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨ns, e', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        obtain ⟨hlt, hle, -⟩ := NameReads.decodeName_reads hl (fun x hx => by cases hx) hfirst
        have := decodeRDataNames_span hl count hle hrest
        omega

/-! ## Extension formats -/

/-- The layout of an extension format depends only on its fixed octets. -/
theorem extensionLayout_reload {msg : Dns.Bytes} {fmt : Dns.RDataFormat} {s e k c : Nat}
    (hl : e ≤ msg.length) (hk : s + k ≤ e)
    (h : Dns.extensionLayout msg fmt s e = .ok (k, c)) (rest : Dns.Bytes) :
    Dns.extensionLayout (Dns.slice msg s k ++ rest) fmt 0 (k + rest.length) = .ok (k, c) := by
  have hfix : (Dns.slice msg s k).length = k := slice_length_of_fits (by omega)
  have hoct : ∀ i, i < k → Dns.octet (Dns.slice msg s k ++ rest) i = Dns.octet msg (s + i) := by
    intro i hi
    rw [octet_prefix _ _ _ (by omega), octet_slice (by omega) hi]
  have hsl : ∀ i m, i + m ≤ k →
      Dns.slice (Dns.slice msg s k ++ rest) i m = Dns.slice msg (s + i) m := by
    intro i m hi
    rw [slice_prefix _ _ _ _ (by omega), slice_slice (by omega) hi]
  cases fmt with
  | caa =>
    simp only [Dns.extensionLayout] at h ⊢
    split at h
    · cases h
    · rename_i hvalid
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hk', rfl⟩ := h
      rw [hoct 1 (by omega), ite_eq_right (by omega)]
      simp only [pure, Except.pure, hk']
  | a6 =>
    simp only [Dns.extensionLayout] at h ⊢
    split at h
    · cases h
    · rename_i hvalid
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hk', rfl⟩ := h
      have h0 := hoct 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, ite_eq_right (by omega)]
      simp only [pure, Except.pure, hk']
  | naptr =>
    simp only [Dns.extensionLayout, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hvalid
      split at h
      · cases h
      · rename_i first hfirst
        obtain ⟨chars1, pos1⟩ := first
        simp only at h
        split at h
        · cases h
        · rename_i second hsecond
          obtain ⟨chars2, pos2⟩ := second
          simp only at h
          split at h
          · cases h
          · rename_i third hthird
            obtain ⟨chars3, pos3⟩ := third
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨hk', rfl⟩ := h
            have b1 := decodeCharString_shape hl hfirst
            have b2 := decodeCharString_shape hl hsecond
            have b3 := decodeCharString_shape hl hthird
            have hlen1 : Dns.octet msg (s + 4) = chars1.length := b1.2.2.2.symm
            have hlen2 : Dns.octet msg pos1 = chars2.length := b2.2.2.2.symm
            have hlen3 : Dns.octet msg pos2 = chars3.length := b3.2.2.2.symm
            have m1 := decodeCharString_move (B := Dns.slice msg s k ++ rest) (b := 4)
              (lb := k + rest.length) hfirst (by rw [hoct 4 (by omega)])
              (by rw [hsl 5 _ (by omega)])
              (by omega)
            have m2 := decodeCharString_move (B := Dns.slice msg s k ++ rest) (b := pos1 - s)
              (lb := k + rest.length) hsecond (by rw [hoct (pos1 - s) (by omega)]; congr 1; omega)
              (by rw [hsl (pos1 - s + 1) _ (by omega)]; congr 1; omega)
              (by omega)
            have m3 := decodeCharString_move (B := Dns.slice msg s k ++ rest) (b := pos2 - s)
              (lb := k + rest.length) hthird (by rw [hoct (pos2 - s) (by omega)]; congr 1; omega)
              (by rw [hsl (pos2 - s + 1) _ (by omega)]; congr 1; omega)
              (by omega)
            simp only [Dns.extensionLayout, bind, Except.bind]
            rw [ite_eq_right (by omega), Nat.zero_add, m1.2]
            simp only
            rw [show 4 + 1 + Dns.octet msg (s + 4) = pos1 - s by omega, m2.2]
            simp only
            rw [show pos1 - s + 1 + Dns.octet msg pos1 = pos2 - s by omega, m3.2]
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
            exact ⟨by omega, trivial⟩
  | _ => simpa only [Dns.extensionLayout] using h

/-- Extension-format RDATA decoded inside the message, without legacy
decompression, reads back from its literal form: the fixed octets, the
names in full, and the tail octets. -/
theorem decodeExtension_reloads {msg : Dns.Bytes} {tbl t : Dns.Table} {fmt : Dns.RDataFormat}
    {s e : Nat} {d : Dns.RData} (hl : e ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeExtension msg false tbl fmt s e = .ok (d, t)) :
    ∃ t', Dns.decodeExtension (flatRData d) false [] fmt 0 (flatRData d).length = .ok (d, t') := by
  have hvalid := (decodeExtension_names_valid hl ht h).1
  simp only [Dns.decodeExtension, bind, Except.bind, Bool.false_and] at h
  split at h
  · cases h
  rename_i layout hlayout
  obtain ⟨k, c⟩ := layout
  simp only at h
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i decoded hdecoded
  obtain ⟨names, p, tbl2⟩ := decoded
  simp only at h
  have hspan := decodeRDataNames_span hl c (by omega) hdecoded
  have hcount : c = names.length := (decodeRDataNames_length c hdecoded).symm
  have hshape : d = .fields (Dns.slice msg s k) names (Dns.slice msg p (e - p)) := by
    have hs := h
    cases fmt <;> simp only [Dns.expectEnd, pure, Except.pure] at hs
    all_goals repeat' split at hs
    all_goals first
      | (simp only [Except.ok.injEq, Prod.mk.injEq] at hs; exact hs.1.symm)
      | cases hs
  subst hshape hcount
  have hnames : ∀ n ∈ names, n.Valid := hvalid
  -- The tail octets, read in the message and in the literal form.
  have hm := split_window msg p (e - p) (by omega)
  have htake : (msg.take p).length = p := take_length_of_le (by omega)
  have hsufLen : (Dns.slice msg p (e - p)).length = e - p := slice_length_of_fits (by omega)
  have hfixLen : (Dns.slice msg s k).length = k := slice_length_of_fits (by omega)
  have hsufOct : ∀ j, j < e - p → Dns.octet msg (p + j) = Dns.octet (Dns.slice msg p (e - p)) j :=
    fun j hj => octet_slice (by omega) hj
  have hsufBe : ∀ j, j + 2 ≤ e - p → Dns.be16 msg (p + j) = Dns.be16 (Dns.slice msg p (e - p)) j :=
    fun j hj => be16_slice (by omega) hj
  have hsufTb : Dns.typeBitmaps msg e p none = true →
      Dns.typeBitmaps (Dns.slice msg p (e - p)) (e - p) 0 none = true := by
    intro hb
    apply typeBitmaps_unappend (msg.take p) _ (msg.drop (p + (e - p))) (e - p) 0 none (by omega)
    rw [htake, ← hm, Nat.add_zero, show p + (e - p) = e by omega]
    exact hb
  have hsufSp : Dns.svcParams msg e p none = true →
      Dns.svcParams (Dns.slice msg p (e - p)) (e - p) 0 none = true := by
    intro hb
    apply svcParams_unappend (msg.take p) _ (msg.drop (p + (e - p))) (e - p) 0 none (by omega)
    rw [htake, ← hm, Nat.add_zero, show p + (e - p) = e by omega]
    exact hb
  have hfixSl : 2 ≤ k → Dns.slice msg (s + 2) (k - 2) = Dns.slice (Dns.slice msg s k) 2 (k - 2) :=
    fun h2 => slice_slice (by omega) (by omega)
  obtain ⟨entries, hnamesF⟩ := decodeRDataNames_flat names hnames (Dns.slice msg s k)
    (Dns.slice msg p (e - p)) [] (Dns.slice msg s k ++ names.flatMap Dns.Name.flat ++
      Dns.slice msg p (e - p)).length (by simp only [List.length_append]; omega)
  have hlayoutF := extensionLayout_reload hl (by omega) hlayout
    (names.flatMap Dns.Name.flat ++ Dns.slice msg p (e - p))
  refine ⟨entries, ?_⟩
  -- From here the octets are atoms: the fixed part, the names, the tail.
  generalize Dns.slice msg s k = fixed at *
  generalize Dns.slice msg p (e - p) = suffix at *
  generalize hNF : names.flatMap Dns.Name.flat = nf at *
  subst hfixLen
  have hF : flatRData (.fields fixed names suffix) = fixed ++ nf ++ suffix := by
    simp [flatRData, hNF]
  have hFtail : flatRData (.fields fixed names suffix) = (fixed ++ nf) ++ suffix ++ [] := by
    rw [hF, List.append_nil]
  have hlen : (flatRData (.fields fixed names suffix)).length =
      fixed.length + nf.length + suffix.length := by
    rw [hF]; simp only [List.length_append]
  have hpre : (fixed ++ nf).length = fixed.length + nf.length := List.length_append ..
  have hoF : ∀ j, j < suffix.length →
      Dns.octet (flatRData (.fields fixed names suffix)) (fixed.length + nf.length + j) =
        Dns.octet suffix j := by
    intro j hj
    rw [hFtail, ← hpre]
    exact octet_append_window _ _ _ j hj
  have hbF : ∀ j, j + 2 ≤ suffix.length →
      Dns.be16 (flatRData (.fields fixed names suffix)) (fixed.length + nf.length + j) =
        Dns.be16 suffix j := by
    intro j hj
    rw [hFtail, ← hpre]
    exact be16_append_window _ _ _ j hj
  have htbF : Dns.typeBitmaps suffix suffix.length 0 none = true →
      Dns.typeBitmaps (flatRData (.fields fixed names suffix))
        (flatRData (.fields fixed names suffix)).length (fixed.length + nf.length) none = true := by
    intro hb
    have := typeBitmaps_append (fixed ++ nf) suffix [] suffix.length 0 none (Nat.le_refl _) hb
    rw [hpre, Nat.add_zero, ← hFtail] at this
    rw [hlen]
    exact this
  have hspF : Dns.svcParams suffix suffix.length 0 none = true →
      Dns.svcParams (flatRData (.fields fixed names suffix))
        (flatRData (.fields fixed names suffix)).length (fixed.length + nf.length) none = true := by
    intro hb
    have := svcParams_append (fixed ++ nf) suffix [] suffix.length 0 none (Nat.le_refl _) hb
    rw [hpre, Nat.add_zero, ← hFtail] at this
    rw [hlen]
    exact this
  have hfixF : 2 ≤ fixed.length → Dns.slice (flatRData (.fields fixed names suffix)) 2 (fixed.length - 2) =
      Dns.slice fixed 2 (fixed.length - 2) := by
    intro h2
    rw [hF, List.append_assoc]
    exact slice_prefix _ _ _ _ (by omega)
  have hsufF : Dns.slice (flatRData (.fields fixed names suffix)) (fixed.length + nf.length)
      ((flatRData (.fields fixed names suffix)).length - (fixed.length + nf.length)) = suffix := by
    rw [hlen, show fixed.length + nf.length + suffix.length - (fixed.length + nf.length) =
      suffix.length by omega, hFtail, ← hpre]
    exact slice_after_prefix _ _ _
  have hfixedF : Dns.slice (flatRData (.fields fixed names suffix)) 0 fixed.length = fixed := by
    rw [hF, List.append_assoc]
    simpa using slice_after_prefix [] fixed (nf ++ suffix)
  rw [← hF] at hnamesF
  rw [← List.append_assoc, ← hF, List.length_append] at hlayoutF
  simp only [Dns.decodeExtension, bind, Except.bind, Bool.false_and, Nat.zero_add]
  rw [show fixed.length + (nf.length + suffix.length) = (flatRData (.fields fixed names suffix)).length by
    omega] at hlayoutF
  rw [hlayoutF]
  simp only
  rw [ite_eq_right (by omega), hnamesF]
  simp only [hfixedF, hsufF, pure, Except.pure]
  cases fmt with
  | nxt =>
    simp only at h ⊢
    split at h
    · cases h
    rename_i hne
    rw [ite_eq_right (by omega)]
    have h0 := hsufOct 0 (by omega)
    rw [Nat.add_zero] at h0
    have h0F := hoF 0 (by omega)
    rw [Nat.add_zero] at h0F
    rw [h0F, ← h0]
    split at h
    · rename_i hhigh
      rw [ite_eq_left hhigh]
      split at h
      · cases h
      rename_i hgood
      have hlast := hsufOct (e - p - 1) (by omega)
      have hlastF := hoF (suffix.length - 1) (by omega)
      have h3 := hsufOct 3 (by omega)
      have h3F := hoF 3 (by omega)
      rw [show p + (e - p - 1) = e - 1 by omega] at hlast
      rw [show fixed.length + nf.length + (suffix.length - 1) =
        (flatRData (.fields fixed names suffix)).length - 1 by omega] at hlastF
      rw [show fixed.length + nf.length + 3 = fixed.length + nf.length + 3 from rfl] at h3F
      rw [hlastF, h3F, hlen, show suffix.length - 1 = e - p - 1 by omega, ← hlast, ← h3,
        ite_eq_right (by
          rw [show fixed.length + nf.length + suffix.length - (fixed.length + nf.length) = e - p by
            omega]
          exact hgood)]
    · rename_i hhigh
      rw [ite_eq_right hhigh]
  | nsec =>
    simp only at h ⊢
    split at h
    · cases h
    rename_i hgood
    have hb : Dns.typeBitmaps msg e p = true := by
      cases he : Dns.typeBitmaps msg e p
      · exact absurd (Or.inr (by simp [he])) hgood
      · rfl
    have hne : p ≠ e := fun he => hgood (Or.inl he)
    have hb' := htbF (by rw [hsufLen]; exact hsufTb hb)
    rw [hb', ite_eq_right (by simp; omega)]
  | svcb =>
    simp only at h ⊢
    split at h
    · cases h
    rename_i hgood
    have hb : Dns.svcParams msg e p = true := by
      cases he : Dns.svcParams msg e p
      · exact absurd (by simp [he]) hgood
      · rfl
    have hb' := hspF (by rw [hsufLen]; exact hsufSp hb)
    rw [hb', ite_eq_right (by decide)]
  | caa =>
    simp only at h ⊢
    have h2 : 2 ≤ fixed.length := by
      simp only [Dns.extensionLayout] at hlayout
      split at hlayout
      · cases hlayout
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlayout
        omega
    rw [hfixF h2, ← hfixSl h2]
    split at h
    · cases h
    rename_i hgood
    rw [ite_eq_right hgood]
  | tsig =>
    simp only at h ⊢
    split at h
    · cases h
    rename_i hten
    rw [ite_eq_right (by omega)]
    have hmac := hsufBe 8 (by omega)
    have hmacF := hbF 8 (by omega)
    rw [show fixed.length + nf.length + 8 = fixed.length + nf.length + 8 from rfl] at hmacF
    simp only [Nat.add_assoc] at hmac hmacF h ⊢
    rw [hmacF, ← hmac]
    split at h
    · cases h
    rename_i hsix
    rw [ite_eq_right (by omega)]
    have hother := hsufBe (10 + (Dns.be16 msg (p + 8) + 4)) (by omega)
    have hotherF := hbF (10 + (Dns.be16 msg (p + 8) + 4)) (by omega)
    simp only [Nat.add_assoc] at hother hotherF
    rw [hotherF, ← hother]
    simp only [Dns.expectEnd] at h ⊢
    by_cases heq : p + (10 + (Dns.be16 msg (p + 8) + (6 + Dns.be16 msg (p + (10 + (Dns.be16 msg
        (p + 8) + 4)))))) = e
    · rw [ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right heq] at h
      cases h
  | sig | rrsig | key | ds => rfl
  | a | ns | md | mf | cname | soa | mb | mg | mr | null | wks | ptr | hinfo | minfo | mx | txt
    | aaaa | unknown =>
    simp [Dns.extensionLayout] at hlayout
  | _ =>
    simp only [Dns.expectEnd] at h ⊢
    by_cases heq : p = e
    · rw [ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right heq] at h
      cases h

/-- RDATA the decoder returns from `[s, e)` inside the message, with the
standard profile, reads back from its literal form: the decoding half of
`RDataOnLoad`. -/
theorem decodeRData_reloads {msg : Dns.Bytes} {tbl t : Dns.Table} {fmt : Dns.RDataFormat}
    {s e : Nat} {d : Dns.RData} (hse : s ≤ e) (hl : e ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeRData msg false tbl fmt s e = .ok (d, t)) :
    ∃ t', Dns.decodeRData (flatRData d) false [] fmt 0 (flatRData d).length = .ok (d, t') := by
  have hnames := (decodeRData_names_valid hl ht h).1
  cases fmt with
  | a =>
    have hshape : ∃ addr, d = .a addr := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm⟩)
        | cases h
    obtain ⟨addr, rfl⟩ := hshape
    exact ⟨[], by simpa using decodeRData_a_flat addr [] [] []⟩
  | aaaa =>
    have hshape : ∃ addr, d = .aaaa addr := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at h
      repeat' split at h
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨_, h.1.symm⟩)
        | cases h
    obtain ⟨addr, rfl⟩ := hshape
    exact ⟨[], by simpa using decodeRData_aaaa_flat addr [] [] []⟩
  | ns =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.ns) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .ns name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | md =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.md) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .md name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | mf =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.mf) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .mf name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | cname =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.cname) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .cname name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | mb =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.mb) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .mb name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | mg =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.mg) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .mg name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | mr =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.mr) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .mr name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | ptr =>
    obtain ⟨name, rfl⟩ := singleName_result_shape (mk := Dns.RData.ptr) h
    obtain ⟨en, he⟩ := decodeNameRData_flat .ptr name hnames [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨en, he⟩
  | soa =>
    have hshape : ∃ first second serial refresh retry expire minimum,
        d = .soa first second serial refresh retry expire minimum := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at h
      repeat' first | dsimp only at h | split at h
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, _, _, _, _, _, h.1.symm⟩)
        | cases h
    obtain ⟨first, second, serial, refresh, retry, expire, minimum, rfl⟩ := hshape
    simpa using decodeRData_soa_flat first second hnames.1 hnames.2 serial refresh retry expire
      minimum [] [] []
  | minfo =>
    have hshape : ∃ first second, d = .minfo first second := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at h
      repeat' first | dsimp only at h | split at h
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, h.1.symm⟩)
        | cases h
    obtain ⟨first, second, rfl⟩ := hshape
    simpa using decodeRData_minfo_flat first second hnames.1 hnames.2 [] [] []
  | mx =>
    have hshape : ∃ preference name, d = .mx preference name := by
      simp only [Dns.decodeRData, Dns.expectEnd, bind, Except.bind, pure, Except.pure] at h
      repeat' first | dsimp only at h | split at h
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, h.1.symm⟩)
        | cases h
    obtain ⟨preference, name, rfl⟩ := hshape
    simpa using decodeRData_mx_flat preference name hnames [] [] []
  | hinfo =>
    simp only [Dns.decodeRData, bind, Except.bind] at h
    split at h
    · cases h
    rename_i first hfirst
    obtain ⟨cpu, pos1⟩ := first
    simp only at h
    split at h
    · cases h
    rename_i second hsecond
    obtain ⟨os, pos2⟩ := second
    simp only at h
    by_cases heq : pos2 = e
    · simp only [Dns.expectEnd, heq, ite_true, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨[], decodeRData_hinfo_flat cpu os (decodeCharString_shape hl hfirst).1
        (decodeCharString_shape hl hsecond).1⟩
    · simp only [Dns.expectEnd, heq, ite_false] at h
      cases h
  | txt =>
    simp only [Dns.decodeRData, bind, Except.bind] at h
    split at h
    · cases h
    rename_i hne
    split at h
    · cases h
    rename_i strings hstrings
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hnonempty : strings ≠ [] := by
      rw [Dns.decodeCharStrings, dite_eq_left (by omega)] at hstrings
      split at hstrings
      · split at hstrings
        · cases hstrings
          simp
        · cases hstrings
      · cases hstrings
    exact ⟨[], decodeRData_txt_flat strings hnonempty (decodeCharStrings_shape hl s hstrings)⟩
  | wks =>
    have hshape : ∃ addr proto bitmap, d = .wks addr proto bitmap := by
      simp only [Dns.decodeRData, pure, Except.pure] at h
      split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, _, _, h.1.symm⟩
    obtain ⟨addr, proto, bitmap, rfl⟩ := hshape
    exact ⟨[], decodeRData_wks_flat addr proto bitmap⟩
  | null =>
    have hshape : ∃ bytes, d = .null bytes := by
      simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm⟩
    obtain ⟨bytes, rfl⟩ := hshape
    have he := decodeRData_null_flat bytes [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨[], he⟩
  | unknown =>
    have hshape : ∃ bytes, d = .unknown bytes := by
      simp only [Dns.decodeRData, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, h.1.symm⟩
    obtain ⟨bytes, rfl⟩ := hshape
    have he := decodeRData_unknown_flat bytes [] [] []
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at he
    exact ⟨[], he⟩
  | _ => exact decodeExtension_reloads hl ht h

end DnsEngine.Interface

#print axioms DnsEngine.Interface.decodeCharStrings_flat
#print axioms DnsEngine.Interface.decodeRData_hinfo_flat
#print axioms DnsEngine.Interface.decodeRData_txt_flat
#print axioms DnsEngine.Interface.decodeRData_wks_flat
#print axioms DnsEngine.Interface.decodeExtension_reloads
#print axioms DnsEngine.Interface.decodeRData_reloads
