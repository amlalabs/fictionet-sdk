import StackProofs.Acceptance.Messages
import RfcFormIpReading

/-! # Wire conversions and prefix lemmas for `MessagesAnswered`

Bridges the octet readers of `StackProofs.Acceptance.Messages` (`octet`, `word`, `long`, `sum16`,
`Returns4`, `AnswersEcho`, `Unreachable4`, `Answers4`, `Replies`) to `rfc/ip`'s `FictionetSpec.Ip`
wire predicates (`Ipv4Encodes`, `Ipv4Whole`, `Icmp4Encodes`, `ChecksumVerifies`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open FictionetSpec.Ip
open FictionetSpec.Ip.Host (Whole4)
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

/-! ## Prefix replies -/

/-- A list of answers matching `asked` satisfies `Replies` when either all of them went out,
or a prefix went out up to the first answer whose length the device refused. -/
theorem Replies.of_prefix {refused : Nat → Prop} {asked owed sent : List (List U8)}
    (matches_ : List.Forall₂ Answers4 asked owed)
    (out : sent = owed ∨ ∃ k, ∃ inside : k < owed.length, sent = owed.take k ∧ refused owed[k].length) :
    Replies refused false asked sent := by
  rcases out with rfl | ⟨k, hlt, rfl, href⟩
  · induction matches_ with
    | nil => exact .none
    | cons h _ ih => exact .reply h ih
  · induction matches_ generalizing k with
    | nil => simp at hlt
    | @cons p f ps fs h rest ih =>
      cases k with
      | zero =>
        simp only [List.take_zero]
        have tail : ∀ {xs ys}, List.Forall₂ Answers4 xs ys → Replies refused true xs [] := by
          intro xs ys m
          induction m with
          | nil => exact .none
          | cons _ _ ih' => exact .kept (.inl rfl) ih'
        exact .kept (.inr ⟨f, h, href⟩) (tail rest)
      | succ k' =>
        simp only [List.take_succ_cons]
        exact .reply h (ih k' (by simpa using hlt) (by simpa using href))

/-! ## Sizes -/

theorem octet_lt (l : List U8) (i : Nat) : octet l i < 256 := by
  unfold octet
  cases l[i]? with
  | none => exact Nat.zero_lt_succ _
  | some x => exact x.hBounds

theorem word_lt (l : List U8) (i : Nat) : word l i < 65536 := by
  unfold word
  have := octet_lt l i
  have := octet_lt l (i + 1)
  omega

theorem long_lt (l : List U8) (i : Nat) : long l i < 2 ^ 32 := by
  unfold long
  have := word_lt l i
  have := word_lt l (i + 2)
  omega

/-! ## Basic conversions between `List U8` and `List UInt8` -/

theorem toWire_ipWire (l : List U8) : toWire (ipWire l) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change a :: toWire (ipWire rest) = a :: rest
    rw [ih]

theorem ipWire_toWire (l : List UInt8) : ipWire (toWire l) = l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    change a :: ipWire (toWire rest) = a :: rest
    rw [ih]

theorem ipWire_inj {a b : List U8} (h : ipWire a = ipWire b) : a = b := by
  have := congrArg toWire h
  rwa [toWire_ipWire, toWire_ipWire] at this

@[simp] theorem ipWire_length (l : List U8) : (ipWire l).length = l.length :=
  List.length_map _

@[simp] theorem ipWire_take (l : List U8) (n : Nat) : ipWire (l.take n) = (ipWire l).take n := by
  unfold ipWire; exact List.map_take ..

@[simp] theorem ipWire_drop (l : List U8) (n : Nat) : ipWire (l.drop n) = (ipWire l).drop n := by
  unfold ipWire; exact List.map_drop ..

theorem byteAt_ipWire (l : List U8) (i : Nat) : byteAt (ipWire l) i = octet l i := by
  unfold byteAt octet ipWire
  rw [List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some b => rfl

theorem be16_ipWire (l : List U8) (i : Nat) : be16 (ipWire l) i = word l i := by
  unfold be16 beNat word
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, byteAt_ipWire]

/-- A packet with no more pieces and no offset is whole. -/
theorem whole_ipWire {l : List U8} (whole : word l 6 % 16384 = 0) : Whole4 (ipWire l) := by
  have high := octet_lt l (6 + 1)
  rw [Whole4, v4MF, v4FragmentOffset, byteAt_ipWire, be16_ipWire, decide_eq_false_iff_not]
  unfold word at *
  omega

theorem be32_ipWire (l : List U8) (i : Nat) : be32 (ipWire l) i = long l i := by
  unfold be32 beNat long word
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, byteAt_ipWire]
  ring

theorem sum16_eq_words16_sum (l : List U8) : sum16 l = (Wire.words16 l).sum := by
  match l with
  | [] => rfl
  | [a] => simp [sum16, Wire.words16]
  | a :: b :: rest =>
    simp only [sum16, Wire.words16, List.sum_cons]
    rw [sum16_eq_words16_sum rest]

theorem sum16_mod_of_checksumVerifies {l : List U8} (h : ChecksumVerifies (ipWire l)) :
    sum16 l % 65535 = 0 := by
  unfold ChecksumVerifies Wire.onesSum at h
  rw [toWire_ipWire, ← sum16_eq_words16_sum, Wire.foldCarries_eq] at h
  split at h <;> omega

theorem checksumVerifies_of_sum16_mod {l : List U8} (hmod : sum16 l % 65535 = 0) (hne : sum16 l ≠ 0) :
    ChecksumVerifies (ipWire l) := by
  unfold ChecksumVerifies Wire.onesSum
  rw [toWire_ipWire, ← sum16_eq_words16_sum, Wire.foldCarries_eq]
  simp only [hne, ↓reduceIte]
  omega

theorem sum16_ne_zero_of_head_ne_zero {l : List U8} (h : octet l 0 ≠ 0) : sum16 l ≠ 0 := by
  cases l with
  | nil => simp [octet] at h
  | cons a rest =>
    have ha : a.val ≠ 0 := by simpa [octet] using h
    cases rest with
    | nil => simp [sum16]; omega
    | cons b more => simp [sum16]; omega

/-! ## Extracting wire fields from `Ipv4Encodes` and `Icmp4Encodes` -/

theorem ipv4Encodes_fields {out : Ipv4Datagram} {f : List U8}
    (enc : Ipv4Encodes out (ipWire f)) (whole : Ipv4Whole out)
    (hihl : out.header.ihl.toNat = 5) (htos : out.header.tos.toNat = 0)
    (httl : out.header.ttl.toNat ≠ 0) (hproto : out.header.protocol.toNat = 1) :
    octet f 0 = 0x45 ∧ octet f 1 = 0 ∧ word f 2 = f.length ∧ word f 6 % 16384 = 0 ∧
    octet f 8 ≠ 0 ∧ octet f 9 = 1 ∧ sum16 (f.take 20) % 65535 = 0 ∧
    long f 12 = out.header.src.toNat ∧ long f 16 = out.header.dst.toNat ∧
    out.payload = ipWire (f.drop 20) ∧ 20 ≤ f.length := by
  obtain ⟨hvalid, hlen, -, -, hmean⟩ := enc
  unfold ipv4Meaning at hmean
  dsimp only at hmean
  split at hmean
  · rename_i hcond
    cases hinterp : interpretAll (frameIpv4Options 20 (slice (ipWire f) 20 (v4HeaderLen (ipWire f) - 20))).items true true with
    | error _ => rw [hinterp] at hmean; cases hmean
    | ok opts =>
      rw [hinterp] at hmean
      obtain rfl := Option.some.inj hmean
      have hlen_f : f.length = v4TotalLength (ipWire f) := by simpa using hlen
      have h20 : 20 ≤ f.length := by simpa using hcond.1
      have hver : v4Version (ipWire f) = 4 := by
        by_contra hne
        exact hvalid .badVersion ⟨Nat.le_trans (by decide) hcond.1, hne⟩
      have hck : ChecksumVerifies ((ipWire f).take (v4HeaderLen (ipWire f))) := by
        by_contra hne
        exact hvalid .badChecksum ⟨hcond.1, hcond.2.1, Nat.le_trans hcond.2.2.1 hcond.2.2.2.1, hne⟩
      have hihl_eq : v4Ihl (ipWire f) = 5 := by
        have hlt : v4Ihl (ipWire f) < 16 := by unfold v4Ihl; omega
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hihl
      have hhl20 : v4HeaderLen (ipWire f) = 20 := by unfold v4HeaderLen; omega
      have hb0_lt : octet f 0 < 256 := octet_lt f 0
      have hb0 : octet f 0 = 0x45 := by
        unfold v4Version at hver
        unfold v4Ihl at hihl_eq
        rw [byteAt_ipWire] at hver hihl_eq
        omega
      have hb1_lt : octet f 1 < 256 := octet_lt f 1
      have hb1 : octet f 1 = 0 := by
        have : (BitVec.ofNat 8 (v4Tos (ipWire f))).toNat = 0 := htos
        unfold v4Tos at this
        rw [byteAt_ipWire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb1_lt] at this
        exact this
      have hw2 : word f 2 = f.length := by
        rw [hlen_f]; unfold v4TotalLength; exact (be16_ipWire f 2).symm
      have hmf : v4MF (ipWire f) = false := whole.2
      have hfo : v4FragmentOffset (ipWire f) = 0 := by
        have hlt : v4FragmentOffset (ipWire f) < 8192 := by unfold v4FragmentOffset; omega
        have : (BitVec.ofNat 13 (v4FragmentOffset (ipWire f))).toNat = 0 := whole.1
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      have hw6 : word f 6 % 16384 = 0 := by
        unfold v4MF at hmf
        unfold v4FragmentOffset at hfo
        rw [byteAt_ipWire, decide_eq_false_iff_not] at hmf
        rw [be16_ipWire] at hfo
        have := octet_lt f (6 + 1)
        unfold word at hfo ⊢
        omega
      have hb8_lt : octet f 8 < 256 := octet_lt f 8
      have hb8 : octet f 8 ≠ 0 := by
        have : (BitVec.ofNat 8 (v4Ttl (ipWire f))).toNat ≠ 0 := httl
        unfold v4Ttl at this
        rwa [byteAt_ipWire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb8_lt] at this
      have hb9_lt : octet f 9 < 256 := octet_lt f 9
      have hb9 : octet f 9 = 1 := by
        have : (BitVec.ofNat 8 (v4Protocol (ipWire f))).toNat = 1 := hproto
        unfold v4Protocol at this
        rwa [byteAt_ipWire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb9_lt] at this
      have hsum : sum16 (f.take 20) % 65535 = 0 := by
        rw [hhl20, ← ipWire_take] at hck
        exact sum16_mod_of_checksumVerifies hck
      have hsrc_lt : long f 12 < 2 ^ 32 := long_lt f 12
      have hsrc : long f 12 = (BitVec.ofNat 32 (v4Src (ipWire f))).toNat := by
        unfold v4Src
        rw [be32_ipWire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_lt]
      have hdst_lt : long f 16 < 2 ^ 32 := long_lt f 16
      have hdst : long f 16 = (BitVec.ofNat 32 (v4Dst (ipWire f))).toNat := by
        unfold v4Dst
        rw [be32_ipWire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]
      have hpay : slice (ipWire f) (v4HeaderLen (ipWire f)) (v4TotalLength (ipWire f) - v4HeaderLen (ipWire f)) =
          ipWire (f.drop 20) := by
        rw [hhl20, ← hlen_f, ipWire_drop]
        unfold slice
        rw [List.take_of_length_le (by simp)]
      exact ⟨hb0, hb1, hw2, hw6, hb8, hb9, hsum, hsrc, hdst, hpay, h20⟩
  · cases hmean

theorem icmp4Encodes_checksum {x : Icmp4Message} {m : List U8} (enc : Icmp4Encodes x (ipWire m))
    (h4 : 4 ≤ m.length) : sum16 m % 65535 = 0 := by
  have hck : ChecksumVerifies (ipWire m) := by
    by_contra hne
    exact enc.1 .badChecksum ⟨by simpa using h4, hne⟩
  exact sum16_mod_of_checksumVerifies hck

/-- The octets of an Echo Reply. -/
theorem echoReply_meaning {m : List UInt8} {c : BitVec 8} {id sq : BitVec 16} {data : List UInt8}
    (reads : icmp4Meaning m = some (.echoReply c id sq data)) :
    icmpType m = 0 ∧ 8 ≤ m.length ∧ c = BitVec.ofNat 8 (icmpCode m) ∧ id = BitVec.ofNat 16 (be16 m 4) ∧
      sq = BitVec.ofNat 16 (be16 m 6) ∧ data = m.drop 8 := by
  unfold icmp4Meaning at reads
  generalize kind : icmpType m = t at reads
  dsimp only at reads
  have long : ¬ m.length < icmp4MinLength t := by
    intro short
    rw [ite_eq_left short] at reads
    cases reads
  rw [ite_eq_right long] at reads
  by_cases zero : t = 0
  · rw [ite_eq_left zero] at reads
    cases reads
    subst zero
    exact ⟨rfl, Nat.le_of_not_lt long, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right zero] at reads
    repeat
      obtain ⟨-, reads⟩ | ⟨-, reads⟩ := ite_eq_iff.mp reads
      · cases reads
    cases reads

/-- The octets of a Destination Unreachable. -/
theorem unreachable_meaning {m : List UInt8} {c : BitVec 8} {next : Option (BitVec 16)} {data : List UInt8}
    (reads : icmp4Meaning m = some (.destinationUnreachable c next data)) :
    icmpType m = 3 ∧ 8 ≤ m.length ∧ c = BitVec.ofNat 8 (icmpCode m) ∧ data = m.drop 8 := by
  unfold icmp4Meaning at reads
  generalize kind : icmpType m = t at reads
  dsimp only at reads
  have long : ¬ m.length < icmp4MinLength t := by
    intro short
    rw [ite_eq_left short] at reads
    cases reads
  rw [ite_eq_right long] at reads
  by_cases three : t = 3
  · subst three
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at reads
    cases reads
    exact ⟨rfl, Nat.le_of_not_lt long, rfl, rfl⟩
  · rw [ite_eq_right three] at reads
    repeat
      obtain ⟨-, reads⟩ | ⟨-, reads⟩ := ite_eq_iff.mp reads
      · cases reads
    cases reads

theorem word_drop (l : List U8) (n i : Nat) : word (l.drop n) i = word l (n + i) := by
  simp [word, octet_drop, Nat.add_assoc]

/-- Two texts that agree on a word and behind it agree from the word on. -/
theorem drop_of_word {f p : List U8} {i : Nat} (same : word f i = word p i) (long : i + 1 < f.length)
    (longer : i + 1 < p.length) (behind : f.drop (i + 2) = p.drop (i + 2)) : f.drop i = p.drop i := by
  simp only [word, octet, List.getElem?_eq_getElem long, List.getElem?_eq_getElem longer,
    List.getElem?_eq_getElem (Nat.lt_of_succ_lt long), List.getElem?_eq_getElem (Nat.lt_of_succ_lt longer),
    Option.map_some, Option.getD_some] at same
  rw [List.drop_eq_getElem_cons (Nat.lt_of_succ_lt long), List.drop_eq_getElem_cons long,
    List.drop_eq_getElem_cons (Nat.lt_of_succ_lt longer), List.drop_eq_getElem_cons longer, behind,
    show f[i] = p[i] from UScalar.eq_of_val_eq (by scalar_tac),
    show f[i + 1] = p[i + 1] from UScalar.eq_of_val_eq (by scalar_tac)]

theorem answersEcho_of_encodes {p f : List U8} {out : Ipv4Datagram} {id seq : BitVec 16}
    (enc : Ipv4Encodes out (ipWire f)) (whole : Ipv4Whole out)
    (hihl : out.header.ihl.toNat = 5) (htos : out.header.tos.toNat = 0)
    (httl : out.header.ttl.toNat ≠ 0) (hproto : out.header.protocol.toNat = 1)
    (hsrc : out.header.src.toNat = long p 16) (hdst : out.header.dst.toNat = long p 12)
    (hicmp : Icmp4Encodes (.echoReply 0 id seq (ipWire (p.drop 28))) out.payload)
    (hid : id.toNat = word p 24) (hseq : seq.toNat = word p 26)
    (hp28 : 28 ≤ p.length) :
    AnswersEcho p f := by
  obtain ⟨hb0, hb1, hw2, hw6, hb8, hb9, hsum, hsrc', hdst', hpay, hf20⟩ :=
    ipv4Encodes_fields enc whole hihl htos httl hproto
  rw [hpay] at hicmp
  obtain ⟨kind, least, code, ident, sequence, data⟩ := echoReply_meaning hicmp.2.1
  simp only [icmpType, icmpCode, byteAt_ipWire, be16_ipWire, octet_drop, word_drop, ipWire_length,
    List.length_drop, Nat.reduceAdd] at kind least code ident sequence
  have same : f.drop 28 = p.drop 28 := ipWire_inj (by simpa [List.drop_drop] using data.symm)
  have length : f.length = p.length := by
    have := congrArg List.length same
    simp only [List.length_drop] at this
    omega
  have word24 : word f 24 = word p 24 := by
    rw [← hid, ident, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt f 24)]
  have word26 : word f 26 = word p 26 := by
    rw [← hseq, sequence, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt f 26)]
  exact ⟨⟨hb0, hw2, hw6, hb8, hb9, hsum, hsrc'.trans hsrc, hdst'.trans hdst,
      icmp4Encodes_checksum hicmp (by simp; omega)⟩, hb1, length, kind,
    by simpa [Nat.mod_eq_of_lt (octet_lt f 21)] using (congrArg BitVec.toNat code).symm,
    drop_of_word word24 (by omega) (by omega) (drop_of_word word26 (by omega) (by omega) same)⟩

/-- The error quotes the packet from its first octet, at least 28 octets of it or the whole packet. -/
theorem unreachable4_of_encodes {p f quote : List U8} {out : Ipv4Datagram} {code : BitVec 8}
    (enc : Ipv4Encodes out (ipWire f)) (whole : Ipv4Whole out)
    (hihl : out.header.ihl.toNat = 5) (htos : out.header.tos.toNat = 0)
    (httl : out.header.ttl.toNat ≠ 0) (hproto : out.header.protocol.toNat = 1)
    (hsrc : out.header.src.toNat = long p 16) (hdst : out.header.dst.toNat = long p 12)
    (hcode : code.toNat = 2 ∨ code.toNat = 3)
    (hicmp : Icmp4Encodes (.destinationUnreachable code none (ipWire quote)) out.payload)
    (hquote : quote <+: p) (hleast : min p.length 28 ≤ quote.length) (hmost : f.length ≤ 576) :
    Unreachable4 code.toNat p f := by
  obtain ⟨hb0, hb1, hw2, hw6, hb8, hb9, hsum, hsrc', hdst', hpay, hf20⟩ :=
    ipv4Encodes_fields enc whole hihl htos httl hproto
  rw [hpay] at hicmp
  obtain ⟨kind, least, codeIs, data⟩ := unreachable_meaning hicmp.2.1
  have byte20 : octet f 20 = 3 := by
    simpa only [icmpType, byteAt_ipWire, octet_drop, Nat.reduceAdd] using kind
  have byte21 : icmpCode (ipWire (f.drop 20)) = code.toNat := by
    rw [codeIs, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by unfold icmpCode; rw [byteAt_ipWire]; exact octet_lt _ _)).symm
  have unused : ∀ i ∈ [4, 5, 6, 7], octet f (20 + i) = 0 := fun i among => by
    have zero := hicmp.2.2.2.1 i (by
      rw [kind, byte21]
      rcases hcode with is | is <;> rw [is] <;> exact among)
    rwa [byteAt_ipWire, octet_drop] at zero
  have quoted : f.drop 28 = quote := ipWire_inj (by simpa [List.drop_drop] using data.symm)
  have length : f.length - 28 = quote.length := by rw [← quoted, List.length_drop]
  have words : long f 24 = 0 := by
    unfold long word
    rw [show octet f 24 = 0 from unused 4 (by simp), show octet f (24 + 1) = 0 from unused 5 (by simp),
      show octet f (24 + 2) = 0 from unused 6 (by simp), show octet f (24 + 2 + 1) = 0 from unused 7 (by simp)]
  simp only [ipWire_length, List.length_drop] at least
  exact ⟨⟨hb0, hw2, hw6, hb8, hb9, hsum, hsrc'.trans hsrc, hdst'.trans hdst,
      icmp4Encodes_checksum hicmp (by simp; omega)⟩, by rw [hb1], byte20,
    by simpa only [icmpCode, byteAt_ipWire, octet_drop, Nat.reduceAdd] using byte21, words, hmost, by omega,
    by rw [quoted]; exact hquote⟩

theorem octet_append {l : List U8} (more : List U8) {i : Nat} (inside : i < l.length) :
    octet (l ++ more) i = octet l i := by
  simp [octet, List.getElem?_append_left inside]

/-- The two octets of a number. -/
theorem pair_of_word {l : List U8} {i : Nat} {a b : U8} (is : word l i = a.val * 256 + b.val) (long : i + 1 < l.length) :
    (l.drop i).take 2 = [a, b] := by
  have first : i < l.length := Nat.lt_of_succ_lt long
  simp only [word, octet, List.getElem?_eq_getElem first, List.getElem?_eq_getElem long, Option.map_some,
    Option.getD_some] at is
  have small := l[i + 1].hBounds
  have small' := b.hBounds
  rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons long, List.take_succ_cons, List.take_succ_cons,
    List.take_zero, UScalar.eq_of_val_eq (i := l[i]) (j := a) (by scalar_tac),
    UScalar.eq_of_val_eq (i := l[i + 1]) (j := b) (by scalar_tac)]

end StackAccept
