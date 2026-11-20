import FictionetProtoTlsPz
import PzVar
import TlsProtoSpec

/-! # TLS records, handshake messages and a certificate entry's status

Three readers in `protocols/tls/src/tls.rs`, each built from one
`fictionet-pz` combinator, against the wire grammar of the spec
(`TlsProtoSpec`, RFC 8446):

* `PlaintextRecord` (`cover`): `plain_read_eq` says what `read` gives on
  any slice; `plain_sound` that a record it reads is `tlsPlaintextG`'s
  encoding of the record, passes the receiver's checks of section 5.1, and
  the rest is what follows; `plain_complete` that every such encoding is
  read back. `plain_header_spec`: the header `header` writes, then the
  fragment, is the encoding.
* `Handshake` (`take_prefixed`): `hs_read_eq`, `hs_sound`,
  `hs_complete` and `hs_header_spec` against `handshakeG` (section 4).
* `EntryStatus` (a `Choice`): `status_read_eq`, `status_sound` and
  `status_complete` against `certificateStatusG` (section 4.4.2.1, RFC 6066
  section 8); any other status type is `Error.Value`.

Every theorem is about the Aeneas translation; the combinators' own
theorems are in `pz/verification/PzVar.lean`. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls

namespace TlsRecord

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A translated octet as the spec's. -/
def oct (b : U8) : UInt8 := ⟨b.bv⟩

/-- Translated octets as the spec's. -/
def octs (l : List U8) : Tls.Bytes := l.map oct

@[simp] theorem oct_toNat (b : U8) : (oct b).toNat = b.val := rfl

theorem oct_inj {a b : U8} (h : oct a = oct b) : a = b := by
  have : a.val = b.val := by rw [← oct_toNat, ← oct_toNat, h]
  exact UScalar.eq_of_val_eq this


theorem ofNat_oct (b : U8) : UInt8.ofNat b.val = oct b := by
  apply UInt8.toNat_inj.mp
  have := b.hBounds
  simp [UInt8.toNat_ofNat, UScalarTy.numBits] at this ⊢

@[simp] theorem octs_length (l : List U8) : (octs l).length = l.length := List.length_map _
theorem octs_append (a b : List U8) : octs (a ++ b) = octs a ++ octs b := List.map_append
theorem octs_cons (a : U8) (l : List U8) : octs (a :: l) = oct a :: octs l := rfl

theorem octs_inj {a b : List U8} (h : octs a = octs b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [octs]
  | cons x xs ih =>
    cases b with
    | nil => simp [octs] at h
    | cons y ys =>
      simp only [octs_cons, List.cons.injEq] at h
      rw [oct_inj h.1, ih h.2]

/-- `be 2` of a two-octet number is its octets. -/
theorem be2 (x y : U8) : Tls.be 2 (x.val * 256 + y.val) = [oct x, oct y] := by
  have hx := x.hBounds; have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  have h1 : (x.val * 256 + y.val) / 256 ^ 1 % 256 = x.val := by omega
  have h0 : (x.val * 256 + y.val) / 256 ^ 0 % 256 = y.val := by omega
  simp only [Tls.be, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append, List.singleton_append, h1, h0,
    ofNat_oct]

/-- `be 3` of a three-octet number is its octets. -/
theorem be3 (x y z : U8) :
    Tls.be 3 ((x.val * 256 + y.val) * 256 + z.val) = [oct x, oct y, oct z] := by
  have hx := x.hBounds; have hy := y.hBounds; have hz := z.hBounds
  simp only [UScalarTy.numBits] at hx hy hz
  have h2 : ((x.val * 256 + y.val) * 256 + z.val) / 256 ^ 2 % 256 = x.val := by omega
  have h1 : ((x.val * 256 + y.val) * 256 + z.val) / 256 ^ 1 % 256 = y.val := by omega
  have h0 : ((x.val * 256 + y.val) * 256 + z.val) / 256 ^ 0 % 256 = z.val := by omega
  simp only [Tls.be, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append, List.singleton_append, h2, h1,
    h0, ofNat_oct]

/-- The octets of a number below `2^16` that `be 2` writes, read back. -/
theorem be2_octets (n : Nat) (h : n < 2 ^ 16) :
    ∃ x y : U8, Tls.be 2 n = [oct x, oct y] ∧ x.val * 256 + y.val = n := by
  refine ⟨⟨BitVec.ofNat 8 (n / 256)⟩, ⟨BitVec.ofNat 8 (n % 256)⟩, ?_, ?_⟩
  · have := be2 ⟨BitVec.ofNat 8 (n / 256)⟩ ⟨BitVec.ofNat 8 (n % 256)⟩
    have hv : (⟨BitVec.ofNat 8 (n / 256)⟩ : U8).val * 256 + (⟨BitVec.ofNat 8 (n % 256)⟩ : U8).val = n := by
      simp [UScalar.val]; omega
    rw [hv] at this; exact this
  · simp [UScalar.val]; omega

theorem be3_octets (n : Nat) (h : n < 2 ^ 24) :
    ∃ x y z : U8, Tls.be 3 n = [oct x, oct y, oct z] ∧ (x.val * 256 + y.val) * 256 + z.val = n := by
  refine ⟨⟨BitVec.ofNat 8 (n / 65536)⟩, ⟨BitVec.ofNat 8 (n / 256 % 256)⟩, ⟨BitVec.ofNat 8 (n % 256)⟩, ?_, ?_⟩
  · have := be3 ⟨BitVec.ofNat 8 (n / 65536)⟩ ⟨BitVec.ofNat 8 (n / 256 % 256)⟩ ⟨BitVec.ofNat 8 (n % 256)⟩
    have hv : ((⟨BitVec.ofNat 8 (n / 65536)⟩ : U8).val * 256 + (⟨BitVec.ofNat 8 (n / 256 % 256)⟩ : U8).val) * 256
        + (⟨BitVec.ofNat 8 (n % 256)⟩ : U8).val = n := by
      simp [UScalar.val]; omega
    rw [hv] at this; exact this
  · simp [UScalar.val]; omega

/-- A list of at least `k` octets, cut after them. -/
theorem take_drop_get (l : List U8) (i : Nat) (h : i < l.length) :
    l = l.take i ++ l[i]! :: l.drop (i + 1) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-! ## Plaintext records (`cover`) -/

/-- The content type octet. -/
def ctOf (s : Slice U8) : U8 := s.val[0]!
/-- The legacy version. -/
def verOf (s : Slice U8) : Std.U16 := core.num.U16.from_be_bytes (Std.Array.make 2#usize [s.val[1]!, s.val[2]!])
/-- The length field's number. -/
def lenOf (s : Slice U8) : Nat := s.val[3]!.val * 256 + s.val[4]!.val

/-- The record `read` gives on `s`, when it gives one. -/
def recOf (s : Slice U8) : tls.PlaintextRecord :=
  { content_type := ctOf s, legacy_version := verOf s,
    fragment := Pz.front (Pz.after s 5) (lenOf s) }

/-- What `PlaintextRecord::read` gives on any slice. -/
def plainOf (s : Slice U8) : core.result.Result (tls.PlaintextRecord × Slice U8) tls.Error :=
  if s.length < 5 then .Err tls.CUT
  else if (ctOf s).val < 20 ∨ 24 < (ctOf s).val then .Err .Value
  else if 16384 < lenOf s ∨ (lenOf s = 0 ∧ (ctOf s).val ≠ 23) then .Err .Length
  else if s.length < 5 + lenOf s then .Err tls.CUT
  else .Ok (recOf s, Pz.after s (5 + lenOf s))

theorem head_get (s : Slice U8) (N : Usize) (h : ¬ s.length < N.val) (i : Nat) (hi : i < N.val) :
    (Pz.headOf N s h).val[i]! = s.val[i]! := by
  rw [Pz.headOf_val]; exact Pz.take_get _ _ _ hi

theorem after_after (s : Slice U8) (a b : Nat) : Pz.after (Pz.after s a) b = Pz.after s (a + b) := by
  rw [Slice.eq_iff]; simp [List.drop_drop, Nat.add_comm]

theorem plain_read_eq (s : Slice U8) :
    tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (plainOf s) := by
  unfold tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read
  rw [Pz.split_eq]
  by_cases h5 : s.length < 5
  · have : s.length < (5#usize).val := by simpa using h5
    simp [this, plainOf, h5]
  · have h5' : ¬ s.length < (5#usize).val := by simpa using h5
    have hlen : 5 ≤ s.val.length := by simp [Slice.length] at h5; omega
    obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ :
        ∃ a0 a1 a2 a3 a4 tl, s.val = a0 :: a1 :: a2 :: a3 :: a4 :: tl := by
      match s.val, hlen with
      | a0 :: a1 :: a2 :: a3 :: a4 :: tl, _ => exact ⟨a0, a1, a2, a3, a4, tl, rfl⟩
    have hb := Pz.be16_val a3 a4
    have hz : core.num.U16.from_be_bytes (Std.Array.make 2#usize [a3, a4]) = 0#u16 ↔
        a3.val * 256 + a4.val = 0 := by
      rw [← hb]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    simp only [h5', ↓reduceDIte, bind_ok]
    simp [tls.PlaintextHeader.pz_read_eq, tls.PlaintextHeader.ofBytes, Pz.u16_get,
      Pz.cover_all_eq, Pz.drop_after, Pz.headOf_val, hs, hb, hz, plainOf, recOf, ctOf, verOf, lenOf,
      core.convert.num.FromUsizeU16.from_val_eq, lift, h5, after_after]
    split_ifs <;> simp_all <;> omega


theorem split5 (l : List U8) (h : 5 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 tl, l = a0 :: a1 :: a2 :: a3 :: a4 :: tl := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: tl, _ => exact ⟨_, _, _, _, _, _, rfl⟩

/-- A 16-bit number's octets, as `to_be_bytes` writes them, are `be 2` of it. -/
theorem octs_to_be (x : Std.U16) : octs (core.num.U16.to_be_bytes x).val = Tls.be 2 x.val := by
  have hl := (core.num.U16.to_be_bytes x).property
  have hv := Pz.be16_from_to x
  match h : (core.num.U16.to_be_bytes x).val, hl with
  | [p, q], _ =>
    have ha : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [p, q] := Std.Array.ext _ _ (by simp [h])
    rw [ha] at hv
    have := Pz.be16_val p q
    rw [hv] at this
    rw [this, be2]; rfl

/-- The spec's record for a translated one. -/
def specOf (r : tls.PlaintextRecord) : Tls.TLSPlaintext :=
  { ctype := oct r.content_type, legacyRecordVersion := ⟨r.legacy_version.bv⟩,
    fragment := octs r.fragment.val }

/-- The checks RFC 8446 section 5.1 asks of a received plaintext record that
the reader makes: a defined content type, at most 2^14 octets, and an empty
fragment only for application data. -/
def Accepts (r : Tls.TLSPlaintext) : Prop :=
  20 ≤ r.ctype.toNat ∧ r.ctype.toNat ≤ 24 ∧ r.fragment.length ≤ 2 ^ 14 ∧
    (r.fragment.length = 0 → r.ctype = Tls.ContentType.applicationData)

theorem u16_ver (a1 a2 : U8) :
    Tls.u16 ⟨(core.num.U16.from_be_bytes (Std.Array.make 2#usize [a1, a2])).bv⟩ = [oct a1, oct a2] := by
  have := Pz.be16_val a1 a2
  unfold Tls.u16
  rw [← be2]; congr 1


/-- The facts a read record rests on: at least five octets, a defined
content type, an accepted length, and the fragment there. -/
theorem plain_ok (s : Slice U8) (r : tls.PlaintextRecord) (rest : Slice U8)
    (h : plainOf s = .Ok (r, rest)) :
    ¬ s.length < 5 ∧ ¬ ((ctOf s).val < 20 ∨ 24 < (ctOf s).val) ∧
      ¬ (16384 < lenOf s ∨ (lenOf s = 0 ∧ (ctOf s).val ≠ 23)) ∧ ¬ s.length < 5 + lenOf s ∧
      r = recOf s ∧ rest = Pz.after s (5 + lenOf s) := by
  unfold plainOf at h
  by_cases h1 : s.length < 5
  · simp [h1] at h
  by_cases h2 : (ctOf s).val < 20 ∨ 24 < (ctOf s).val
  · simp [h1, h2] at h
  by_cases h3 : 16384 < lenOf s ∨ (lenOf s = 0 ∧ (ctOf s).val ≠ 23)
  · simp only [h1, h2, h3, ↓reduceIte] at h; cases h
  by_cases h4 : s.length < 5 + lenOf s
  · simp only [h1, h2, h3, h4, ↓reduceIte] at h; cases h
  simp only [h1, h2, h3, h4, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  exact ⟨h1, h2, h3, h4, h.1.symm, h.2.symm⟩

/-- A record `read` gives is the encoding of the spec's record, passes the
receiver's checks, and the rest is what follows it. -/
theorem plain_sound (s : Slice U8) (r : tls.PlaintextRecord) (rest : Slice U8)
    (h : tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r, rest))) :
    ∃ n, Tls.tlsPlaintextG.Parses (octs (s.val.take n)) (specOf r) ∧ Accepts (specOf r) ∧
      rest.val = s.val.drop n := by
  rw [plain_read_eq, ok.injEq] at h
  obtain ⟨h1, h2, h3, h4, rfl, rfl⟩ := plain_ok s r rest h
  have hlen : 5 ≤ s.val.length := by simp [Slice.length] at h1; omega
  obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 _ hlen
  simp only [recOf, ctOf, lenOf, verOf, hs, Slice.length, List.length_cons] at h2 h3 h4 ⊢
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h2 h3 h4 ⊢
  have hL : a3.val * 256 + a4.val ≤ tl.length := by omega
  have hf : (List.take (a3.val * 256 + a4.val) tl).length = a3.val * 256 + a4.val := by
    simp; omega
  refine ⟨5 + (a3.val * 256 + a4.val), ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Tls.tlsPlaintextG, specOf, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.tlsPlaintextG, specOf, Pz.front_val, Pz.after_val, hs, u16_ver, octs_length,
      List.drop_succ_cons, List.drop_zero, hf, be2, Tls.u8]
    rw [Nat.add_comm 5]
    simp [octs, List.take_succ_cons]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [specOf, oct_toNat, Pz.front_val, Pz.after_val, hs, octs_length,
        List.drop_succ_cons, List.drop_zero, hf]
    · omega
    · omega
    · omega
    · intro h0
      have h23 : a0.val = 23 := by omega
      apply UInt8.toNat_inj.mp
      simp [Tls.ContentType.applicationData, h23]
  · simp [hs, Nat.add_comm 5]

/-- Every valid encoding of a record the receiver accepts, followed by
anything, is read back: the record, and the rest. -/
theorem plain_complete (r : Tls.TLSPlaintext) (ha : Accepts r) (s : Slice U8) (tail : List U8)
    (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail) :
    ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
      specOf r' = r ∧ rest.val = tail := by
  obtain ⟨hc1, hc2, hf, hempty⟩ := ha
  obtain ⟨x, y, hxy, hv⟩ := be2_octets r.legacyRecordVersion.toNat (UInt16.toNat_lt _)
  obtain ⟨p, q, hpq, hn⟩ := be2_octets r.fragment.length (by omega)
  simp only [Tls.tlsPlaintextG, Tls.u8, Tls.u16, hxy, hpq] at hb
  have hlen : 5 ≤ s.val.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 _ hlen
  rw [hs] at hb
  simp only [octs_cons, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.cons.injEq] at hb
  obtain ⟨h0, h1, h2, h3, h4, htl⟩ := hb
  have e1 := oct_inj h1; have e2 := oct_inj h2; have e3 := oct_inj h3; have e4 := oct_inj h4
  have hL : a3.val * 256 + a4.val = r.fragment.length := by rw [e3, e4]; exact hn
  have htl' : tl.length = r.fragment.length + tail.length := by
    have := congrArg List.length htl; simp at this; omega
  have hct : a0.val = r.ctype.toNat := by rw [← oct_toNat, h0]
  have hlen' : s.length = 5 + tl.length := by simp [Slice.length, hs]; omega
  have hc : plainOf s = .Ok (recOf s, Pz.after s (5 + lenOf s)) := by
    have hcs : ctOf s = a0 := by simp [ctOf, hs]
    have hls : lenOf s = r.fragment.length := by simp [lenOf, hs]; exact hL
    unfold plainOf
    rw [hcs, hls]
    have g1 : ¬ s.length < 5 := by omega
    have g2 : ¬ (a0.val < 20 ∨ 24 < a0.val) := by omega
    have g3 : ¬ (16384 < r.fragment.length ∨ (r.fragment.length = 0 ∧ a0.val ≠ 23)) := by
      intro h
      rcases h with h | ⟨h, h'⟩
      · omega
      · apply h'
        rw [hct, hempty h]; rfl
    have g4 : ¬ s.length < 5 + r.fragment.length := by omega
    simp only [g1, g2, g3, g4, ↓reduceIte]
  refine ⟨_, _, by rw [plain_read_eq, hc], ?_, ?_⟩
  · have hls : lenOf s = r.fragment.length := by simp [lenOf, hs]; exact hL
    cases r with
    | mk ctype ver frag =>
      simp only [specOf, recOf, Tls.TLSPlaintext.mk.injEq]
      refine ⟨by simpa [ctOf, hs] using h0, ?_, ?_⟩
      · apply UInt16.toNat_inj.mp
        show (verOf s).val = ver.toNat
        simp only [verOf, hs, List.getElem!_cons_zero, List.getElem!_cons_succ]
        rw [Pz.be16_val, e1, e2]; exact hv
      · simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero, hls]
        have := congrArg (List.take frag.length) htl
        simpa [octs, List.map_take] using this
  · have hls : lenOf s = r.fragment.length := by simp [lenOf, hs]; exact hL
    simp only [Pz.after_val, hs, hls]
    apply octs_inj
    have := congrArg (List.drop r.fragment.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this


theorem oct_app (b : U8) : oct b = Tls.ContentType.applicationData ↔ b.val = 23 := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    simpa [Tls.ContentType.applicationData] using this
  · intro h
    apply UInt8.toNat_inj.mp
    simp [h, Tls.ContentType.applicationData]

theorem slice_len (s : Slice U8) : (Slice.len s).val = s.val.length := by simp [Slice.len]

/-- The header `header` writes for a record the receiver accepts, then the
fragment, is the record's encoding. -/
theorem plain_header_spec (r : tls.PlaintextRecord) (ha : Accepts (specOf r)) :
    ∃ h, tls.PlaintextRecord.header r = ok (.Ok h) ∧
      octs h.val ++ octs r.fragment.val = Tls.tlsPlaintextG.enc (specOf r) := by
  obtain ⟨c1, c2, hf, he⟩ := ha
  simp only [specOf, oct_toNat, octs_length, oct_app] at c1 c2 hf he
  have hcast : (UScalar.cast .U16 (Slice.len r.fragment)).val = r.fragment.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> rw [slice_len]
    simp [UScalarTy.numBits]; omega
  have key : tls.PlaintextRecord.header r = ok (.Ok (tls.PlaintextHeader.toBytes
      { content_type := r.content_type, legacy_version := core.num.U16.to_be_bytes r.legacy_version,
        length := core.num.U16.to_be_bytes (UScalar.cast .U16 (Slice.len r.fragment)) })) := by
    unfold tls.PlaintextRecord.header
    simp [Pz.u16_new, tls.PlaintextHeader.pz_write_eq, lift, slice_len]
    split_ifs <;> simp_all <;> omega
  refine ⟨_, key, ?_⟩
  have hv : (⟨r.legacy_version.bv⟩ : UInt16).toNat = r.legacy_version.val := rfl
  simp only [tls.PlaintextHeader.toBytes_val, tls.PlaintextHeader.bytes, octs_append, octs_to_be,
    Tls.tlsPlaintextG, specOf, Tls.u8, Tls.u16, octs_length, hcast, hv, List.append_assoc]
  rfl

/-- `header` refuses a record the receiver would not accept. -/
theorem plain_header_refuses (r : tls.PlaintextRecord) (ha : ¬ Accepts (specOf r)) :
    ∃ e, tls.PlaintextRecord.header r = ok (.Err e) := by
  simp only [Accepts, specOf, oct_toNat, octs_length, oct_app] at ha
  unfold tls.PlaintextRecord.header
  simp [Pz.u16_new, tls.PlaintextHeader.pz_write_eq, lift, slice_len]
  split_ifs <;> simp_all

/-! ## Handshake messages (`take_prefixed`) -/

/-- The 24-bit number in octets 1 to 3. -/
def len24 (s : Slice U8) : Nat := (s.val[1]!.val * 256 + s.val[2]!.val) * 256 + s.val[3]!.val

/-- What `Handshake::read` gives on any slice. -/
def hsOf (s : Slice U8) : core.result.Result (tls.Handshake × Slice U8) tls.Error :=
  if s.length < 4 then .Err tls.CUT
  else if s.length < 4 + len24 s then .Err tls.CUT
  else .Ok ({ kind := s.val[0]!, body := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))

theorem split4 (l : List U8) (h : 4 ≤ l.length) : ∃ a0 a1 a2 a3 tl, l = a0 :: a1 :: a2 :: a3 :: tl := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: tl, _ => exact ⟨_, _, _, _, _, rfl⟩

theorem front13 (s : Slice U8) (n : Nat) : Pz.front (Pz.after (Pz.after s 1) 3) n = Pz.front (Pz.after s 4) n := by
  rw [after_after]

theorem after13 (s : Slice U8) (n : Nat) : Pz.after (Pz.after s 1) (3 + n) = Pz.after s (4 + n) := by
  rw [after_after, ← Nat.add_assoc]

theorem after1_length (s : Slice U8) : (Pz.after s 1).length = s.val.length - 1 := by
  simp [Slice.length]

/-- A 24-bit length field after one octet, cut short. -/
theorem prefixed_short (s : Slice U8) (h : s.val.length < 4) :
    fictionet_pz.take_prefixed fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3 (Pz.after s 1) =
      ok none := by
  rw [Pz.take_prefixed_eq _ _ Pz.u24_counts]
  have : (Pz.after s 1).length < (3#usize).val := by rw [after1_length]; simp; omega
  simp only [this, ↓reduceIte]

/-- A 24-bit length field after one octet, and the octets it counts. -/
theorem prefixed_eq (s : Slice U8) (a0 a1 a2 a3 : U8) (tl : List U8)
    (hs : s.val = a0 :: a1 :: a2 :: a3 :: tl) :
    fictionet_pz.take_prefixed fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3 (Pz.after s 1) =
      ok (if tl.length < len24 s then none
        else some (Pz.front (Pz.after s 4) (len24 s), Pz.after s (4 + len24 s))) := by
  rw [Pz.take_prefixed_eq _ _ Pz.u24_counts]
  have h3 : (3#usize : Usize).val = 3 := rfl
  have hl : (Pz.after s 1).length = tl.length + 3 := by rw [after1_length, hs]; simp
  have e : ((List.take 3 (Pz.after s 1).val)[0]!.val * 256 + (List.take 3 (Pz.after s 1).val)[1]!.val)
      * 256 + (List.take 3 (Pz.after s 1).val)[2]!.val = len24 s := by
    simp [hs, len24]
  simp only [h3, e, front13, after13, hl]
  have g : ¬ tl.length + 3 < 3 := by omega
  by_cases h : tl.length < len24 s
  · have : tl.length + 3 < 3 + len24 s := by omega
    simp only [g, h, this, ↓reduceIte]
  · have : ¬ tl.length + 3 < 3 + len24 s := by omega
    simp only [g, h, this, ↓reduceIte]

theorem hs_read_eq (s : Slice U8) :
    tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (hsOf s) := by
  unfold tls.Handshake.Insts.Fictionet_pzReadAError.read
  rw [Pz.split_eq]
  by_cases h1 : s.length < 1
  · have h1' : s.length < (1#usize).val := by simpa using h1
    have h4 : s.length < 4 := by omega
    simp only [h1', ↓reduceDIte]
    simp [hsOf, h4]
  · have h1' : ¬ s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte, bind_ok]
    by_cases h4 : s.length < 4
    · simp [Pz.drop_after, prefixed_short s h4, hsOf, h4, Pz.arr_index]
    · have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
      obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
      have hsl : s.length = tl.length + 4 := by simp [Slice.length, hs]
      have hk : s.val[0]! = a0 := by rw [hs]; rfl
      by_cases h5 : tl.length < len24 s
      · have hc : hsOf s = .Err tls.CUT := by
          have : s.length < 4 + len24 s := by omega
          unfold hsOf; simp only [h4, this, ↓reduceIte]
        simp [Pz.drop_after, prefixed_eq s a0 a1 a2 a3 tl hs, Pz.arr_index, hc, h5]
      · have hc : hsOf s = .Ok ({ kind := a0, body := Pz.front (Pz.after s 4) (len24 s) },
            Pz.after s (4 + len24 s)) := by
          have : ¬ s.length < 4 + len24 s := by omega
          unfold hsOf; simp only [h4, this, ↓reduceIte, hk]
        simp [Pz.drop_after, prefixed_eq s a0 a1 a2 a3 tl hs, Pz.arr_index, hc, h5, Pz.headOf_val, hs]

/-- The spec's message for a translated one. -/
def hsSpec (m : tls.Handshake) : Tls.Handshake := { msgType := oct m.kind, body := octs m.body.val }

/-- A message `read` gives is the encoding of the spec's message, and the
rest is what follows it. -/
theorem hs_sound (s : Slice U8) (m : tls.Handshake) (rest : Slice U8)
    (h : tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m, rest))) :
    ∃ n, Tls.handshakeG.Parses (octs (s.val.take n)) (hsSpec m) ∧ rest.val = s.val.drop n := by
  rw [hs_read_eq, ok.injEq] at h
  unfold hsOf at h
  by_cases h4 : s.length < 4
  · simp only [h4, ↓reduceIte] at h; cases h
  by_cases h5 : s.length < 4 + len24 s
  · simp only [h4, h5, ↓reduceIte] at h; cases h
  simp only [h4, h5, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  simp only [len24, hs, Slice.length, List.length_cons, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at h5 ⊢
  have hL : (a1.val * 256 + a2.val) * 256 + a3.val ≤ tl.length := by omega
  have hf : (List.take ((a1.val * 256 + a2.val) * 256 + a3.val) tl).length =
      (a1.val * 256 + a2.val) * 256 + a3.val := by simp; omega
  have h1 := a1.hBounds; have h2 := a2.hBounds; have h3 := a3.hBounds
  simp only [UScalarTy.numBits] at h1 h2 h3
  refine ⟨4 + ((a1.val * 256 + a2.val) * 256 + a3.val), ⟨?_, ?_⟩, ?_⟩
  · simp only [Tls.handshakeG, hsSpec, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.handshakeG, hsSpec, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf, be3, Tls.u8]
    rw [Nat.add_comm 4]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 4]

/-- Every valid encoding of a message, followed by anything, is read back. -/
theorem hs_complete (m : Tls.Handshake) (hsyn : Tls.handshakeG.syn m) (s : Slice U8) (tail : List U8)
    (hb : octs s.val = Tls.handshakeG.enc m ++ octs tail) :
    ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
      hsSpec m' = m ∧ rest.val = tail := by
  simp only [Tls.handshakeG] at hsyn hb
  obtain ⟨p, q, r, hpqr, hn⟩ := be3_octets m.body.length hsyn
  simp only [Tls.u8, hpqr] at hb
  have hlen : 4 ≤ s.val.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  rw [hs] at hb
  simp only [octs_cons, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.cons.injEq] at hb
  obtain ⟨h0, h1, h2, h3, htl⟩ := hb
  have e1 := oct_inj h1; have e2 := oct_inj h2; have e3 := oct_inj h3
  have hL : len24 s = m.body.length := by
    simp only [len24, hs, List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e1, e2, e3]; exact hn
  have htl' : tl.length = m.body.length + tail.length := by
    have := congrArg List.length htl; simp at this; omega
  have hc : hsOf s = .Ok ({ kind := s.val[0]!, body := Pz.front (Pz.after s 4) (len24 s) },
      Pz.after s (4 + len24 s)) := by
    unfold hsOf
    have g1 : ¬ s.length < 4 := by simp [Slice.length, hs]
    have g2 : ¬ s.length < 4 + len24 s := by rw [hL]; simp [Slice.length, hs]; omega
    simp only [g1, g2, ↓reduceIte]
  refine ⟨_, _, by rw [hs_read_eq, hc], ?_, ?_⟩
  · cases m with
    | mk t body =>
      simp only [hsSpec, Tls.Handshake.mk.injEq]
      refine ⟨by simpa [hs] using h0, ?_⟩
      simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero, hL]
      have := congrArg (List.take body.length) htl
      simpa [octs, List.map_take] using this
  · simp only [Pz.after_val, hs, hL]
    apply octs_inj
    have := congrArg (List.drop m.body.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this

/-- What `U24::new` writes for a number below 2^24: its three octets. -/
theorem u24_new_spec (x : Std.U32) (h : x.val < 2 ^ 24) :
    ∃ p q r : U8, fictionet_pz.byteorder.U24.new x = ok (Std.Array.make 3#usize [p, q, r]) ∧
      (p.val * 256 + q.val) * 256 + r.val = x.val := by
  have hl := (core.num.U32.to_be_bytes x).property
  have hv := Pz.be32_from_to x
  match hb : (core.num.U32.to_be_bytes x).val, hl with
  | [b0, b1, b2, b3], _ =>
    have ha : core.num.U32.to_be_bytes x = Std.Array.make 4#usize [b0, b1, b2, b3] :=
      Std.Array.ext _ _ (by simp [hb])
    rw [ha] at hv
    have hval := Pz.be32_val b0 b1 b2 b3
    rw [hv] at hval
    have h0 := b0.hBounds; have h1 := b1.hBounds; have h2 := b2.hBounds; have h3 := b3.hBounds
    simp only [UScalarTy.numBits] at h0 h1 h2 h3
    refine ⟨b1, b2, b3, ?_, by omega⟩
    simp (disch := simp) only [fictionet_pz.byteorder.U24.new, lift, bind_ok, ha, Pz.arr_index]
    rfl

/-- The header `header` writes for a body below 2^24 octets, then the body,
is the message's encoding. -/
theorem hs_header_spec (m : tls.Handshake) (hb : m.body.val.length < 2 ^ 24) :
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      octs h.val ++ octs m.body.val = Tls.handshakeG.enc (hsSpec m) := by
  have hcast : (UScalar.cast .U32 (Slice.len m.body)).val = m.body.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> rw [slice_len]
    simp [UScalarTy.numBits]; omega
  obtain ⟨p, q, r, hn, hv⟩ := u24_new_spec (UScalar.cast .U32 (Slice.len m.body)) (by rw [hcast]; exact hb)
  rw [hcast] at hv
  refine ⟨Std.Array.make 4#usize [m.kind, p, q, r], ?_, ?_⟩
  · unfold tls.Handshake.header
    have g : ¬ (Slice.len m.body > 16777215#usize) := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [slice_len] at this; simp at this; omega
    simp (disch := simp) only [g, ↓reduceIte, lift, bind_ok, hn, Pz.arr_index]
    rfl
  · simp only [Tls.handshakeG, hsSpec, Tls.u8, octs_length, ← hv, be3]
    simp [octs]

/-- `header` refuses a body of 2^24 octets or more. -/
theorem hs_header_refuses (m : tls.Handshake) (hb : ¬ m.body.val.length < 2 ^ 24) :
    tls.Handshake.header m = ok (.Err .Length) := by
  unfold tls.Handshake.header
  have g : Slice.len m.body > 16777215#usize := by
    apply (UScalar.lt_equiv _ _).mpr; rw [slice_len]; simp; omega
  simp [g]


/-! ## A certificate entry's status (a `Choice`) -/

/-- What the `ocsp(1)` arm gives: the 24-bit length after the tag and at
least one octet of response. -/
def ocspOf (s : Slice U8) : core.result.Result (tls.EntryStatus × Slice U8) tls.Error :=
  if s.length < 4 then .Err tls.CUT
  else if s.length < 4 + len24 s then .Err tls.CUT
  else if len24 s = 0 then .Err .Length
  else .Ok (.Ocsp { response := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))

/-- What `EntryStatus::read` gives on any slice: the tag, then the arm it
selects; `Error.Value` for a tag other than `ocsp(1)`. -/
def statusOf (s : Slice U8) : core.result.Result (tls.EntryStatus × Slice U8) tls.Error :=
  if s.length < 1 then .Err tls.CUT
  else if s.val[0]!.val = 1 then ocspOf s
  else .Err .Value

theorem status_chooses : Pz.Chooses tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1
    (fun a => a.val[0]!) tls.CUT := by
  constructor
  · intro a
    simp [tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1, fictionet_pz.U8.Insts.Fictionet_pzFromWire1,
      fictionet_pz.U8.Insts.Fictionet_pzFromWire1.from_wire, Pz.arr_index]
  · rfl

/-- `StapledOcsp::read` on the octets after the tag. -/
theorem stapled_read_eq (s : Slice U8) :
    tls.StapledOcsp.Insts.Fictionet_pzReadAError.read (Pz.after s 1) = ok (
      if s.length < 4 then .Err tls.CUT
      else if s.length < 4 + len24 s then .Err tls.CUT
      else if len24 s = 0 then .Err .Length
      else .Ok ({ response := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))) := by
  unfold tls.StapledOcsp.Insts.Fictionet_pzReadAError.read
  by_cases h4 : s.length < 4
  · rw [prefixed_short s h4]
    simp only [h4, ↓reduceIte, bind_ok]
  · have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
    obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
    have hsl : s.length = tl.length + 4 := by simp [Slice.length, hs]
    rw [prefixed_eq s a0 a1 a2 a3 tl hs]
    by_cases h5 : tl.length < len24 s
    · have g : s.length < 4 + len24 s := by omega
      simp only [h4, h5, g, ↓reduceIte, bind_ok]
    · have g : ¬ s.length < 4 + len24 s := by omega
      have hfl : (Pz.front (Pz.after s 4) (len24 s)).length = len24 s := by
        simp [Slice.length, hs]; omega
      have hb : core.slice.Slice.is_empty (Pz.front (Pz.after s 4) (len24 s)) =
          ok (decide (len24 s = 0)) := by
        simp only [core.slice.Slice.is_empty, hfl]
      simp only [h4, h5, g, ↓reduceIte, bind_ok]
      show (do
        let b ← core.slice.Slice.is_empty (Pz.front (Pz.after s 4) (len24 s))
        if b = true then ok (core.result.Result.Err tls.Error.Length)
        else ok (core.result.Result.Ok (({ response := Pz.front (Pz.after s 4) (len24 s) } : tls.StapledOcsp),
          Pz.after s (4 + len24 s)))) = _
      rw [hb, bind_tc_ok]
      by_cases h0 : len24 s = 0
      · simp only [h0, decide_true, ↓reduceIte]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The arm of `ocsp(1)`: `StapledOcsp::read` on the octets after the tag. -/
theorem ocsp_arm (s : Slice U8) :
    (do
      let r ← tls.StapledOcsp.Insts.Fictionet_pzReadAError.read (Pz.after s 1)
      match r with
      | core.result.Result.Ok p =>
        let (so, after) := p
        ok (core.result.Result.Ok (tls.EntryStatus.Ocsp so, after))
      | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok (ocspOf s) := by
  rw [stapled_read_eq, bind_ok]
  unfold ocspOf
  split_ifs <;> rfl

theorem status_read_eq (s : Slice U8) :
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (statusOf s) := by
  unfold tls.EntryStatus.Insts.Fictionet_pzReadAError.read
  rw [Pz.choose_eq _ _ _ status_chooses]
  by_cases h1 : s.length < 1
  · have h1' : s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte]
    unfold statusOf; simp only [h1, ↓reduceIte]
  · have h1' : ¬ s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte]
    have ht : (Pz.headOf 1#usize s h1').val[0]! = s.val[0]! := head_get s 1#usize h1' 0 (by simp)
    rw [ht]
    unfold tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1.arm
    unfold statusOf
    by_cases ha : s.val[0]!.val = 1
    · have he : s.val[0]! = 1#u8 := UScalar.eq_of_val_eq (by rw [ha]; rfl)
      simp only [h1, ha, ↓reduceIte]
      rw [he]
      exact ocsp_arm s
    · simp only [h1, ha, ↓reduceIte]
      split
      · rename_i heq
        exact (ha (show (s.val[0]!).val = 1 by rw [heq]; rfl)).elim
      · rfl

/-- The spec's status for a translated one: the OCSP response's octets. -/
def statusSpec : tls.EntryStatus → Tls.Bytes
  | .Ocsp o => octs o.response.val

theorem lenWidth24 : Tls.lenWidth (2 ^ 24 - 1) = 3 := by decide

/-- A status `read` gives is the encoding of an OCSP status, and the rest is
what follows it. -/
theorem status_sound (s : Slice U8) (e : tls.EntryStatus) (rest : Slice U8)
    (h : tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest))) :
    ∃ n, Tls.certificateStatusG.Parses (octs (s.val.take n)) (statusSpec e) ∧
      rest.val = s.val.drop n := by
  rw [status_read_eq, ok.injEq] at h
  unfold statusOf ocspOf at h
  by_cases g1 : s.length < 1
  · simp only [g1, ↓reduceIte] at h; cases h
  by_cases g2 : s.val[0]!.val = 1
  swap
  · simp only [g1, g2, ↓reduceIte] at h; cases h
  by_cases g3 : s.length < 4
  · simp only [g1, g2, g3, ↓reduceIte] at h; cases h
  by_cases g4 : s.length < 4 + len24 s
  · simp only [g1, g2, g3, g4, ↓reduceIte] at h; cases h
  by_cases g5 : len24 s = 0
  · simp only [g1, g2, g3, g4, g5, ↓reduceIte] at h; cases h
  simp only [g1, g2, g3, g4, g5, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : 4 ≤ s.val.length := by simp [Slice.length] at g3; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  simp only [len24, hs, Slice.length, List.length_cons, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at g2 g4 g5 ⊢
  have hL : (a1.val * 256 + a2.val) * 256 + a3.val ≤ tl.length := by omega
  have hf : (List.take ((a1.val * 256 + a2.val) * 256 + a3.val) tl).length =
      (a1.val * 256 + a2.val) * 256 + a3.val := by simp; omega
  have h1 := a1.hBounds; have h2 := a2.hBounds; have h3 := a3.hBounds
  simp only [UScalarTy.numBits] at h1 h2 h3
  have h0 : oct a0 = Tls.statusTypeOcsp := by
    apply UInt8.toNat_inj.mp; simp [Tls.statusTypeOcsp, g2]
  refine ⟨4 + ((a1.val * 256 + a2.val) * 256 + a3.val), ⟨?_, ?_⟩, ?_⟩
  · simp only [Tls.certificateStatusG, Tls.Bound.Holds, statusSpec, Pz.front_val, Pz.after_val, hs,
      octs_length, List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.certificateStatusG, Tls.vec, lenWidth24, statusSpec, Pz.front_val, Pz.after_val,
      hs, octs_length, List.drop_succ_cons, List.drop_zero, hf, be3, Tls.u8, ← h0]
    rw [Nat.add_comm 4]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 4]

/-- Every valid encoding of an OCSP status, followed by anything, is read
back. -/
theorem status_complete (r : Tls.Bytes) (hsyn : Tls.certificateStatusG.syn r) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.certificateStatusG.enc r ++ octs tail) :
    ∃ e rest, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest)) ∧
      statusSpec e = r ∧ rest.val = tail := by
  simp only [Tls.certificateStatusG, Tls.Bound.Holds] at hsyn
  simp only [Tls.certificateStatusG, Tls.vec, lenWidth24, Tls.u8] at hb
  obtain ⟨p, q, x, hpqx, hn⟩ := be3_octets r.length (by omega)
  rw [hpqx] at hb
  have hlen : 4 ≤ s.val.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  rw [hs] at hb
  simp only [octs_cons, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.cons.injEq] at hb
  obtain ⟨h0, h1, h2, h3, htl⟩ := hb
  have e1 := oct_inj h1; have e2 := oct_inj h2; have e3 := oct_inj h3
  have hL : len24 s = r.length := by
    simp only [len24, hs, List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e1, e2, e3]; exact hn
  have htl' : tl.length = r.length + tail.length := by
    have := congrArg List.length htl; simp at this; omega
  have ha0 : a0.val = 1 := by
    have := congrArg UInt8.toNat h0; simpa [Tls.statusTypeOcsp] using this
  have hc : statusOf s = .Ok (.Ocsp { response := Pz.front (Pz.after s 4) (len24 s) },
      Pz.after s (4 + len24 s)) := by
    unfold statusOf ocspOf
    have g1 : ¬ s.length < 1 := by simp [Slice.length, hs]
    have g2 : s.val[0]!.val = 1 := by simp [hs, ha0]
    have g3 : ¬ s.length < 4 := by simp [Slice.length, hs]
    have g4 : ¬ s.length < 4 + len24 s := by rw [hL]; simp [Slice.length, hs]; omega
    have g5 : ¬ len24 s = 0 := by rw [hL]; omega
    simp only [g1, g2, g3, g4, g5, ↓reduceIte]
  refine ⟨_, _, by rw [status_read_eq, hc], ?_, ?_⟩
  · simp only [statusSpec, Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero, hL]
    have := congrArg (List.take r.length) htl
    simpa [octs, List.map_take] using this
  · simp only [Pz.after_val, hs, hL]
    apply octs_inj
    have := congrArg (List.drop r.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this

/-- Any status type other than `ocsp(1)` is `Error.Value`. -/
theorem status_refuses (s : Slice U8) (h1 : ¬ s.length < 1) (h : s.val[0]!.val ≠ 1) :
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err .Value) := by
  rw [status_read_eq]; unfold statusOf; simp only [h1, h, ↓reduceIte]

end TlsRecord

#print axioms TlsRecord.plain_read_eq
#print axioms TlsRecord.plain_sound
#print axioms TlsRecord.plain_complete
#print axioms TlsRecord.plain_header_spec
#print axioms TlsRecord.plain_header_refuses
#print axioms TlsRecord.hs_read_eq
#print axioms TlsRecord.hs_sound
#print axioms TlsRecord.hs_complete
#print axioms TlsRecord.hs_header_spec
#print axioms TlsRecord.hs_header_refuses
#print axioms TlsRecord.status_read_eq
#print axioms TlsRecord.status_sound
#print axioms TlsRecord.status_complete
#print axioms TlsRecord.status_refuses
#print axioms Pz.count_eq
#print axioms Pz.next_eq
#print axioms Pz.take_prefixed_eq
#print axioms Pz.cover_eq
#print axioms Pz.choose_eq
