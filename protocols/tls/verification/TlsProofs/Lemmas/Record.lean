import FictionetProtoTlsPz
import PzVar
import Tls.Facts.ProtoSpec

/-! # TLS records, handshake messages and a certificate entry's status

Three readers in `protocols/tls/src/tls.rs`, each built from one
`fictionet-pz` combinator, against the wire grammar of the spec
(`TlsProtoSpec`, RFC 8446):

* `PlaintextRecord` (`cover`): `plain_read_eq` says what `read` gives on
  any slice; `plain_sound` that a record it reads is `tlsPlaintextG`'s
  encoding of the record, has none of the faults of `Tls.PlainRecordFault`
  that hold in every state, and the rest is what follows; `plain_complete`
  that the encoding of every record with no MUST fault outside early-data
  skipping is read back; `plain_refuses` and `plain_refuses_unparsed` that
  a record with such a fault, and octets that do not parse, are refused;
  `plain_refuses_faulty` that every record with a MUST fault whatever the
  state (an alert record of other than two octets and a change_cipher_spec
  record other than 0x01 included) is refused.
  `plain_header_spec`: for a record `Tls.PlainRecordOk` lets a sender send,
  the header `header` writes, then the fragment, is the encoding;
  `plain_header_refuses`: it refuses the faulty ones.
* `Handshake` (`take_prefixed`): `hs_read_eq`, `hs_sound`, `hs_complete`,
  `hs_refuses_unparsed`, `hs_header_spec` and `hs_header_refuses` against
  `handshakeG` (section 4).
* `EntryStatus` (a `Choice`): `status_read_eq`, `status_sound`,
  `status_complete` and `status_refuses_unparsed` against the encoding and
  length bound of `certificateStatusG` (section 4.4.2.1, RFC 6066 section
  8); `status_refuses`: any other status type is `Error.Value`. The reader
  does not check that the response is DER (`X509Spec.Ocsp.OcspResponseDer`).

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

/-- The lengths `check_length` refuses for a content type: a change_cipher_spec record of other
than one octet, an alert record of other than two, an empty handshake record. -/
def BadLength (ct n : Nat) : Prop := (ct = 20 ∧ n ≠ 1) ∨ (ct = 21 ∧ n ≠ 2) ∨ (ct = 22 ∧ n = 0)

instance (ct n : Nat) : Decidable (BadLength ct n) := by unfold BadLength; infer_instance

/-- What `PlaintextRecord::read` gives on any slice. -/
def plainOf (s : Slice U8) : core.result.Result (tls.PlaintextRecord × Slice U8) tls.Error :=
  if s.length < 5 then .Err tls.CUT
  else if (ctOf s).val < 20 ∨ 23 < (ctOf s).val then .Err .Value
  else if 16384 < lenOf s ∨ BadLength (ctOf s).val (lenOf s) then .Err .Length
  else if s.length < 5 + lenOf s then .Err tls.CUT
  else if (ctOf s).val = 20 ∧ (s.val[5]!).val ≠ 1 then .Err .Value
  else .Ok (recOf s, Pz.after s (5 + lenOf s))

theorem u8_mk_val (b : BitVec 8) : (UScalar.mk b : U8).val = b.toNat := rfl

theorem check_length_eq (ct : U8) (n : Std.U16) :
    tls.PlaintextRecord.check_length ct n =
      ok (if BadLength ct.val n.val then .Err .Length else .Ok ()) := by
  unfold tls.PlaintextRecord.check_length BadLength
  split <;> (try split_ifs) <;> simp_all [UScalar.eq_equiv, u8_mk_val]

/-- What `check_header` gives. -/
theorem check_header_eq (ct : U8) (n : Std.U16) :
    tls.PlaintextRecord.check_header ct n =
      ok (if ct.val < 20 ∨ 23 < ct.val then .Err .Value
        else if 16384 < n.val ∨ BadLength ct.val n.val then .Err .Length else .Ok ()) := by
  unfold tls.PlaintextRecord.check_header
  simp only [check_length_eq]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- What `taken` gives on a fragment that is not empty when the type is change_cipher_spec. -/
theorem taken_eq (ct : U8) (v : Std.U16) (frag after : Slice U8)
    (hne : ct.val = 20 → frag.val ≠ []) :
    tls.PlaintextRecord.taken ct v frag after =
      ok (if ct.val = 20 ∧ (frag.val[0]!).val ≠ 1 then .Err .Value
        else .Ok ({ content_type := ct, legacy_version := v, fragment := frag }, after)) := by
  unfold tls.PlaintextRecord.taken
  by_cases h : ct = 20#u8
  · have hv : ct.val = 20 := by rw [h]; rfl
    obtain ⟨x, xs, hf⟩ : ∃ x xs, frag.val = x :: xs := by
      cases hc : frag.val with
      | nil => exact absurd hc (hne hv)
      | cons x xs => exact ⟨x, xs, rfl⟩
    have hi : Slice.index_usize frag 0#usize = ok x := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hf]
    simp only [h, ↓reduceIte, hi, bind_ok, hv, hf, List.getElem!_cons_zero, true_and]
    by_cases hx : x = 1#u8
    · have : x.val = 1 := by rw [hx]; rfl
      simp [hx, this]
    · have : x.val ≠ 1 := fun e => hx (UScalar.eq_of_val_eq e)
      simp [hx, this]
  · have hv : ct.val ≠ 20 := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, hv]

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
      Pz.headOf_val, hs, hb, check_header_eq]
    by_cases g2 : a0.val < 20 ∨ 23 < a0.val
    · simp [g2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, plainOf, ctOf, hs, h5]
    by_cases g3 : 16384 < a3.val * 256 + a4.val ∨ BadLength a0.val (a3.val * 256 + a4.val)
    · simp [g2, g3, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, plainOf, ctOf, lenOf, hs, h5]
    simp only [g2, g3, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp [Pz.cover_all_eq, Pz.drop_after, Pz.headOf_val, hs, lift,
      core.convert.num.FromUsizeU16.from_val_eq, hb]
    by_cases g4 : tl.length < a3.val * 256 + a4.val
    · simp [g4, plainOf, ctOf, lenOf, hs, h5, g2, g3, Slice.length]
      intro h
      omega
    have hne : a0.val = 20 → (Pz.front (Pz.after s 5) (a3.val * 256 + a4.val)).val ≠ [] := by
      intro h20 hnil
      have h1 : a3.val * 256 + a4.val = 1 := by
        unfold BadLength at g3
        omega
      rw [h1] at hnil g4
      simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero] at hnil
      cases tl with
      | nil => simp at g4
      | cons x tl => simp at hnil
    simp only [g4, ↓reduceIte]
    show tls.PlaintextRecord.taken a0 _ (Pz.front (Pz.after s 5) (a3.val * 256 + a4.val)) _ =
      ok (plainOf s)
    rw [taken_eq _ _ _ _ hne]
    simp only [plainOf, ctOf, lenOf, recOf, verOf, hs, h5, g2, g3, ↓reduceIte, Slice.length,
      List.length_cons, List.getElem!_cons_zero, List.getElem!_cons_succ]
    have g4' : ¬ tl.length + 5 < 5 + (a3.val * 256 + a4.val) := by omega
    simp only [Nat.add_comm 5 (tl.length), g4', ↓reduceIte, Pz.drop_after, after_after]
    cases tl <;>
      split_ifs <;> simp_all [Pz.front, Pz.after, List.getElem!_cons_zero, BadLength, List.getElem?_take] <;>
      omega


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

theorem oct_eq_iff (b : U8) (k : UInt8) : oct b = k ↔ b.val = k.toNat :=
  ⟨fun h => by rw [← oct_toNat, h], fun h => UInt8.toNat_inj.mp (by rw [oct_toNat, h])⟩

/-- The content types RFC 8446 defines (`Tls.ContentType.Defined`) are the
octets 20 to 23. -/
theorem defined_iff (b : U8) : Tls.ContentType.Defined (oct b) ↔ 20 ≤ b.val ∧ b.val ≤ 23 := by
  simp only [Tls.ContentType.Defined, Tls.ContentType.changeCipherSpec, Tls.ContentType.alert,
    Tls.ContentType.handshake, Tls.ContentType.applicationData, oct_eq_iff]
  have h20 : (20 : UInt8).toNat = 20 := rfl
  have h21 : (21 : UInt8).toNat = 21 := rfl
  have h22 : (22 : UInt8).toNat = 22 := rfl
  have h23 : (23 : UInt8).toNat = 23 := rfl
  rw [h20, h21, h22, h23]
  omega

/-- A record that RFC 8446 lets a receiver take outside early-data skipping
is never empty: its type is defined, it is not application data (which is
always protected, §5.1), a handshake fragment is not empty, an alert is two
octets and a change_cipher_spec is the one octet 01. -/
theorem fragment_ne_nil (t : UInt8) (frag : Tls.Bytes) (hdef : Tls.ContentType.Defined t)
    (happ : t ≠ Tls.ContentType.applicationData) (hhs : t = Tls.ContentType.handshake → frag ≠ [])
    (hal : t = Tls.ContentType.alert → frag.length = 2)
    (hccs : t = Tls.ContentType.changeCipherSpec → frag = [0x01]) : frag ≠ [] := by
  rcases hdef with h | h | h | h
  · rw [hccs h]; simp
  · intro e; have := hal h; rw [e] at this; simp at this
  · exact hhs h
  · exact (happ h).elim

/-- What a record the receiver may take carries, from the faults of
`Tls.PlainRecordFault` it does not have, outside early-data skipping. -/
theorem no_fault_facts (ctx : Tls.RecordCtx) (hskip : ctx.skippingEarlyCiphertext = false)
    (r : Tls.TLSPlaintext) (hf : ∀ a, ¬ Tls.PlainRecordFault ctx r .must a) :
    Tls.ContentType.Defined r.ctype ∧ r.fragment.length ≤ 2 ^ 14 ∧ r.fragment ≠ [] ∧
      (r.ctype = Tls.ContentType.alert → r.fragment.length = 2) ∧
      (r.ctype = Tls.ContentType.changeCipherSpec → r.fragment = [0x01]) := by
  have hdef : Tls.ContentType.Defined r.ctype := by
    by_contra h; exact hf _ (.undefinedType h)
  have hlen : r.fragment.length ≤ 2 ^ 14 := by
    by_contra h
    exact hf _ (.overflow (by omega) (by simp [hskip]))
  have happ : r.ctype ≠ Tls.ContentType.applicationData := fun h =>
    hf _ (.plainApplicationData h hskip)
  have hhs : r.ctype = Tls.ContentType.handshake → r.fragment ≠ [] := fun h e =>
    hf _ (.emptyHandshake _ h e (Or.inl rfl))
  have hal : r.ctype = Tls.ContentType.alert → r.fragment.length = 2 := fun h => by
    by_contra e; exact hf _ (.alertLength h e)
  have hccs : r.ctype = Tls.ContentType.changeCipherSpec → r.fragment = [0x01] := fun h => by
    by_contra e; exact hf _ (.ccsValue h e)
  exact ⟨hdef, hlen, fragment_ne_nil _ _ hdef happ hhs hal hccs, hal, hccs⟩

theorem u16_ver (a1 a2 : U8) :
    Tls.u16 ⟨(core.num.U16.from_be_bytes (Std.Array.make 2#usize [a1, a2])).bv⟩ = [oct a1, oct a2] := by
  have := Pz.be16_val a1 a2
  unfold Tls.u16
  rw [← be2]; congr 1


/-- The facts a read record rests on: at least five octets, a defined
content type, an accepted length, and the fragment there. -/
theorem plain_ok (s : Slice U8) (r : tls.PlaintextRecord) (rest : Slice U8)
    (h : plainOf s = .Ok (r, rest)) :
    ¬ s.length < 5 ∧ ¬ ((ctOf s).val < 20 ∨ 23 < (ctOf s).val) ∧
      ¬ (16384 < lenOf s ∨ BadLength (ctOf s).val (lenOf s)) ∧ ¬ s.length < 5 + lenOf s ∧
      ¬ ((ctOf s).val = 20 ∧ (s.val[5]!).val ≠ 1) ∧
      r = recOf s ∧ rest = Pz.after s (5 + lenOf s) := by
  unfold plainOf at h
  by_cases h1 : s.length < 5
  · simp [h1] at h
  by_cases h2 : (ctOf s).val < 20 ∨ 23 < (ctOf s).val
  · simp [h1, h2] at h
  by_cases h3 : 16384 < lenOf s ∨ BadLength (ctOf s).val (lenOf s)
  · simp only [h1, h2, h3, ↓reduceIte] at h; cases h
  by_cases h4 : s.length < 5 + lenOf s
  · simp only [h1, h2, h3, h4, ↓reduceIte] at h; cases h
  by_cases h5 : (ctOf s).val = 20 ∧ (s.val[5]!).val ≠ 1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      ite_eq_right_of_eq_false _ _ (eq_false h3), ite_eq_right_of_eq_false _ _ (eq_false h4),
      ite_eq_left_of_eq_true _ _ (eq_true h5)] at h
    cases h
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  exact ⟨h1, h2, h3, h4, h5, h.1.symm, h.2.symm⟩

/-- Decode (RFC 8446 section 5.1): a record `read` gives is a valid
`tlsPlaintextG` encoding of it at the front of the octets, the rest is what
follows it, and it has none of the faults `Tls.PlainRecordFault` states
whatever the connection's state: its type is one RFC 8446 defines
(`undefinedType`), its fragment is at most 2^14 octets (`overflow`), and a
handshake fragment is not empty (`emptyHandshake`). -/
theorem plain_sound (s : Slice U8) (r : tls.PlaintextRecord) (rest : Slice U8)
    (h : tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r, rest))) :
    ∃ n, Tls.tlsPlaintextG.Parses (octs (s.val.take n)) (specOf r) ∧ rest.val = s.val.drop n ∧
      Tls.ContentType.Defined (specOf r).ctype ∧ (specOf r).fragment.length ≤ 2 ^ 14 ∧
      ((specOf r).ctype = Tls.ContentType.handshake → (specOf r).fragment ≠ []) := by
  rw [plain_read_eq, ok.injEq] at h
  obtain ⟨h1, h2, h3, h4, -, rfl, rfl⟩ := plain_ok s r rest h
  have hlen : 5 ≤ s.val.length := by simp [Slice.length] at h1; omega
  obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 _ hlen
  simp only [BadLength] at h3
  simp only [recOf, ctOf, lenOf, verOf, hs, Slice.length, List.length_cons] at h2 h3 h4 ⊢
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at h2 h3 h4 ⊢
  have hL : a3.val * 256 + a4.val ≤ tl.length := by omega
  have hf : (List.take (a3.val * 256 + a4.val) tl).length = a3.val * 256 + a4.val := by
    simp; omega
  refine ⟨5 + (a3.val * 256 + a4.val), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Tls.tlsPlaintextG, specOf, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.tlsPlaintextG, specOf, Pz.front_val, Pz.after_val, hs, u16_ver, octs_length,
      List.drop_succ_cons, List.drop_zero, hf, be2, Tls.u8]
    rw [Nat.add_comm 5]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 5]
  · simp only [specOf]
    rw [defined_iff]
    omega
  · simp only [specOf, Pz.front_val, Pz.after_val, hs, octs_length, List.drop_succ_cons,
      List.drop_zero, hf]
    omega
  · simp only [specOf, oct_eq_iff, Pz.front_val, Pz.after_val, hs, List.drop_succ_cons,
      List.drop_zero]
    intro hh hnil
    have hz := congrArg List.length hnil
    simp only [octs_length, hf, List.length_nil] at hz
    have h22 : Tls.ContentType.handshake.toNat = 22 := rfl
    omega

/-- The facts the octets of a `tlsPlaintextG` encoding give the reader: the
type octet, the length field, the record and the rest. -/
theorem plain_enc (r : Tls.TLSPlaintext) (hsyn : r.fragment.length < 2 ^ 16) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail) :
    oct (ctOf s) = r.ctype ∧ lenOf s = r.fragment.length ∧
      s.length = 5 + r.fragment.length + tail.length ∧ specOf (recOf s) = r ∧
      (Pz.after s (5 + lenOf s)).val = tail := by
  obtain ⟨x, y, hxy, hv⟩ := be2_octets r.legacyRecordVersion.toNat (UInt16.toNat_lt _)
  obtain ⟨p, q, hpq, hn⟩ := be2_octets r.fragment.length hsyn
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
  have hls : lenOf s = r.fragment.length := by simp [lenOf, hs]; exact hL
  have hsl : s.length = 5 + r.fragment.length + tail.length := by
    simp only [Slice.length, hs, List.length_cons]; omega
  refine ⟨by simpa [ctOf, hs] using h0, hls, hsl, ?_, ?_⟩
  · cases r with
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
  · simp only [Pz.after_val, hs, hls]
    apply octs_inj
    have := congrArg (List.drop r.fragment.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this

/-- The encoding of a record of a defined type, at most 2^14 octets and not
empty, followed by anything, is read back. -/
theorem plain_reads (r : Tls.TLSPlaintext) (hdef : Tls.ContentType.Defined r.ctype)
    (hlen : r.fragment.length ≤ 2 ^ 14) (hne : r.fragment ≠ [])
    (hal : r.ctype = Tls.ContentType.alert → r.fragment.length = 2)
    (hccs : r.ctype = Tls.ContentType.changeCipherSpec → r.fragment = [0x01]) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail) :
    ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
      specOf r' = r ∧ rest.val = tail := by
  obtain ⟨hct, hls, hsl, hrec, hrest⟩ := plain_enc r (by omega) s tail hb
  have hnz : r.fragment.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have h20 : Tls.ContentType.changeCipherSpec.toNat = 20 := rfl
  have h21 : Tls.ContentType.alert.toNat = 21 := rfl
  have hal' : (ctOf s).val = 21 → lenOf s = 2 := fun h => by
    rw [hls]; exact hal (by rw [← hct, oct_eq_iff, h21]; exact h)
  have hccs' : (ctOf s).val = 20 → r.fragment = [0x01] := fun h =>
    hccs (by rw [← hct, oct_eq_iff, h20]; exact h)
  rw [← hct, defined_iff] at hdef
  have hc : plainOf s = .Ok (recOf s, Pz.after s (5 + lenOf s)) := by
    unfold plainOf
    have g1 : ¬ s.length < 5 := by omega
    have g2 : ¬ ((ctOf s).val < 20 ∨ 23 < (ctOf s).val) := by omega
    have g3 : ¬ (16384 < lenOf s ∨ BadLength (ctOf s).val (lenOf s)) := by
      unfold BadLength
      intro hc
      rcases hc with hc | ⟨hc, hc'⟩ | ⟨hc, hc'⟩ | ⟨hc, hc'⟩
      · omega
      · have := congrArg List.length (hccs' hc); simp at this; omega
      · exact hc' (hal' hc)
      · omega
    have g4 : ¬ s.length < 5 + lenOf s := by omega
    have g5 : ¬ ((ctOf s).val = 20 ∧ (s.val[5]!).val ≠ 1) := by
      rintro ⟨hc, hc'⟩
      have hf := hccs' hc
      have hl1 : lenOf s = 1 := by have := congrArg List.length hf; simp at this; omega
      have h6 : 6 ≤ s.val.length := by simp [Slice.length] at hsl; omega
      obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 s.val (by omega)
      cases tl with
      | nil => simp [hs] at h6
      | cons x tl =>
        have hfr : r.fragment = octs (Pz.front (Pz.after s 5) (lenOf s)).val := by rw [← hrec]; rfl
        rw [hfr, hl1] at hf
        simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, octs, List.map_cons, List.map_nil, List.cons.injEq,
          and_true] at hf
        apply hc'
        simp only [hs, List.getElem!_cons_succ, List.getElem!_cons_zero]
        rw [← oct_toNat, hf]; rfl
    simp only [g1, g2, g3, g4, g5, ↓reduceIte]
  exact ⟨_, _, by rw [plain_read_eq, hc], hrec, hrest⟩

/-- Decode, the other way (RFC 8446 section 5.1, `Tls.ReceiveRecord`): every
valid encoding of a record that a receiver outside early-data skipping may
take, one with no MUST fault of `Tls.PlainRecordFault`, followed by anything,
is read back: the record, and the rest. -/
theorem plain_complete (ctx : Tls.RecordCtx) (hskip : ctx.skippingEarlyCiphertext = false)
    (r : Tls.TLSPlaintext) (hf : ∀ a, ¬ Tls.PlainRecordFault ctx r .must a) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail) :
    ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
      specOf r' = r ∧ rest.val = tail := by
  obtain ⟨hdef, hlen, hne, hal, hccs⟩ := no_fault_facts ctx hskip r hf
  exact plain_reads r hdef hlen hne hal hccs s tail hb

/-- Rejection (RFC 8446 sections 5 and 5.1): `read` refuses the encoding of a
record, followed by anything, when the record has a fault of
`Tls.PlainRecordFault` that holds whatever the connection's state: a type
RFC 8446 does not define (`undefinedType`), more than 2^14 octets
(`overflow`), or an empty handshake fragment (`emptyHandshake`). -/
theorem plain_refuses (r : Tls.TLSPlaintext) (hsyn : Tls.tlsPlaintextG.syn r) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail)
    (hfault : ¬ Tls.ContentType.Defined r.ctype ∨ 2 ^ 14 < r.fragment.length ∨
      (r.ctype = Tls.ContentType.handshake ∧ r.fragment = [])) :
    ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  obtain ⟨hct, hls, -, -, -⟩ := plain_enc r hsyn s tail hb
  have h22 : Tls.ContentType.handshake.toNat = 22 := rfl
  rw [plain_read_eq]
  cases hp : plainOf s with
  | Err e => exact ⟨e, rfl⟩
  | Ok p =>
    obtain ⟨-, g2, g3, -, -, -, -⟩ := plain_ok s p.1 p.2 hp
    unfold BadLength at g3
    rw [← hct, defined_iff, oct_eq_iff, h22] at hfault
    rcases hfault with h | h | ⟨h, h'⟩
    · omega
    · omega
    · have : r.fragment.length = 0 := by rw [h']; rfl
      omega

/-- A receive state in which only the faults of `Tls.PlainRecordFault` that hold whatever the
state can hold: inside the change_cipher_spec window, skipping early data, no handshake message
pending. -/
def openCtx : Tls.RecordCtx :=
  { readKey := .plaintext, readSeq := 0, ccsWindow := true, statelessServerStart := false,
    handshakePending := false, skippingEarlyFailures := false, skippingEarlyCiphertext := true }

/-- Rejection (RFC 8446 sections 5 and 5.1, `Tls.PlainRecordFault`): `read` refuses the
encoding of a record, followed by anything, that has a MUST fault whatever the connection's
state: a type RFC 8446 does not define, a fragment over the limit, an empty handshake
fragment, an alert record of other than one alert, or a change_cipher_spec record other than
the single octet 0x01. -/
theorem plain_refuses_faulty (r : Tls.TLSPlaintext) (hsyn : Tls.tlsPlaintextG.syn r) (s : Slice U8)
    (tail : List U8) (hb : octs s.val = Tls.tlsPlaintextG.enc r ++ octs tail)
    (hall : ∀ ctx, ∃ a, Tls.PlainRecordFault ctx r .must a) :
    ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  obtain ⟨a, ha⟩ := hall openCtx
  obtain ⟨hct, hls, hsl, hrec, -⟩ := plain_enc r hsyn s tail hb
  rw [plain_read_eq]
  cases hp : plainOf s with
  | Err e => exact ⟨e, rfl⟩
  | Ok p =>
    exfalso
    obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := plain_ok s p.1 p.2 hp
    unfold BadLength at g3
    have h20 : Tls.ContentType.changeCipherSpec.toNat = 20 := rfl
    have h21 : Tls.ContentType.alert.toNat = 21 := rfl
    have h22 : Tls.ContentType.handshake.toNat = 22 := rfl
    have h23 : Tls.ContentType.applicationData.toNat = 23 := rfl
    cases ha with
    | undefinedType h => rw [← hct, defined_iff] at h; omega
    | plainApplicationData _ h => simp [openCtx] at h
    | overflow h _ => omega
    | overflowSkipped _ _ h => omega
    | emptyHandshake _ h h' _ =>
      rw [← hct, oct_eq_iff, h22] at h
      have : r.fragment.length = 0 := by rw [h']; rfl
      omega
    | alertLength h h' =>
      rw [← hct, oct_eq_iff, h21] at h
      omega
    | ccsValue h h' =>
      rw [← hct, oct_eq_iff, h20] at h
      have hl1 : lenOf s = 1 := by omega
      have h6 : 6 ≤ s.val.length := by simp [Slice.length] at g4; omega
      obtain ⟨a0, a1, a2, a3, a4, tl, hs⟩ := split5 s.val (by omega)
      cases tl with
      | nil => simp [hs] at h6
      | cons x tl =>
        apply h'
        have hfr : r.fragment = octs (Pz.front (Pz.after s 5) (lenOf s)).val := by rw [← hrec]; rfl
        have hx : x.val = 1 := by
          by_contra hx
          apply g5
          refine ⟨h, ?_⟩
          simp only [hs, List.getElem!_cons_succ, List.getElem!_cons_zero]
          exact hx
        rw [hfr, hl1]
        simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, octs, List.map_cons, List.map_nil, List.cons.injEq,
          and_true]
        apply UInt8.toNat_inj.mp
        rw [oct_toNat, hx]; rfl
    | ccsOutsideWindow _ h _ => simp [openCtx] at h
    | interleaved h _ _ => simp [openCtx] at h

/-- Rejection of what does not parse (RFC 8446 section 6, the `decode_error`
case of `Tls.ReceiveRecord`): when no front of the octets is a valid
`tlsPlaintextG` encoding, `read` refuses them. -/
theorem plain_refuses_unparsed (s : Slice U8)
    (h : ∀ n r, ¬ Tls.tlsPlaintextG.Parses (octs (s.val.take n)) r) :
    ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  cases hp : plainOf s with
  | Err e => exact ⟨e, by rw [plain_read_eq, hp]⟩
  | Ok p =>
    have hr : tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (p.1, p.2)) := by
      rw [plain_read_eq, hp]
    obtain ⟨n, hn, -⟩ := plain_sound s p.1 p.2 hr
    exact (h n _ hn).elim

theorem slice_len (s : Slice U8) : (Slice.len s).val = s.val.length := by simp [Slice.len]

/-- Encode (RFC 8446 section 5.1, `Tls.PlainRecordOk`): for a record a
sender may put on the wire unprotected, `header` writes five octets that,
followed by the fragment, are the record's `tlsPlaintextG` encoding. -/
theorem plain_header_spec (initialClientHello : Bool) (r : tls.PlaintextRecord)
    (ha : Tls.PlainRecordOk initialClientHello (specOf r)) :
    ∃ h, tls.PlaintextRecord.header r = ok (.Ok h) ∧
      octs h.val ++ octs r.fragment.val = Tls.tlsPlaintextG.enc (specOf r) := by
  obtain ⟨hdef, -, hf, happ, hhs, hal, hccs⟩ := ha
  have hne := fragment_ne_nil _ _ hdef happ hhs hal hccs
  have hnz : r.fragment.val.length ≠ 0 := by
    intro h; apply hne
    exact List.eq_nil_of_length_eq_zero (by simp only [specOf, octs_length]; exact h)
  simp only [specOf] at hdef hf
  rw [defined_iff] at hdef
  simp only [octs_length] at hf
  obtain ⟨c1, c2⟩ := hdef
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

/-- Encoding refused: `header` refuses a record with a fault a receiver must
reject whatever the connection's state (`Tls.PlainRecordFault`): a type
RFC 8446 does not define, more than 2^14 octets, or an empty handshake
fragment. -/
theorem plain_header_refuses (r : tls.PlaintextRecord)
    (ha : ¬ Tls.ContentType.Defined (specOf r).ctype ∨ 2 ^ 14 < (specOf r).fragment.length ∨
      ((specOf r).ctype = Tls.ContentType.handshake ∧ (specOf r).fragment = [])) :
    ∃ e, tls.PlaintextRecord.header r = ok (.Err e) := by
  have h22 : Tls.ContentType.handshake.toNat = 22 := rfl
  have ha' : ¬ (20 ≤ r.content_type.val ∧ r.content_type.val ≤ 23) ∨
      16384 < r.fragment.val.length ∨ (r.content_type.val = 22 ∧ r.fragment.val.length = 0) := by
    simp only [specOf, defined_iff, oct_eq_iff, octs_length, h22] at ha
    rcases ha with h | h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      have := congrArg List.length h'
      simpa using this
  clear ha
  unfold tls.PlaintextRecord.header
  simp [Pz.u16_new, tls.PlaintextHeader.pz_write_eq, lift, slice_len]
  split_ifs <;> simp_all

/-- Round trip (RFC 8446 section 5.1): for a record a sender may put on the
wire unprotected (`Tls.PlainRecordOk`), `header` writes five octets; those
octets, then the fragment, then anything, are read back as the same record
and the rest. -/
theorem plain_roundtrip (initialClientHello : Bool) (r : tls.PlaintextRecord)
    (ha : Tls.PlainRecordOk initialClientHello (specOf r)) :
    ∃ h, tls.PlaintextRecord.header r = ok (.Ok h) ∧
      ∀ (s : Slice U8) (tail : List U8), s.val = h.val ++ r.fragment.val ++ tail →
        ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
          specOf r' = specOf r ∧ rest.val = tail := by
  obtain ⟨h, hh, he⟩ := plain_header_spec initialClientHello r ha
  refine ⟨h, hh, fun s tail hs => ?_⟩
  have hb : octs s.val = Tls.tlsPlaintextG.enc (specOf r) ++ octs tail := by
    rw [hs, octs_append, octs_append, he]
  obtain ⟨hdef, -, hf, happ, hhs, hal, hccs⟩ := ha
  exact plain_reads _ hdef hf (fragment_ne_nil _ _ hdef happ hhs hal hccs) hal hccs s tail hb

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

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`):
when no front of the octets is a valid `handshakeG` encoding, `read`
refuses them. -/
theorem hs_refuses_unparsed (s : Slice U8)
    (h : ∀ n m, ¬ Tls.handshakeG.Parses (octs (s.val.take n)) m) :
    ∃ e, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  cases hp : hsOf s with
  | Err e => exact ⟨e, by rw [hs_read_eq, hp]⟩
  | Ok p =>
    have hr : tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (p.1, p.2)) := by
      rw [hs_read_eq, hp]
    obtain ⟨n, hn, -⟩ := hs_sound s p.1 p.2 hr
    exact (h n _ hn).elim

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

/-- Round trip (RFC 8446 section 4): for a message `handshakeG` can encode
(a body below 2^24 octets), `header` writes four octets; those octets, then
the body, then anything, are read back as the same message and the rest. -/
theorem hs_roundtrip (m : tls.Handshake) (hsyn : Tls.handshakeG.syn (hsSpec m)) :
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      ∀ (s : Slice U8) (tail : List U8), s.val = h.val ++ m.body.val ++ tail →
        ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
          hsSpec m' = hsSpec m ∧ rest.val = tail := by
  have hl : m.body.val.length < 2 ^ 24 := by simpa [Tls.handshakeG, hsSpec] using hsyn
  obtain ⟨h, hh, he⟩ := hs_header_spec m hl
  refine ⟨h, hh, fun s tail hs => ?_⟩
  exact hs_complete (hsSpec m) hsyn s tail (by rw [hs, octs_append, octs_append, he])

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

/-- Decode (RFC 8446 section 4.4.2.1, RFC 6066 section 8): a status `read`
gives is, at the front of the octets, the `certificateStatusG` encoding of an
OCSP status whose response has a length in `<1..2^24-1>`, and the rest is
what follows it. The reader leaves the response's octets in place and does
not check that they are one DER OCSPResponse, the rest of
`certificateStatusG.syn` (`X509Spec.Ocsp.OcspResponseDer`). -/
theorem status_sound (s : Slice U8) (e : tls.EntryStatus) (rest : Slice U8)
    (h : tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest))) :
    ∃ n, (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds (statusSpec e) ∧
      Tls.certificateStatusG.enc (statusSpec e) = octs (s.val.take n) ∧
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
  refine ⟨4 + ((a1.val * 256 + a2.val) * 256 + a3.val), ?_, ?_, ?_⟩
  · simp only [Tls.Bound.Holds, statusSpec, Pz.front_val, Pz.after_val, hs,
      octs_length, List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.certificateStatusG, Tls.vec, lenWidth24, statusSpec, Pz.front_val, Pz.after_val,
      hs, octs_length, List.drop_succ_cons, List.drop_zero, hf, be3, Tls.u8, ← h0]
    rw [Nat.add_comm 4]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 4]

/-- Decode, the other way: the `certificateStatusG` encoding of every OCSP
status whose response length is in `<1..2^24-1>` (so every valid one),
followed by anything, is read back. -/
theorem status_complete (r : Tls.Bytes) (hsyn : (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r)
    (s : Slice U8) (tail : List U8)
    (hb : octs s.val = Tls.certificateStatusG.enc r ++ octs tail) :
    ∃ e rest, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest)) ∧
      statusSpec e = r ∧ rest.val = tail := by
  simp only [Tls.Bound.Holds] at hsyn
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

/-- Rejection (RFC 6066 section 8): a status type other than
`Tls.statusTypeOcsp` is `Error.Value`. -/
theorem status_refuses (s : Slice U8) (h1 : s.val ≠ [])
    (h : oct s.val[0]! ≠ Tls.statusTypeOcsp) :
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err .Value) := by
  have g1 : ¬ s.length < 1 := by
    intro hl; apply h1
    cases hv : s.val with
    | nil => rfl
    | cons x xs => simp [Slice.length, hv] at hl
  have g2 : s.val[0]!.val ≠ 1 := by
    intro e; apply h; rw [oct_eq_iff]; exact e
  rw [status_read_eq]; unfold statusOf; simp only [g1, g2, ↓reduceIte]

/-- Rejection of what does not parse: when no front of the octets is the
`certificateStatusG` encoding of a status with a response length in
`<1..2^24-1>`, `read` refuses them. -/
theorem status_refuses_unparsed (s : Slice U8)
    (h : ∀ n r, ¬ ((Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r ∧
      Tls.certificateStatusG.enc r = octs (s.val.take n))) :
    ∃ e, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  cases hp : statusOf s with
  | Err e => exact ⟨e, by rw [status_read_eq, hp]⟩
  | Ok p =>
    have hr : tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (p.1, p.2)) := by
      rw [status_read_eq, hp]
    obtain ⟨n, hb, he, -⟩ := status_sound s p.1 p.2 hr
    exact (h n _ ⟨hb, he⟩).elim

end TlsRecord

#print axioms TlsRecord.plain_read_eq
#print axioms TlsRecord.plain_sound
#print axioms TlsRecord.plain_complete
#print axioms TlsRecord.plain_refuses
#print axioms TlsRecord.plain_refuses_faulty
#print axioms TlsRecord.plain_refuses_unparsed
#print axioms TlsRecord.plain_header_spec
#print axioms TlsRecord.plain_header_refuses
#print axioms TlsRecord.plain_roundtrip
#print axioms TlsRecord.hs_read_eq
#print axioms TlsRecord.hs_sound
#print axioms TlsRecord.hs_complete
#print axioms TlsRecord.hs_refuses_unparsed
#print axioms TlsRecord.hs_header_spec
#print axioms TlsRecord.hs_header_refuses
#print axioms TlsRecord.hs_roundtrip
#print axioms TlsRecord.status_read_eq
#print axioms TlsRecord.status_sound
#print axioms TlsRecord.status_complete
#print axioms TlsRecord.status_refuses
#print axioms TlsRecord.status_refuses_unparsed
#print axioms Pz.count_eq
#print axioms Pz.next_eq
#print axioms Pz.take_prefixed_eq
#print axioms Pz.cover_eq
#print axioms Pz.choose_eq
