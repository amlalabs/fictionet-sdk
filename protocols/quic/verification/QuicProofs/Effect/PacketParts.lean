import QuicProofs.Effect.ParamFacts

/-! # Reading QUIC packets: part effect lemmas

What the sub-readers of `Packet::read` (`src/quic.rs`) take from a reader's
part: the packet number, the Length-covered rest of a long header packet,
the version and connection IDs of a long header, and the packet kind and
first-octet bits (RFC 9000 section 17). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicPacketFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Output facts of `PacketNumber::read_from`. -/
structure PnTook (r r' : quic.wire.Reader) (len : U8) (pn : quic.PacketNumber)
    (c : List U8) : Prop where
  len_ge : 1 ≤ len.val
  len_le : len.val ≤ 4
  len_eq : pn.len = len
  took : Took r r' c
  c_len : c.length = len.val
  val_eq : pn.value.val = Wire.beNat c
  val_lt : pn.value.val < 2 ^ (8 * len.val)
  octs_eq : octs c = QuicSpec.beBytes len.val pn.value.val

/-- Output facts of `Numbered::read`. -/
structure NumberedTook (first : U8) (r r' : quic.wire.Reader) (nb : quic.Numbered)
    (c1 c2 d : List U8) : Prop where
  took : Took r r' (c1 ++ c2 ++ d)
  len_enc : QuicSpec.VarintEnc (first.val % 4 + 1 + d.length) (octs c1)
  pn_octs : octs c2 = QuicSpec.beBytes (first.val % 4 + 1) nb.number.value.val
  pn_lt : nb.number.value.val < 2 ^ (8 * (first.val % 4 + 1))
  pn_len : nb.number.len.val = first.val % 4 + 1
  payload_eq : d = spanBytes r.bytes nb.payload
  payload_pos : 1 ≤ d.length

/-- Versions 1 and 2. -/
abbrev Known (v : Nat) : Prop := v = 1 ∨ v = 0x6b3343cf

/-- Output facts of `LongFields::read_id`. -/
structure ReadIdTook (version : U32) (r r' : quic.wire.Reader)
    (sp : fictionet_codec.parse.Span) (lb : U8) (d : List U8) : Prop where
  took : Took r r' (lb :: d)
  lb_eq : lb.val = d.length
  data_eq : d = spanBytes r.bytes sp
  known_le : Known version.val → d.length ≤ 20

/-- Octet slices of a long header's version and connection IDs. -/
structure HeadParts where
  cv : List U8
  l1 : U8
  d1 : List U8
  l2 : U8
  d2 : List U8

/-- Output facts of `LongFields::read_from`. -/
structure LongFieldsTook (r r' : quic.wire.Reader) (lf : quic.LongFields)
    (hp : HeadParts) : Prop where
  took : Took r r' (hp.cv ++ (hp.l1 :: hp.d1) ++ (hp.l2 :: hp.d2))
  ver_octs : octs hp.cv = QuicSpec.beBytes 4 lf.version.val
  l1_eq : hp.l1.val = hp.d1.length
  d1_eq : hp.d1 = spanBytes r.bytes lf.dcid
  l2_eq : hp.l2.val = hp.d2.length
  d2_eq : hp.d2 = spanBytes r.bytes lf.scid
  known_le : Known lf.version.val → hp.d1.length ≤ 20 ∧ hp.d2.length ≤ 20

/-- First-octet bit facts for `n < 256`. -/
structure Bits8 (n : Nat) : Prop where
  b128 : n &&& 128 = 0 ↔ n / 128 = 0
  b64 : n &&& 64 = 0 ↔ n / 64 % 2 = 0
  b12 : n &&& 12 = 0 ↔ n / 4 % 4 = 0
  b24 : n &&& 24 = 0 ↔ n / 8 % 4 = 0
  b32 : n &&& 32 = 0 ↔ n / 32 % 2 = 0
  b4 : n &&& 4 = 0 ↔ n / 4 % 2 = 0
  m128 : n &&& 127 = n % 128
  m16 : n &&& 15 = n % 16

/-- The kind of long header packet a version and the type bits (the first
octet's bits 4 and 5) name, as `long_kind` reads them. -/
def kindOf (version bits : Nat) : quic.PacketKind :=
  if version = 0 then .Negotiation
  else if version = 1 then
    (if bits = 0 then .Initial else if bits = 1 then .ZeroRtt else if bits = 2 then .Handshake
      else .Retry)
  else if version = 0x6b3343cf then
    (if bits = 1 then .Initial else if bits = 2 then .ZeroRtt else if bits = 3 then .Handshake
      else .Retry)
  else .Other

/-- Implications of `kindOf ver bits` for each packet kind. -/
structure KindFacts (ver bits : Nat) : Prop where
  neg : kindOf ver bits = .Negotiation → ver = 0
  other : kindOf ver bits = .Other → ver ≠ 0 ∧ ¬ Known ver
  initial : kindOf ver bits = .Initial → ∃ v : QuicSpec.Version, v.wire = ver ∧
    bits = QuicSpec.LongType.bits v .initial
  zeroRtt : kindOf ver bits = .ZeroRtt → ∃ v : QuicSpec.Version, v.wire = ver ∧
    bits = QuicSpec.LongType.bits v .zeroRtt
  handshake : kindOf ver bits = .Handshake → ∃ v : QuicSpec.Version, v.wire = ver ∧
    bits = QuicSpec.LongType.bits v .handshake
  retry : kindOf ver bits = .Retry → ∃ v : QuicSpec.Version, v.wire = ver ∧
    bits = QuicSpec.LongType.bits v .retry

/-- Octets are the big-endian octets, in as many octets, of the number they
read as. -/
theorem octs_beNat (c : List U8) : octs c = QuicSpec.beBytes c.length (Wire.beNat c) := by
  simp only [QuicSpec.beBytes, Wire.beBytes_beNat]

/-- `PacketNumber::read_from`: one to four octets, big-endian. -/
theorem pn_took (r : quic.wire.Reader) (h : Ok' r) (len : U8) :
    quic.PacketNumber.read_from r len ⦃ res r' =>
      match res with
      | .Ok pn => ∃ c, PnTook r r' len pn c
      | .Err _ => True ⦄ := by
  unfold quic.PacketNumber.read_from
  split
  · simp
  · rename_i h0
    split
    · simp
    · rename_i h4
      have hl1 : 1 ≤ len.val := by
        have : len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
        omega
      have hl4 : len.val ≤ 4 := by scalar_tac
      simp only [lift, bind_ok]
      have hw : (core.convert.num.FromUsizeU8.from len).val = len.val :=
        core.convert.num.FromUsizeU8.from_val_eq _
      step with number_spec r h (core.convert.num.FromUsizeU8.from len) (by rw [hw]; omega)
        as ⟨res, r1, hres⟩
      cases res with
      | Err e => err_case
      | Ok v =>
        obtain ⟨hle, hadv, hv⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        have t := took_of_adv h hadv
        have hcl : ((window r).take (core.convert.num.FromUsizeU8.from len).val).length = len.val := by
          rw [List.length_take, window_length r h, hw]; omega
        have hbn := Wire.beNat_lt ((window r).take (core.convert.num.FromUsizeU8.from len).val)
        rw [hcl] at hbn
        have hpow : (256 : Nat) ^ len.val = 2 ^ (8 * len.val) := by
          rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul]
        have h32 : 2 ^ (8 * len.val) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        have hcast : (UScalar.cast .U32 v).val = v.val := by
          rw [UScalar.cast_val_eq]
          apply Nat.mod_eq_of_lt
          simp only [UScalarTy.U32_numBits_eq]
          rw [hv]; omega
        refine ⟨(window r).take (core.convert.num.FromUsizeU8.from len).val,
          PnTook.mk hl1 hl4 rfl t hcl (by rw [hcast, hv]) (by rw [hcast, hv]; omega) ?_⟩
        rw [octs_beNat, hcl, hcast, hv]

theorem and3_val (x : U8) : (x &&& 3#u8).val = x.val % 4 := by
  rw [UScalar.val_and]
  have : (3#u8).val = 2 ^ 2 - 1 := by simp
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `Numbered::read`: the Length, the packet number of the width the first
octet says, and the payload the Length covers, at least one octet. -/
theorem numbered_took (first : U8) (r : quic.wire.Reader) (h : Ok' r) :
    quic.Numbered.read first r ⦃ res r' =>
      match res with
      | .Ok nb => ∃ c1 c2 d, NumberedTook first r r' nb c1 c2 d
      | .Err _ => True ⦄ := by
  unfold quic.Numbered.read
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok len =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    have h1 := took_ok h t1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    have h3 := and3_val first
    step as ⟨nl, hnl⟩
    have hnl' : nl.val = first.val % 4 + 1 := by rw [hnl, h3]
    have hfrom : (core.convert.num.FromU64U8.from nl).val = nl.val :=
      core.convert.num.FromU64U8.from_val_eq _
    split
    · simp
    · rename_i hgt
      have hgt' : nl.val < len.value.val := by
        simp only [UScalar.le_equiv, not_le] at hgt; rw [hfrom] at hgt; exact hgt
      simp only [reader_at_eq, bind_ok]
      have hmd : quic.MAX_DATAGRAM.val = 65527 := by simp [quic.MAX_DATAGRAM]
      have hmin : (core.cmp.impls.OrdUsize.min r1.at quic.MAX_DATAGRAM).val ≤ 65527 := by
        simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
      step as ⟨i4, hi4⟩
      split
      · simp
      · rename_i hle
        have hle' : len.value.val ≤ i4.val := by
          simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hle
          rw [cast_u64_val] at hle; exact hle
        have hi4b : i4.val ≤ 65527 := by omega
        step with pn_took r1 h1 nl as ⟨res2, r2, hres2⟩
        cases res2 with
        | Err e => err_case
        | Ok pn =>
          obtain ⟨c2, hpn⟩ := hres2
          have h2 := took_ok h1 hpn.took
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          have hcu : (UScalar.cast .Usize len.value).val = len.value.val := by
            rw [UScalar.cast_val_eq]
            apply Nat.mod_eq_of_lt
            have : (65527 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
              rw [UScalarTy.Usize_numBits_eq]
              rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
            omega
          have hfu : (core.convert.num.FromUsizeU8.from nl).val = nl.val :=
            core.convert.num.FromUsizeU8.from_val_eq _
          step as ⟨i8, hi8⟩
          step with span_spec r2 i8 h2 as ⟨res3, r3, hres3⟩
          cases res3 with
          | Err e => err_case
          | Ok sp =>
            obtain ⟨hle3, hadv3, hs3, hend3⟩ := hres3
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
            have t3 := took_of_adv h2 hadv3
            have hdl : ((window r2).take i8.val).length = i8.val := by
              rw [List.length_take, window_length r2 h2]; omega
            refine ⟨c1, c2, (window r2).take i8.val,
              NumberedTook.mk ?_ ?_ (by rw [hpn.octs_eq, hnl']) (by rw [← hnl']; exact hpn.val_lt)
                (by rw [hpn.len_eq, hnl']) ?_ (by rw [hdl, hi8, hcu, hfu]; omega)⟩
            · have := took_trans t1 (took_trans hpn.took t3)
              simpa [List.append_assoc] using this
            · rw [hdl, hi8, hcu, hfu, hnl']
              have : first.val % 4 + 1 + (len.value.val - (first.val % 4 + 1)) = len.value.val := by
                omega
              rw [this]; exact e1
            · have hb1 := took_bytes_eq t1
              have hb2 := took_bytes_eq hpn.took
              simp only [window, spanBytes, hs3, hend3, hadv3.at_eq, List.take_take, hb2, hb1]
              rw [Nat.min_eq_left hle3]
              congr 1
              omega

private structure Quad where
  a : U8
  b : U8
  c : U8
  d : U8

/-- Four octets are the big-endian octets of the number they read as. -/
theorem be32_bytes (p : Std.Array U8 4#usize) :
    Wire.beBytes 4 (core.num.U32.from_be_bytes p).val = p.val := by
  have hlen : p.val.length = 4 := by simp
  obtain ⟨q, hxy⟩ : ∃ q : Quad, p.val = [q.a, q.b, q.c, q.d] := by
    match hm : p.val, hlen with
    | [a, b, c, d], _ => exact ⟨Quad.mk a b c d, rfl⟩
  have hp : p = Std.Array.make 4#usize [q.a, q.b, q.c, q.d] :=
    Std.Array.ext _ _ (by rw [hxy]; rfl)
  rw [hp, Pz.be32_val]
  have hb : Wire.beNat [q.a, q.b, q.c, q.d] =
      ((q.a.val * 256 + q.b.val) * 256 + q.c.val) * 256 + q.d.val := by
    simp [Wire.beNat]
  rw [← hb]
  have := Wire.beBytes_beNat [q.a, q.b, q.c, q.d]
  simpa using this

theorem version_pz_size :
    (quic.Version.Insts.Fictionet_pzFromBytes : fictionet_pz.FromBytes quic.Version).SIZE =
      ok 4#usize := by
  unfold quic.Version.Insts.Fictionet_pzFromBytes quic.Version.Insts.Fictionet_pzFromBytes.SIZE
  rfl

/-- The four octets of a long header's Version, read big-endian. -/
theorem version_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.read quic.Version.Insts.Fictionet_pzFromBytes r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' x.value.val
      | .Err _ => True ⦄ := by
  apply spec_mono (reader_read_spec quic.Version.Insts.Fictionet_pzFromBytes 4#usize
    version_pz_size r h (fun x bs => x.value.val = bs) (by
      intro s hsl
      show quic.Version.Insts.Fictionet_pzFromBytes.read_from_prefix s ⦃ _ => _ ⦄
      rw [quic.Version.read_from_prefix_eq]
      have hlen : ¬ s.length < (4#usize).val := by rw [hsl]; decide
      simp only [Pz.readOf, hlen, ↓reduceDIte, spec_ok]
      have hw := quic.Version.read_write (Pz.headOf 4#usize s hlen)
      simp only [quic.Version.bytes] at hw
      rw [hw, Pz.headOf_val]
      have : (4#usize).val = s.val.length := by simpa [Slice.length] using hsl.symm
      rw [this, List.take_length]))
  rintro ⟨res, r'⟩ hres
  dsimp only [Std.WP.uncurry'] at hres ⊢
  cases res with
  | Err _ => trivial
  | Ok x =>
    dsimp only
    obtain ⟨_, hadv, hx⟩ := hres
    rw [hx]
    exact took_of_adv h hadv

theorem id_fits_spec (version : U32) (id : fictionet_codec.parse.Span) :
    quic.LongFields.id_fits version id ⦃ b =>
      b = true → Known version.val → id.end.val - id.start.val ≤ 20 ⦄ := by
  unfold quic.LongFields.id_fits
  have hs := sat_sub_val id.end id.start
  split
  · simp only [bind_ok, fictionet_codec.parse.Span.len, ↓reduceIte, spec_ok, decide_eq_true_eq]
    intro hle _
    simp only [max_cid_len_eq, UScalar.le_equiv] at hle
    rw [hs] at hle; simpa using hle
  · simp only [bind_ok, fictionet_codec.parse.Span.len, ↓reduceIte, spec_ok, decide_eq_true_eq]
    intro hle _
    simp only [max_cid_len_eq, UScalar.le_equiv] at hle
    rw [hs] at hle; simpa using hle
  · rename_i h1 h2
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
    intro _ hk
    rcases hk with hk | hk
    · exact absurd (UScalar.eq_of_val_eq (by rw [hk]; decide)) h1
    · exact absurd (UScalar.eq_of_val_eq (by rw [hk]; decide)) h2

/-- `LongFields::read_id`: a length octet and that many octets. -/
theorem read_id_took (version : U32) (r : quic.wire.Reader) (h : Ok' r) :
    quic.LongFields.read_id version r ⦃ res r' =>
      match res with
      | .Ok sp => ∃ lb d, ReadIdTook version r r' sp lb d
      | .Err _ => True ⦄ := by
  unfold quic.LongFields.read_id
  step with byte_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok lb =>
    have t1 := hres
    have h1 := took_ok h t1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
    step with span_spec r1 (core.convert.num.FromUsizeU8.from lb) h1 as ⟨res2, r2, hres2⟩
    cases res2 with
    | Err e => err_case
    | Ok sp =>
      obtain ⟨hle, hadv, hs, hend⟩ := hres2
      have t2 := took_of_adv h1 hadv
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with id_fits_spec version sp as ⟨b, hfit⟩
      have hlb : (core.convert.num.FromUsizeU8.from lb).val = lb.val :=
        core.convert.num.FromUsizeU8.from_val_eq _
      have hb1 := took_bytes_eq t1
      have hd : (window r1).take (core.convert.num.FromUsizeU8.from lb).val = spanBytes r.bytes sp := by
        simp only [window, spanBytes, hs, hend, hadv.at_eq, List.take_take, hb1]
        rw [Nat.min_eq_left hle]
        congr 1
        omega
      have hdl : ((window r1).take (core.convert.num.FromUsizeU8.from lb).val).length = lb.val := by
        rw [List.length_take, window_length r1 h1, hlb]; omega
      split
      · rename_i hbt
        simp only [spec_ok]
        refine ⟨lb, (window r1).take (core.convert.num.FromUsizeU8.from lb).val,
          ReadIdTook.mk (by simpa using took_trans t1 t2) hdl.symm hd (fun hk => ?_)⟩
        have := hfit hbt hk
        rw [hdl]
        rw [hend, hs, hadv.at_eq, hlb] at this
        omega
      · simp

/-- `LongFields::read_from`: the Version, then the two connection IDs, each
after its length octet. -/
theorem longFields_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.LongFields.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok lf => ∃ hp : HeadParts, LongFieldsTook r r' lf hp
      | .Err _ => True ⦄ := by
  unfold quic.LongFields.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with version_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok ver =>
    have t1 := hres
    have h1 := took_ok h t1
    have hb1 := took_bytes_eq t1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_pz.byteorder.U32.get]
    step with read_id_took (core.num.U32.from_be_bytes ver.value) r1 h1 as ⟨res2, r2, hres2⟩
    cases res2 with
    | Err e => err_case
    | Ok dc =>
      obtain ⟨l1, d1, hr1⟩ := hres2
      have h2 := took_ok h1 hr1.took
      have hb2 := took_bytes_eq hr1.took
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with read_id_took (core.num.U32.from_be_bytes ver.value) r2 h2 as ⟨res3, r3, hres3⟩
      cases res3 with
      | Err e => err_case
      | Ok sc =>
        obtain ⟨l2, d2, hr2⟩ := hres3
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨HeadParts.mk ver.value.val l1 d1 l2 d2, LongFieldsTook.mk ?_ ?_ hr1.lb_eq
          (by rw [hr1.data_eq, hb1]) hr2.lb_eq (by rw [hr2.data_eq, hb2, hb1])
          (fun hk => ⟨hr1.known_le hk, hr2.known_le hk⟩)⟩
        · have := took_trans t1 (took_trans hr1.took hr2.took)
          simpa [List.append_assoc] using this
        · simp only [QuicSpec.beBytes, be32_bytes]

theorem long_kind_spec (version : U32) (first : U8) :
    quic.long_kind version first ⦃ k => k = kindOf version.val (first.val / 16 % 4) ⦄ := by
  unfold quic.long_kind
  split
  · rename_i h0
    simp only [spec_ok, kindOf]
    have : version.val = 0 := by rw [h0]; rfl
    simp [this]
  · rename_i h0
    have h0' : version.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    split
    · simp only [bind_ok, ↓reduceIte]
      step as ⟨i, hi, _⟩
      have hi' : i.val = first.val / 16 := by rw [hi, Nat.shiftRight_eq_div_pow]
      simp only [lift, bind_ok]
      have hb := and3_val i
      rw [hi'] at hb
      split
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e0 e1 e2
        have n0 : first.val / 16 % 4 ≠ 0 := fun e => e0 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        have n1 : first.val / 16 % 4 ≠ 1 := fun e => e1 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        have n2 : first.val / 16 % 4 ≠ 2 := fun e => e2 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        rw [spec_ok]
        simp only [kindOf, n0, n1, n2, ↓reduceIte]
        rfl
    · simp only [bind_ok, ↓reduceIte]
      step as ⟨i, hi, _⟩
      have hi' : i.val = first.val / 16 := by rw [hi, Nat.shiftRight_eq_div_pow]
      simp only [lift, bind_ok]
      have hb := and3_val i
      rw [hi'] at hb
      split
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e; rw [← hb, e, spec_ok]; rfl
      · rename_i e1 e2 e3
        have n1 : first.val / 16 % 4 ≠ 1 := fun e => e1 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        have n2 : first.val / 16 % 4 ≠ 2 := fun e => e2 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        have n3 : first.val / 16 % 4 ≠ 3 := fun e => e3 (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))
        rw [spec_ok]
        simp only [kindOf, n1, n2, n3, ↓reduceIte]
        rfl
    · rename_i h1 h2
      have h1' : version.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have h2' : version.val ≠ 0x6b3343cf := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [spec_ok, kindOf, h0', h1', h2']

/-- Octets whose count is a multiple of four are 32-bit versions,
big-endian. -/
theorem chunks4 : ∀ (l : List U8), l.length % 4 = 0 → ∃ vs : List Nat,
    vs.length * 4 = l.length ∧ (∀ x ∈ vs, x < 2 ^ 32) ∧ octs l = vs.flatMap (QuicSpec.beBytes 4)
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | a :: b :: c :: d :: rest, h => by
    obtain ⟨vs, h1, h2, h3⟩ := chunks4 rest (by simp at h; omega)
    refine ⟨Wire.beNat [a, b, c, d] :: vs, ?_, ?_, ?_⟩
    · simp; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · have := Wire.beNat_lt [a, b, c, d]
        simpa using this
      · exact h2 x hx
    · have h4 := octs_beNat [a, b, c, d]
      simp only [List.length_cons, List.length_nil] at h4
      rw [List.flatMap_cons, ← h4, ← h3]
      simp

/-- Bits of a first octet, on numbers (evaluated for all 256 values). -/
theorem bits8 (n : Nat) (h : n < 256) : Bits8 n :=
  Bits8.mk
    ((by decide +kernel : ∀ n < 256, n &&& 128 = 0 ↔ n / 128 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 64 = 0 ↔ n / 64 % 2 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 12 = 0 ↔ n / 4 % 4 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 24 = 0 ↔ n / 8 % 4 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 32 = 0 ↔ n / 32 % 2 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 4 = 0 ↔ n / 4 % 2 = 0) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 127 = n % 128) n h)
    ((by decide +kernel : ∀ n < 256, n &&& 15 = n % 16) n h)

theorem u8_lt (x : U8) : x.val < 256 := by have := x.hBounds; simpa using this

theorem and_eq_zero (x c : U8) : (x &&& c = 0#u8) ↔ x.val &&& c.val = 0 := by
  constructor
  · intro e; have := congrArg UScalar.val e; rw [UScalar.val_and] at this; simpa using this
  · intro e; apply UScalar.eq_of_val_eq; rw [UScalar.val_and, e]; rfl

/-- The kinds `kindOf` gives, as the spec's long packet types. -/
theorem kind_facts (ver bits : Nat) (hb : bits < 4) : KindFacts ver bits := by
  by_cases h0 : ver = 0
  · refine KindFacts.mk (by simp [h0]) (by simp [kindOf, h0]) (by simp [kindOf, h0])
      (by simp [kindOf, h0]) (by simp [kindOf, h0]) (by simp [kindOf, h0])
  · by_cases h1 : ver = 1
    · subst h1
      refine KindFacts.mk (by simp [kindOf]; split_ifs <;> simp_all)
        (by simp [kindOf]; split_ifs <;> simp_all) ?_ ?_ ?_ ?_ <;> intro h <;>
        refine ⟨.v1, rfl, ?_⟩ <;> simp only [kindOf] at h <;>
        split_ifs at h <;> simp_all [QuicSpec.LongType.bits] <;> omega
    · by_cases h2 : ver = 0x6b3343cf
      · subst h2
        refine KindFacts.mk (by simp [kindOf]; split_ifs <;> simp_all)
          (by simp [kindOf]; split_ifs <;> simp_all) ?_ ?_ ?_ ?_ <;> intro h <;>
          refine ⟨.v2, rfl, ?_⟩ <;> simp only [kindOf] at h <;>
          split_ifs at h <;> simp_all [QuicSpec.LongType.bits] <;> omega
      · refine KindFacts.mk (by simp [kindOf, h0, h1, h2])
          (fun _ => ⟨h0, fun hk => by rcases hk with hk | hk <;> contradiction⟩)
          (by simp [kindOf, h0, h1, h2]) (by simp [kindOf, h0, h1, h2])
          (by simp [kindOf, h0, h1, h2]) (by simp [kindOf, h0, h1, h2])

end QuicPacketFacts
