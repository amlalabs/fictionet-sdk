import QuicProofs.Lemmas.ParamFacts

/-! # Reading QUIC packets: the steps

What `Packet::read` (`src/quic.rs`) and its parts take from a reader's part:
the packet number, the Length-covered rest of a long header packet, the
version and connection IDs of a long header, and the first octet's bits,
and what the QUIC RFC spec says those octets encode (RFC 9000 section 17). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicPacketFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Octets are the big-endian octets, in as many octets, of the number they
read as. -/
theorem octs_beNat (c : List U8) : octs c = QuicSpec.beBytes c.length (Wire.beNat c) := by
  simp only [QuicSpec.beBytes, Wire.beBytes_beNat]

/-- `PacketNumber::read_from`: one to four octets, big-endian. -/
theorem pn_took (r : quic.wire.Reader) (h : Ok' r) (len : U8) :
    quic.PacketNumber.read_from r len ⦃ res r' =>
      match res with
      | .Ok pn => 1 ≤ len.val ∧ len.val ≤ 4 ∧ pn.len = len ∧ ∃ c, Took r r' c ∧
          c.length = len.val ∧ pn.value.val = Wire.beNat c ∧
          pn.value.val < 2 ^ (8 * len.val) ∧ octs c = QuicSpec.beBytes len.val pn.value.val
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
        obtain ⟨hle, hb, he, ha, hae, hv⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        have t := took_of_adv h ⟨hb, he, ha, hae⟩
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
        refine ⟨hl1, hl4, rfl, _, t, hcl, by rw [hcast, hv], by rw [hcast, hv]; omega, ?_⟩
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
      | .Ok nb => ∃ c1 c2 d, Took r r' (c1 ++ c2 ++ d) ∧
          QuicSpec.VarintEnc (first.val % 4 + 1 + d.length) (octs c1) ∧
          octs c2 = QuicSpec.beBytes (first.val % 4 + 1) nb.number.value.val ∧
          nb.number.value.val < 2 ^ (8 * (first.val % 4 + 1)) ∧
          nb.number.len.val = first.val % 4 + 1 ∧
          d = spanBytes r.bytes nb.payload ∧ 1 ≤ d.length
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
      simp only [quic.wire.Reader.impl.at, bind_ok]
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
          obtain ⟨-, hl4, hpl, c2, t2, hc2l, hpv, hpb, hpo⟩ := hres2
          have h2 := took_ok h1 t2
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
            obtain ⟨hle3, hb3, he3, ha3, hae3, hs3, hend3⟩ := hres3
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
            have t3 := took_of_adv h2 ⟨hb3, he3, ha3, hae3⟩
            have hdl : ((window r2).take i8.val).length = i8.val := by
              rw [List.length_take, window_length r2 h2]; omega
            refine ⟨c1, c2, (window r2).take i8.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have := took_trans t1 (took_trans t2 t3)
              simpa [List.append_assoc] using this
            · rw [hdl, hi8, hcu, hfu, hnl']
              have : first.val % 4 + 1 + (len.value.val - (first.val % 4 + 1)) = len.value.val := by
                omega
              rw [this]; exact e1
            · rw [hpo, hnl']
            · rw [← hnl']; exact hpb
            · rw [hpl, hnl']
            · have hb1 := took_bytes_eq t1
              have hb2 := took_bytes_eq t2
              simp only [window, spanBytes, hs3, hend3, ha3, List.take_take, hb2, hb1]
              rw [Nat.min_eq_left hle3]
              congr 1
              omega
            · rw [hdl, hi8, hcu, hfu]; omega

/-- Four octets are the big-endian octets of the number they read as. -/
theorem be32_bytes (p : Std.Array U8 4#usize) :
    Wire.beBytes 4 (core.num.U32.from_be_bytes p).val = p.val := by
  have hlen : p.val.length = 4 := by simp
  obtain ⟨a, b, c, d, hxy⟩ : ∃ a b c d, p.val = [a, b, c, d] := by
    match hm : p.val, hlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hp : p = Std.Array.make 4#usize [a, b, c, d] := Std.Array.ext _ _ (by rw [hxy]; rfl)
  rw [hp, Pz.be32_val]
  have hb : Wire.beNat [a, b, c, d] = ((a.val * 256 + b.val) * 256 + c.val) * 256 + d.val := by
    simp [Wire.beNat]
  rw [← hb]
  have := Wire.beBytes_beNat [a, b, c, d]
  simpa using this

/-- The four octets of a long header's Version, read big-endian. -/
theorem version_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.read quic.Version.Insts.Fictionet_pzFromBytes r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' x.value.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.read
  simp only [quic.Version.Insts.Fictionet_pzFromBytes, bind_ok]
  have h4 : quic.Version.Insts.Fictionet_pzFromBytes.SIZE = 4#usize := by
    simp [quic.Version.Insts.Fictionet_pzFromBytes.SIZE]
  rw [h4]
  step with span_spec r 4#usize h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have t := took_of_adv h ⟨hb, he, ha, hae⟩
    step as ⟨s1, hs1v, hs1l⟩
    rw [quic.Version.read_from_prefix_eq, bind_ok]
    have hlen : ¬ s1.length < (4#usize).val := by
      rw [hs1l, hend, hs, ha]; simp
    simp only [Pz.readOf, hlen, ↓reduceDIte]
    have h4v : (4#usize).val = 4 := by simp
    have : (quic.Version.ofBytes (Pz.headOf 4#usize s1 hlen)).value.val = (window r).take 4 := by
      have := quic.Version.read_write (Pz.headOf 4#usize s1 hlen)
      simp only [quic.Version.bytes] at this
      rw [this, Pz.headOf_val, hs1v, hs, hend, hb, h4v, take_window r _ hle]
      simp only [List.slice, ha, List.take_take]
      congr 1
      omega
    have key : Took r r1 (quic.Version.ofBytes (Pz.headOf 4#usize s1 hlen)).value.val := by
      rw [this]; exact t
    simp only [Std.uncurry, spec_ok]
    exact key

/-- Versions 1 and 2. -/
abbrev Known (v : Nat) : Prop := v = 1 ∨ v = 0x6b3343cf

theorem id_fits_spec (version : U32) (id : fictionet_codec.parse.Span) :
    quic.LongFields.id_fits version id ⦃ b =>
      b = true → Known version.val → id.end.val - id.start.val ≤ 20 ⦄ := by
  unfold quic.LongFields.id_fits
  have hs := sat_sub_val id.end id.start
  split
  · simp only [bind_ok, fictionet_codec.parse.Span.len, ↓reduceIte, spec_ok, decide_eq_true_eq]
    intro hle _
    simp only [quic.MAX_CID_LEN, UScalar.le_equiv] at hle
    rw [hs] at hle; simpa using hle
  · simp only [bind_ok, fictionet_codec.parse.Span.len, ↓reduceIte, spec_ok, decide_eq_true_eq]
    intro hle _
    simp only [quic.MAX_CID_LEN, UScalar.le_equiv] at hle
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
      | .Ok sp => ∃ lb d, Took r r' (lb :: d) ∧ lb.val = d.length ∧ d = spanBytes r.bytes sp ∧
          (Known version.val → d.length ≤ 20)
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
      obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres2
      have t2 := took_of_adv h1 ⟨hb, he, ha, hae⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with id_fits_spec version sp as ⟨b, hfit⟩
      have hlb : (core.convert.num.FromUsizeU8.from lb).val = lb.val :=
        core.convert.num.FromUsizeU8.from_val_eq _
      have hb1 := took_bytes_eq t1
      have hd : (window r1).take (core.convert.num.FromUsizeU8.from lb).val = spanBytes r.bytes sp := by
        simp only [window, spanBytes, hs, hend, ha, List.take_take, hb1]
        rw [Nat.min_eq_left hle]
        congr 1
        omega
      have hdl : ((window r1).take (core.convert.num.FromUsizeU8.from lb).val).length = lb.val := by
        rw [List.length_take, window_length r1 h1, hlb]; omega
      split
      · rename_i hbt
        simp only [spec_ok]
        refine ⟨lb, _, by simpa using took_trans t1 t2, hdl.symm, hd, fun hk => ?_⟩
        have := hfit hbt hk
        rw [hdl]
        rw [hend, hs, ha, hlb] at this
        omega
      · simp

/-- `LongFields::read_from`: the Version, then the two connection IDs, each
after its length octet. -/
theorem longFields_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.LongFields.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok lf => ∃ cv l1 d1 l2 d2, Took r r' (cv ++ (l1 :: d1) ++ (l2 :: d2)) ∧
          octs cv = QuicSpec.beBytes 4 lf.version.val ∧
          l1.val = d1.length ∧ d1 = spanBytes r.bytes lf.dcid ∧
          l2.val = d2.length ∧ d2 = spanBytes r.bytes lf.scid ∧
          (Known lf.version.val → d1.length ≤ 20 ∧ d2.length ≤ 20)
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
      obtain ⟨l1, d1, t2, hl1, hd1, hk1⟩ := hres2
      have h2 := took_ok h1 t2
      have hb2 := took_bytes_eq t2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with read_id_took (core.num.U32.from_be_bytes ver.value) r2 h2 as ⟨res3, r3, hres3⟩
      cases res3 with
      | Err e => err_case
      | Ok sc =>
        obtain ⟨l2, d2, t3, hl2, hd2, hk2⟩ := hres3
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨ver.value.val, l1, d1, l2, d2, ?_, ?_, hl1, by rw [hd1, hb1], hl2,
          by rw [hd2, hb2, hb1], fun hk => ⟨hk1 hk, hk2 hk⟩⟩
        · have := took_trans t1 (took_trans t2 t3)
          simpa [List.append_assoc] using this
        · simp only [QuicSpec.beBytes, be32_bytes]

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
theorem bits8 : ∀ n < 256,
    (n &&& 128 = 0 ↔ n / 128 = 0) ∧ (n &&& 64 = 0 ↔ n / 64 % 2 = 0) ∧
    (n &&& 12 = 0 ↔ n / 4 % 4 = 0) ∧ (n &&& 24 = 0 ↔ n / 8 % 4 = 0) ∧
    (n &&& 32 = 0 ↔ n / 32 % 2 = 0) ∧ (n &&& 4 = 0 ↔ n / 4 % 2 = 0) ∧
    n &&& 127 = n % 128 ∧ n &&& 15 = n % 16 := by
  decide +kernel

theorem u8_lt (x : U8) : x.val < 256 := by have := x.hBounds; simpa using this

theorem and_eq_zero (x c : U8) : (x &&& c = 0#u8) ↔ x.val &&& c.val = 0 := by
  constructor
  · intro e; have := congrArg UScalar.val e; rw [UScalar.val_and] at this; simpa using this
  · intro e; apply UScalar.eq_of_val_eq; rw [UScalar.val_and, e]; rfl


/-- The spec's reading of a translated packet whose octets are `img`, its
spans into `bs`; `cidLen` is the receiver's short header connection ID
length. -/
def PacketMeaning (bs : Slice U8) (cidLen : Nat) (img : QuicSpec.Bytes) : quic.Packet → Prop
  | .VersionNegotiation unused header versions => header.version.val = 0 ∧
      ∃ vs : List Nat, vs.length = versions.count.val ∧
        QuicSpec.PacketImage cidLen (.versionNegotiation unused.val
          (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid)) vs) img 0
  | .OtherVersion bits header data => header.version.val ≠ 0 ∧ ¬ Known header.version.val ∧
      bits.val < 128 ∧ QuicSpec.byte0 img = 0x80 + bits.val ∧
      QuicSpec.LongPrefix img header.version.val (octs (spanBytes bs header.dcid))
        (octs (spanBytes bs header.scid)) (octs (spanBytes bs data))
  | .Retry unused header token tag => ∃ v : QuicSpec.Version, v.wire = header.version.val ∧
      QuicSpec.PacketImage cidLen (.retry v unused.val (octs (spanBytes bs header.dcid))
        (octs (spanBytes bs header.scid)) (octs (spanBytes bs token)) (octs (spanBytes bs tag)))
        img 0
  | .Initial header token _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.initial v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          (octs (spanBytes bs token.data)) number.len.val number.value.val
          (octs (spanBytes bs payload))) img pnOff
  | .ZeroRtt header _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.zeroRtt v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          number.len.val number.value.val (octs (spanBytes bs payload))) img pnOff
  | .Handshake header _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.handshake v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          number.len.val number.value.val (octs (spanBytes bs payload))) img pnOff
  | .Short spin kp dcid number payload => ∃ pnOff, QuicSpec.PacketImage cidLen
      (.oneRtt spin 0 kp (octs (spanBytes bs dcid)) number.len.val number.value.val
        (octs (spanBytes bs payload))) img pnOff

/-- The packets with no Length field, which run to the end of the datagram
(RFC 9000 12.2). -/
def Unbounded : quic.Packet → Prop
  | .Initial .. | .ZeroRtt .. | .Handshake .. => False
  | _ => True

/-- What a packet read from `r0` meets. -/
abbrev PacketPost (r0 : quic.wire.Reader) (cidLen : Nat) :
    core.result.Result quic.Packet quic.Error × quic.wire.Reader → Prop
  | (.Ok p, r') => ∃ c, Took r0 r' c ∧ (Unbounded p → r'.at = r0.end) ∧
      PacketMeaning r0.bytes cidLen (octs c) p
  | (.Err _, _) => True

/-- A long header read up to the end of its Source Connection ID. -/
def HeadOk (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) : Prop :=
  ∃ cv l1 d1 l2 d2, pre = first :: (cv ++ (l1 :: d1) ++ (l2 :: d2)) ∧ Took r0 r1 pre ∧
    octs cv = QuicSpec.beBytes 4 lf.version.val ∧
    l1.val = d1.length ∧ d1 = spanBytes r0.bytes lf.dcid ∧
    l2.val = d2.length ∧ d2 = spanBytes r0.bytes lf.scid ∧
    (Known lf.version.val → d1.length ≤ 20 ∧ d2.length ≤ 20) ∧ first.val / 128 = 1

theorem head_octs {first : U8} {cv d1 d2 : List U8} {l1 l2 : U8}
    (hl1 : l1.val = d1.length) (hl2 : l2.val = d2.length) :
    octs (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) =
      [UInt8.ofNat first.val] ++ octs cv ++ [UInt8.ofNat (octs d1).length] ++ octs d1 ++
        [UInt8.ofNat (octs d2).length] ++ octs d2 := by
  simp [oct_ofNat, hl1, hl2]

theorem rest_len (r : quic.wire.Reader) (h : Ok' r) (sp : fictionet_codec.parse.Span)
    (hs : sp.start = r.at) (he : sp.end = r.end) :
    (spanBytes r.bytes sp).length = (core.num.Usize.saturating_sub sp.end sp.start).val := by
  rw [sat_sub_val]
  obtain ⟨h1, h2⟩ := h
  simp only [Slice.length] at h2
  simp only [spanBytes, List.length_take, List.length_drop, hs, he]
  omega

/-- A Version Negotiation packet: the rest, a multiple of four octets, is the
supported versions. -/
theorem vn_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields) (pre : List U8)
    (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre) (hv : lf.version.val = 0) :
    quic.Packet.read_unnumbered first .Negotiation lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨cv, l1, d1, l2, d2, rfl, t1, hcv, hl1, hd1, hl2, hd2, -, hlong⟩ := hd
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, t2, ha2, hs2, he2⟩
  simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i hne
    simp only [fictionet_codec.parse.Span.len, core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
      bind_ok]
    split
    · rename_i hm
      have hlr := rest_len r1 h1 rest hs2 he2
      simp only [beq_iff_eq] at hm
      step as ⟨q, hq, _⟩
      step as ⟨i2, hi2⟩
      simp only [quic.wire.List.new, bind_ok]
      rw [spec_ok]
      obtain ⟨vs, hvl, hvlt, hvs⟩ := chunks4 (spanBytes r1.bytes rest) (by rw [hlr]; simpa using hm)
      have hf := bits8 first.val (u8_lt first)
      have hu : q.val = first.val % 128 := by
        rw [hq, UScalar.val_and]; have : (127#u8).val = 127 := by simp
        rw [this]; exact hf.2.2.2.2.2.2.1
      refine ⟨_, took_trans t1 t2, fun _ => by rw [ha2, took_end_eq t1], hv, vs, ?_, ?_⟩
      · rw [hi2]; rw [hlr] at hvl
        omega
      · refine ⟨by rw [hu]; omega, ?_, ?_, hvlt, rfl, ?_⟩
        · rw [← hd1, List.length_map, ← hl1]; have := u8_lt l1; omega
        · rw [← hd2, List.length_map, ← hl2]; have := u8_lt l2; omega
        · rw [List.map_append, head_octs hl1 hl2, ← hd1, ← hd2, hcv, hv, hu, ← hvs]
          have : 0x80 + first.val % 128 = first.val := by have := u8_lt first; omega
          rw [this]
    · rw [spec_ok]; exact trivial

/-- A long header of a version this code does not know: the rest is opaque. -/
theorem other_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields) (pre : List U8)
    (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre) (hv0 : lf.version.val ≠ 0)
    (hk : ¬ Known lf.version.val) :
    quic.Packet.read_unnumbered first .Other lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨cv, l1, d1, l2, d2, rfl, t1, hcv, hl1, hd1, hl2, hd2, -, hlong⟩ := hd
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, t2, ha2, hs2, he2⟩
  simp only [lift, bind_ok, spec_ok]
  have hf := bits8 first.val (u8_lt first)
  have hu : (first &&& 127#u8).val = first.val % 128 := by
    rw [UScalar.val_and]; have : (127#u8).val = 127 := by simp
    rw [this]; exact hf.2.2.2.2.2.2.1
  refine ⟨_, took_trans t1 t2, fun _ => by rw [ha2, took_end_eq t1], hv0, hk, by rw [hu]; omega,
    ?_, ⟨UInt8.ofNat first.val, ?_, ?_, ?_, ?_⟩⟩
  · show (QuicSpec.byte0 ((⟨first.bv⟩ : UInt8) :: _)) = _
    rw [hu]; simp only [QuicSpec.byte0, List.headD_cons]
    show first.val = 0x80 + first.val % 128
    have := u8_lt first; omega
  · rw [List.map_append, head_octs hl1 hl2, ← hd1, ← hd2, hcv, ← hb1]
  · rw [← hd1, List.length_map, ← hl1]; have := u8_lt l1; omega
  · rw [← hd2, List.length_map, ← hl2]; have := u8_lt l2; omega
  · have := lf.version.hBounds; simpa using this


theorem known_of_wire (v : QuicSpec.Version) : Known v.wire := by
  cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two adjacent spans are the span from the first's start to the second's
end. -/
theorem span_split (bs : Slice U8) (a m b : Usize) (h1 : a.val ≤ m.val) (h2 : m.val ≤ b.val) :
    spanBytes bs ⟨a, m⟩ ++ spanBytes bs ⟨m, b⟩ = spanBytes bs ⟨a, b⟩ := by
  simp only [spanBytes]
  rw [show b.val - a.val = (m.val - a.val) + (b.val - m.val) by omega, List.take_add,
    List.drop_drop, show a.val + (m.val - a.val) = m.val by omega]

/-- A Retry packet: the rest is the token, then the 16-octet tag. -/
theorem retry_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre)
    (v : QuicSpec.Version) (hvw : v.wire = lf.version.val)
    (hbits : first.val / 16 % 4 = QuicSpec.LongType.bits v .retry)
    (hfix : first.val / 64 % 2 = 1) :
    quic.Packet.read_unnumbered first .Retry lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨cv, l1, d1, l2, d2, rfl, t1, hcv, hl1, hd1, hl2, hd2, h20, hlong⟩ := hd
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  have hk := known_of_wire v
  rw [hvw] at hk
  obtain ⟨h20a, h20b⟩ := h20 hk
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, t2, ha2, hs2, he2⟩
  have hlr := rest_len r1 h1 rest hs2 he2
  have hs := sat_sub_val rest.end rest.start
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i hgt
    have hgt' : 16 < rest.end.val - rest.start.val := by
      simp only [quic.RETRY_TAG_LEN, UScalar.le_equiv, not_le] at hgt
      rw [hs] at hgt; simpa using hgt
    have h16 : quic.RETRY_TAG_LEN.val = 16 := by simp [quic.RETRY_TAG_LEN]
    step as ⟨split, hsplit⟩
    simp only [lift, bind_ok]
    rw [spec_ok]
    have hf := bits8 first.val (u8_lt first)
    have hu : (first &&& 15#u8).val = first.val % 16 := by
      rw [UScalar.val_and]; have : (15#u8).val = 15 := by simp
      rw [this]; exact hf.2.2.2.2.2.2.2
    have hsv : split.val = rest.end.val - 16 := by rw [hsplit, h16]
    have hsp := span_split r1.bytes rest.start split rest.end (by omega) (by omega)
    have hok1 := h1
    obtain ⟨_, hend1⟩ := hok1
    refine ⟨_, took_trans t1 t2, fun _ => by rw [ha2, took_end_eq t1], v, hvw, by rw [hu]; omega,
      ?_, ?_, ?_, rfl, ?_⟩
    · rw [← hd1, List.length_map]; exact h20a
    · rw [← hd2, List.length_map]; exact h20b
    · rw [List.length_map]
      simp only [spanBytes, List.length_take, List.length_drop]
      rw [← hb1, he2]
      rw [he2] at hsv
      simp only [Slice.length] at hend1
      omega
    · simp only [QuicSpec.retryWithoutTag]
      rw [hu, List.map_append, head_octs hl1 hl2, ← hd1, ← hd2, hcv, ← hvw, ← hb1]
      have hfirst : 0xC0 + 16 * QuicSpec.LongType.bits v .retry + first.val % 16 = first.val := by
        have := u8_lt first; omega
      rw [hfirst]
      have hrest : spanBytes r1.bytes rest =
          spanBytes r1.bytes ⟨rest.start, split⟩ ++ spanBytes r1.bytes ⟨split, rest.end⟩ := by
        rw [hsp]
      rw [hrest]
      simp [List.append_assoc]

/-- The kinds `kindOf` gives, as the spec's long packet types. -/
theorem kind_facts (ver bits : Nat) (hb : bits < 4) :
    (kindOf ver bits = .Negotiation → ver = 0) ∧
    (kindOf ver bits = .Other → ver ≠ 0 ∧ ¬ Known ver) ∧
    (kindOf ver bits = .Initial → ∃ v : QuicSpec.Version, v.wire = ver ∧
      bits = QuicSpec.LongType.bits v .initial) ∧
    (kindOf ver bits = .ZeroRtt → ∃ v : QuicSpec.Version, v.wire = ver ∧
      bits = QuicSpec.LongType.bits v .zeroRtt) ∧
    (kindOf ver bits = .Handshake → ∃ v : QuicSpec.Version, v.wire = ver ∧
      bits = QuicSpec.LongType.bits v .handshake) ∧
    (kindOf ver bits = .Retry → ∃ v : QuicSpec.Version, v.wire = ver ∧
      bits = QuicSpec.LongType.bits v .retry) := by
  unfold kindOf
  by_cases h0 : ver = 0
  · simp [h0]
  · by_cases h1 : ver = 1
    · subst h1
      refine ⟨by split_ifs <;> simp_all, by split_ifs <;> simp_all, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
        refine ⟨.v1, rfl, ?_⟩ <;> split_ifs at h <;> simp_all [QuicSpec.LongType.bits] <;> omega
    · by_cases h2 : ver = 0x6b3343cf
      · subst h2
        refine ⟨by split_ifs <;> simp_all, by split_ifs <;> simp_all, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
          refine ⟨.v2, rfl, ?_⟩ <;> split_ifs at h <;> simp_all [QuicSpec.LongType.bits] <;> omega
      · simp only [h0, h1, h2, ↓reduceIte]
        refine ⟨by simp, fun _ => ⟨h0, fun hk => by rcases hk with hk | hk <;> contradiction⟩,
          by simp, by simp, by simp, by simp⟩


/-- The header, packet number and payload of a long header packet with a
packet number, as the spec lays it out (RFC 9000 17.2, Figures 15 to 17). -/
theorem long_pn (v : QuicSpec.Version) (t : QuicSpec.LongType) (first : U8)
    (hf : first.val = 0xC0 + 16 * t.bits v + first.val % 4)
    {cv d1 d2 c1 c2 pl : List U8} {l1 l2 : U8} (ts : QuicSpec.Bytes) (pn : Nat)
    (hcv : octs cv = QuicSpec.beBytes 4 v.wire) (hl1 : l1.val = d1.length)
    (hl2 : l2.val = d2.length) (h20 : d1.length ≤ 20 ∧ d2.length ≤ 20)
    (henc : QuicSpec.VarintEnc (first.val % 4 + 1 + pl.length) (octs c1))
    (hpn : octs c2 = QuicSpec.beBytes (first.val % 4 + 1) pn)
    (hlt : pn < 2 ^ (8 * (first.val % 4 + 1))) (hpl : 1 ≤ pl.length) :
    ∃ pnOff, QuicSpec.LongPnImage v t 0 (octs d1) (octs d2) ts (first.val % 4 + 1) pn (octs pl)
      (octs (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) ++ ts ++ octs (c1 ++ c2 ++ pl)) pnOff := by
  refine ⟨_, by decide, by omega, by omega, hlt, by simpa using h20.1, by simpa using h20.2,
    by simpa using hpl, octs c1, by simpa using henc, rfl, ?_⟩
  rw [head_octs hl1 hl2, hcv, List.map_append, List.map_append, hpn]
  have : 0xC0 + 16 * t.bits v + 4 * 0 + (first.val % 4 + 1 - 1) = first.val := by omega
  rw [this]
  simp [List.append_assoc]

/-- The type bits of a long header packet with a packet number, from the
checks `read_long` makes: the form bit, the fixed bit and the reserved bits. -/
theorem first_long (first : U8) (b : Nat) (hlong : first.val / 128 = 1)
    (hfix : first.val / 64 % 2 = 1) (hres : first.val / 4 % 4 = 0) (hb : first.val / 16 % 4 = b) :
    first.val = 0xC0 + 16 * b + first.val % 4 := by
  have := u8_lt first
  omega


theorem fix_of (first : U8) (h : ¬ first &&& 64#u8 = 0#u8) : first.val / 64 % 2 = 1 := by
  have hf := (bits8 first.val (u8_lt first)).2.1
  have h' : ¬ first.val &&& 64 = 0 := by
    intro e; apply h; rw [and_eq_zero]; simpa using e
  have : ¬ first.val / 64 % 2 = 0 := fun e => h' (hf.mpr e)
  omega

theorem res_of (first : U8) (h : ¬ (first &&& 12#u8 != 0#u8) = true) : first.val / 4 % 4 = 0 := by
  have hf := (bits8 first.val (u8_lt first)).2.2.1
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  rw [and_eq_zero] at h
  exact hf.mp (by simpa using h)

/-- The numbered long header packets: Initial (with its token), 0-RTT and
Handshake. -/
theorem numbered_image (r0 r2 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) (hd : HeadOk r0 r2 first lf pre)
    (v : QuicSpec.Version) (hvw : v.wire = lf.version.val) (t : QuicSpec.LongType)
    (hbits : first.val / 16 % 4 = t.bits v) (hfix : first.val / 64 % 2 = 1)
    (hres : first.val / 4 % 4 = 0) :
    ∀ (ts : List U8) (r3 r4 : quic.wire.Reader) (c1 c2 pl : List U8) (pn : Nat),
      Took r2 r3 ts → Took r3 r4 (c1 ++ c2 ++ pl) →
      QuicSpec.VarintEnc (first.val % 4 + 1 + pl.length) (octs c1) →
      octs c2 = QuicSpec.beBytes (first.val % 4 + 1) pn → pn < 2 ^ (8 * (first.val % 4 + 1)) →
      1 ≤ pl.length →
      Took r0 r4 (pre ++ (ts ++ (c1 ++ c2 ++ pl))) ∧ ∃ pnOff, QuicSpec.LongPnImage v t 0
        (octs (spanBytes r0.bytes lf.dcid)) (octs (spanBytes r0.bytes lf.scid)) (octs ts)
        (first.val % 4 + 1) pn (octs pl) (octs (pre ++ (ts ++ (c1 ++ c2 ++ pl)))) pnOff := by
  intro ts r3 r4 c1 c2 pl pn t3 t4 e4 hpn hlt hpl
  obtain ⟨cv, l1, d1, l2, d2, rfl, t1, hcv, hl1, hd1, hl2, hd2, h20, hlong⟩ := hd
  refine ⟨took_trans t1 (took_trans t3 t4), ?_⟩
  have hk := known_of_wire v
  rw [hvw] at hk
  rw [← hd1, ← hd2, List.map_append, List.map_append, ← List.append_assoc]
  rw [← hvw] at hcv
  exact long_pn v t first (first_long first _ hlong hfix hres hbits) (octs ts) pn hcv hl1 hl2
    (h20 hk) e4 hpn hlt hpl


/-- Closes the branch of a refused packet read. -/
macro "perr" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, PacketPost])

theorem numbered_tail (r0 r3 : quic.wire.Reader) (first : U8) (cidLen : Nat) (h3 : Ok' r3)
    (K : quic.Numbered → quic.Packet)
    (hK : ∀ (nb : quic.Numbered) (r4 : quic.wire.Reader) (c1 c2 pl : List U8),
      Took r3 r4 (c1 ++ c2 ++ pl) →
      QuicSpec.VarintEnc (first.val % 4 + 1 + pl.length) (octs c1) →
      octs c2 = QuicSpec.beBytes (first.val % 4 + 1) nb.number.value.val →
      nb.number.value.val < 2 ^ (8 * (first.val % 4 + 1)) →
      nb.number.len.val = first.val % 4 + 1 → pl = spanBytes r3.bytes nb.payload →
      1 ≤ pl.length → PacketPost r0 cidLen (.Ok (K nb), r4)) :
    (do
      let (r1, reader2) ← quic.Numbered.read first r3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (K val1), reader2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            quic.Packet (core.convert.FromSame quic.Error) residual
        ok (r2, reader2)) ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  step with numbered_took first r3 h3 as ⟨res, r4, hres⟩
  cases res with
  | Err e => perr
  | Ok nb =>
    obtain ⟨c1, c2, pl, t4, e4, hpn, hlt, hlen, hpl, hpl1⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [spec_ok]
    exact hK nb r4 c1 c2 pl t4 e4 hpn hlt hlen hpl hpl1

/-- `read_long`: a long header packet, of each kind. -/
theorem read_long_spec (r0 r1 : quic.wire.Reader) (first : U8) (cidLen : Nat) (h0 : Ok' r0)
    (t0 : Took r0 r1 [first]) (hlong : first.val / 128 = 1) :
    quic.Packet.read_long first r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  unfold quic.Packet.read_long
  step with longFields_took r1 h1 as ⟨res, r2, hres⟩
  cases res with
  | Err e => perr
  | Ok lf =>
    obtain ⟨cv, l1, d1, l2, d2, t2, hcv, hl1, hd1, hl2, hd2, h20⟩ := hres
    have h2 := took_ok h1 t2
    have hb2 := took_bytes_eq t2
    have hd : HeadOk r0 r2 first lf (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) :=
      ⟨cv, l1, d1, l2, d2, rfl, by simpa using took_trans t0 t2, hcv, hl1, by rw [hd1, hb1], hl2,
        by rw [hd2, hb1], h20, hlong⟩
    have hdt : Took r0 r2 (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) := by
      simpa using took_trans t0 t2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with long_kind_spec lf.version first as ⟨kind, hk⟩
    have kf := kind_facts lf.version.val (first.val / 16 % 4) (Nat.mod_lt _ (by decide))
    cases kind with
    | Initial =>
      obtain ⟨v, hvw, hbits⟩ := kf.2.2.1 hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          step with octets_took r2 h2 as ⟨res3, r3, hres3⟩
          cases res3 with
          | Err e => perr
          | Ok tok =>
            obtain ⟨tl, d, t3, e3, hdd, -, -⟩ := hres3
            have h3 := took_ok h2 t3
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            apply numbered_tail r0 r3 first cidLen h3
            intro nb r4 c1 c2 pl t4 e4 hpn hlt hlen hpl hpl1
            obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .initial hbits hfix
              hres (tl ++ d) r3 r4 c1 c2 pl nb.number.value.val t3 t4 e4 hpn hlt hpl1
            have hb3 := took_bytes_eq t3
            have hd' : d = spanBytes r0.bytes tok.data := by rw [hdd, hb2, hb1]; rfl
            have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hpl, hb3, hb2, hb1]
            refine ⟨_, ht, fun h => by simp [Unbounded] at h, v, hvw, pnOff, octs tl, ?_, ?_⟩
            · rw [← hd', List.length_map]; exact e3
            · rw [hlen, ← hd', ← hpl', ← List.map_append]
              exact hi
    | ZeroRtt =>
      obtain ⟨v, hvw, hbits⟩ := kf.2.2.2.1 hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          apply numbered_tail r0 r2 first cidLen h2
          intro nb r4 c1 c2 pl t4 e4 hpn hlt hlen hpl hpl1
          obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .zeroRtt hbits hfix
            hres [] r2 r4 c1 c2 pl nb.number.value.val (took_nil r2 h2) t4 e4 hpn hlt hpl1
          have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hpl, hb2, hb1]
          refine ⟨_, ht, fun h => by simp [Unbounded] at h, v, hvw, pnOff, ?_⟩
          rw [hlen, ← hpl']
          exact hi
    | Handshake =>
      obtain ⟨v, hvw, hbits⟩ := kf.2.2.2.2.1 hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          apply numbered_tail r0 r2 first cidLen h2
          intro nb r4 c1 c2 pl t4 e4 hpn hlt hlen hpl hpl1
          obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .handshake hbits hfix
            hres [] r2 r4 c1 c2 pl nb.number.value.val (took_nil r2 h2) t4 e4 hpn hlt hpl1
          have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hpl, hb2, hb1]
          refine ⟨_, ht, fun h => by simp [Unbounded] at h, v, hvw, pnOff, ?_⟩
          rw [hlen, ← hpl']
          exact hi
    | Retry =>
      obtain ⟨v, hvw, hbits⟩ := kf.2.2.2.2.2 hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        exact retry_took r0 r2 first lf _ cidLen h0 hd v hvw hbits hfix
    | Negotiation =>
      have hv := kf.1 hk.symm
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      exact vn_took r0 r2 first lf _ cidLen h0 hd hv
    | Other =>
      obtain ⟨hv0, hkn⟩ := kf.2.1 hk.symm
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      exact other_took r0 r2 first lf _ cidLen h0 hd hv0 hkn


theorem bit_bool (x : U8) (c : U8) (n : Nat) (hc : c.val = 2 ^ n) (hn : n < 8) :
    ((x &&& c) != 0#u8).toNat = x.val / 2 ^ n % 2 := by
  have hx := u8_lt x
  have key : ∀ m < 256, ∀ k < 8, (m &&& 2 ^ k = 0 ↔ m / 2 ^ k % 2 = 0) := by decide +kernel
  have hk := key x.val hx n hn
  by_cases h : x &&& c = 0#u8
  · have : x.val &&& 2 ^ n = 0 := by rw [← hc]; exact (and_eq_zero x c).mp h
    simp only [h, bne_self_eq_false, Bool.toNat_false]
    omega
  · have : ¬ x.val &&& 2 ^ n = 0 := by rw [← hc]; exact fun e => h ((and_eq_zero x c).mpr e)
    have hne : (x &&& c != 0#u8) = true := by simp only [bne_iff_ne, ne_eq]; exact h
    rw [hne, Bool.toNat_true]
    have : ¬ x.val / 2 ^ n % 2 = 0 := fun e => this (hk.mpr e)
    omega

/-- `read_short`: a 1-RTT packet, its payload the rest of the octets. -/
theorem read_short_spec (r0 r1 : quic.wire.Reader) (first : U8) (len : Usize) (h0 : Ok' r0)
    (t0 : Took r0 r1 [first]) (hshort : first.val / 128 = 0) (h20 : len.val ≤ 20) :
    quic.Packet.read_short first len r1 ⦃ res r' => PacketPost r0 len.val (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  have he1 := took_end_eq t0
  unfold quic.Packet.read_short
  simp only [lift, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i h64
    have hfix := fix_of first h64
    split
    · rw [spec_ok]; exact trivial
    · rename_i h24
      have hres : first.val / 8 % 4 = 0 := by
        have hf := (bits8 first.val (u8_lt first)).2.2.2.1
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h24
        rw [and_eq_zero] at h24
        exact hf.mp (by simpa using h24)
      step with span_spec r1 len h1 as ⟨res, r2, hres2⟩
      cases res with
      | Err e => perr
      | Ok sp =>
        obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres2
        have t2 := took_of_adv h1 ⟨hb, he, ha, hae⟩
        have h2 := took_ok h1 t2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have h3 := and3_val first
        step as ⟨nl, hnl⟩
        have hnl' : nl.val = first.val % 4 + 1 := by rw [hnl, h3]
        step with pn_took r2 h2 nl as ⟨res3, r3, hres3⟩
        cases res3 with
        | Err e => perr
        | Ok pn =>
          obtain ⟨-, -, hpl, c2, t3, hc2l, hpv, hpb, hpo⟩ := hres3
          have h3' := took_ok h2 t3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with rest_took r3 h3' as ⟨payload, r4, t4, ha4, hs4, he4⟩
          simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
          split
          · rw [spec_ok]; exact trivial
          · rename_i hne
            have hlr := rest_len r3 h3' payload hs4 he4
            have hsp := sat_sub_val payload.end payload.start
            have hpl1 : 1 ≤ (spanBytes r3.bytes payload).length := by
              rw [hlr, hsp]; simp only [decide_eq_true_eq, UScalar.le_equiv, not_le] at hne; omega
            rw [spec_ok]
            have hb2 := took_bytes_eq t2
            have hb3 := took_bytes_eq t3
            have hspin := bit_bool first 32#u8 5 (by simp) (by decide)
            have hkp := bit_bool first 4#u8 2 (by simp) (by decide)
            have hdl : ((window r1).take len.val).length = len.val := by
              rw [List.length_take, window_length r1 h1]; omega
            have hd : (window r1).take len.val = spanBytes r0.bytes sp := by
              simp only [window, spanBytes, hs, hend, ha, List.take_take, hb1]
              rw [Nat.min_eq_left hle]
              congr 1
              omega
            refine ⟨_, took_trans t0 (took_trans t2 (took_trans t3 t4)),
              fun _ => by rw [ha4, took_end_eq t3, took_end_eq t2, took_end_eq t0], 1 + len.val, by decide,
              by rw [hpl, hnl']; omega, by rw [hpl, hnl']; omega, by rw [hpl, hnl']; rw [hnl'] at hpb; exact hpb,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.length_map, ← hd, hdl]
            · rw [List.length_map, ← hd, hdl]; exact h20
            · rw [List.length_map, ← hb1, ← hb2, ← hb3]; exact hpl1
            · rw [List.length_map, ← hd, hdl]
            · rw [hnl'] at hpo
              rw [hpl, hnl', ← hpo, ← hd, hb3, hb2, hb1]
              simp only [List.map_append, List.map_cons, List.map_nil, oct_ofNat]
              have : 0x40 + 0x20 * (first &&& 32#u8 != 0#u8).toNat + 8 * 0 +
                  4 * (first &&& 4#u8 != 0#u8).toNat + (first.val % 4 + 1 - 1) = first.val := by
                rw [hspin, hkp]; have := u8_lt first; norm_num; omega
              rw [this]
              simp [List.append_assoc]

theorem fin_packet (bytes : Slice U8) (cidLen : Nat) (p : quic.Packet) (r2 : quic.wire.Reader)
    (c : List U8) (h0 : Ok' ⟨bytes, 0#usize, Slice.len bytes⟩)
    (t : Took ⟨bytes, 0#usize, Slice.len bytes⟩ r2 c)
    (hu : Unbounded p → r2.at = Slice.len bytes)
    (hm : PacketMeaning bytes cidLen (octs c) p) :
    r2.at.val ≤ bytes.length ∧ (Unbounded p → r2.at.val = bytes.length) ∧
      PacketMeaning bytes cidLen (octs (bytes.val.take r2.at.val)) p := by
  have hc := took_bytes h0 t
  obtain ⟨-, -, ha, hle, -⟩ := t
  have h00 : (0#usize).val = 0 := by simp
  simp only [h00, Nat.zero_add, List.drop_zero] at ha hc
  refine ⟨by simpa [Slice.len, Slice.length] using hle,
    fun h => by rw [hu h]; simp [Slice.len, Slice.length], ?_⟩
  rw [ha, ← hc]
  exact hm

/-- `Packet::read`: one packet from the front of the octets, and how many it
takes. -/
theorem packet_took (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, n) => n.val ≤ bytes.length ∧ (Unbounded p → n.val = bytes.length) ∧
          PacketMeaning bytes cidLen.val (octs (bytes.val.take n.val)) p
      | .Err _ => True ⦄ := by
  unfold quic.Packet.read
  split
  · rw [spec_ok]; exact trivial
  · rename_i hlen
    have h20 : cidLen.val ≤ 20 := by
      simp only [quic.MAX_CID_LEN, gt_iff_lt, UScalar.lt_equiv, not_lt] at hlen; simpa using hlen
    simp only [quic.wire.Reader.new, bind_ok]
    have h0 : Ok' ⟨bytes, 0#usize, Slice.len bytes⟩ := ⟨by simp, by simp [Slice.len, Slice.length]⟩
    step with byte_took _ h0 as ⟨res, r1, hres⟩
    cases res with
    | Err e => perr
    | Ok first =>
      have t0 := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
      have hf := bits8 first.val (u8_lt first)
      split
      · rename_i h128
        have hshort : first.val / 128 = 0 := hf.1.mp (by rw [and_eq_zero] at h128; simpa using h128)
        step with read_short_spec _ r1 first cidLen h0 t0 hshort h20 as ⟨res2, r2, hres2⟩
        cases res2 with
        | Err e => perr
        | Ok p =>
          obtain ⟨c, t, hu, hm⟩ := hres2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, quic.wire.Reader.impl.at]
          split
          · rw [spec_ok]; exact trivial
          · rw [spec_ok]
            exact fin_packet bytes cidLen.val p r2 c h0 t hu hm
      · rename_i h128
        have hlong : first.val / 128 = 1 := by
          have : ¬ first.val / 128 = 0 := fun e => h128 ((and_eq_zero first 128#u8).mpr (by
            simpa using hf.1.mpr e))
          have := u8_lt first
          omega
        step with read_long_spec _ r1 first cidLen.val h0 t0 hlong as ⟨res2, r2, hres2⟩
        cases res2 with
        | Err e => perr
        | Ok p =>
          obtain ⟨c, t, hu, hm⟩ := hres2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, quic.wire.Reader.impl.at]
          split
          · rw [spec_ok]; exact trivial
          · rw [spec_ok]
            exact fin_packet bytes cidLen.val p r2 c h0 t hu hm

end QuicPacketFacts
