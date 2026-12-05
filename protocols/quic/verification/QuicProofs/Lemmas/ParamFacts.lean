import QuicProofs.Lemmas.FrameFacts
import QuicProofs.Lemmas.WriterFacts

/-! # Reading QUIC transport parameters: the steps

What `TransportParameter::read_from`, its value reader and
`PreferredAddress::read_from` (`src/quic.rs`) take from a reader's part,
and what the QUIC RFC spec says those octets encode (RFC 9000 section 18). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicParamFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- `Reader::part`: a reader over the next `count` octets, which the outer
reader passes. -/
theorem part_spec (r : quic.wire.Reader) (count : Usize) (h : Ok' r) :
    quic.wire.Reader.part r count ⦃ res r' =>
      match res with
      | .Ok body => Took r r' (window body) ∧ Ok' body ∧ body.bytes = r.bytes ∧
          (window body).length = count.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.part
  step with span_spec r count h as ⟨res, r1, hres⟩
  cases res with
  | Err e => simp
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [spec_ok]
    have t := took_of_adv h ⟨hb, he, ha, hae⟩
    have hok1 := took_ok h t
    have hwin : window { r1 with «at» := sp.start, «end» := sp.end } = (window r).take count.val := by
      simp only [window, hs, hend, hb, ha]
      rw [List.take_take, Nat.min_eq_left hle]
      congr 1
      omega
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [hwin]; exact t, ⟨?_, ?_⟩, hb, ?_⟩
    · simp only [hs, hend, ha]; omega
    · simp only [hend, hb]; exact le_trans hae h2
    · rw [hwin, List.length_take, window_length r ⟨h1, h2⟩]; omega

theorem left_zero (r : quic.wire.Reader)
    (hz : (core.num.Usize.saturating_sub r.end r.at) = 0#usize) : window r = [] := by
  have hs := sat_sub_val r.end r.at
  have : r.end.val - r.at.val = 0 := by rw [← hs, hz]; rfl
  simp [window, this]

/-- Two octets are the big-endian octets of the number they read as. -/
theorem be16_bytes (p : Std.Array U8 2#usize) :
    Wire.beBytes 2 (core.num.U16.from_be_bytes p).val = p.val := by
  have hlen : p.val.length = 2 := by simp
  obtain ⟨x, y, hxy⟩ : ∃ x y, p.val = [x, y] := by
    match hm : p.val, hlen with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have hp : p = Std.Array.make 2#usize [x, y] := Std.Array.ext _ _ (by rw [hxy]; rfl)
  rw [hp, Pz.be16_val]
  have hx : x.val < 256 := by have := x.hBounds; simpa using this
  have hy : y.val < 256 := by have := y.hBounds; simpa using this
  simp only [Wire.beBytes, Std.Array.make]
  have h1 : (x.val * 256 + y.val) / 256 ^ 1 = x.val := by omega
  have h0 : (x.val * 256 + y.val) / 256 ^ 0 = x.val * 256 + y.val := by simp
  rw [h1, h0, Wire.byte_val_self]
  congr 2
  apply UScalar.eq_of_val_eq
  rw [Wire.byte_val]
  omega

theorem validate_spec (x : quic.PreferredHead) :
    quic.PreferredHead.validate x ⦃ res =>
      match res with
      | .Ok _ => 1 ≤ x.cid_len.val ∧ x.cid_len.val ≤ 20
      | .Err _ => True ⦄ := by
  unfold quic.PreferredHead.validate
  split
  · simp
  · rename_i h1
    split
    · simp
    · rename_i h2
      simp only [spec_ok]
      constructor <;> scalar_tac

/-- The 25 octets of a preferred address's fixed part. -/
theorem head_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.read quic.PreferredHead.Insts.Fictionet_pzFromBytes r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' (quic.PreferredHead.bytes x)
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.read
  simp only [quic.PreferredHead.Insts.Fictionet_pzFromBytes, bind_ok]
  have h25 : quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE = 25#usize := by
    simp [quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE]
  rw [h25]
  step with span_spec r 25#usize h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have t := took_of_adv h ⟨hb, he, ha, hae⟩
    step as ⟨s1, hs1v, hs1l⟩
    rw [quic.PreferredHead.read_from_prefix_eq, bind_ok]
    have hlen : ¬ s1.length < (25#usize).val := by
      rw [hs1l, hend, hs, ha]; simp
    simp only [Pz.readOf, hlen, ↓reduceDIte]
    have h25v : (25#usize).val = 25 := by simp
    have : quic.PreferredHead.bytes (quic.PreferredHead.ofBytes (Pz.headOf 25#usize s1 hlen)) =
        (window r).take 25 := by
      rw [quic.PreferredHead.read_write, Pz.headOf_val, hs1v, hs, hend, hb, h25v,
        take_window r _ hle]
      simp only [List.slice, ha, List.take_take]
      congr 1
      omega
    have key : Took r r1 (quic.PreferredHead.bytes
        (quic.PreferredHead.ofBytes (Pz.headOf 25#usize s1 hlen))) := by
      rw [this]; exact t
    simp only [Std.uncurry, spec_ok]
    exact key

/-- The spec's preferred address of a translated one, its connection ID
read from `bs`. -/
def addressOf (bs : Slice U8) (a : quic.PreferredAddress) : QuicSpec.PreferredAddress :=
  ⟨octs a.ipv4.val, a.ipv4_port.val, octs a.ipv6.val, a.ipv6_port.val,
    octs (spanBytes bs a.connection_id), octs a.reset_token.val⟩

theorem preferred_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok a => ∃ c, Took r r' c ∧ QuicSpec.PreferredAddressEnc (addressOf r.bytes a) (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.PreferredAddress.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with head_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok hd =>
    have t1 := hres
    have h1 := took_ok h t1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with validate_spec hd as ⟨res2, h2⟩
    cases res2 with
    | Err e => err_case
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
      step with span_spec r1 (core.convert.num.FromUsizeU8.from hd.cid_len) h1 as ⟨res3, r2, hres3⟩
      cases res3 with
      | Err e => err_case
      | Ok sp =>
        obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres3
        have t2 := took_of_adv h1 ⟨hb, he, ha, hae⟩
        have h2' := took_ok h1 t2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with array_took r2 h2' 16#usize as ⟨res4, r3, hres4⟩
        cases res4 with
        | Err e => err_case
        | Ok tk =>
          have t3 := hres4
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            fictionet_pz.byteorder.U16.get, spec_ok]
          have hcid : (core.convert.num.FromUsizeU8.from hd.cid_len).val = hd.cid_len.val :=
            core.convert.num.FromUsizeU8.from_val_eq _
          have hb1 := took_bytes_eq t1
          have hd' : (window r1).take (core.convert.num.FromUsizeU8.from hd.cid_len).val =
              spanBytes r.bytes sp := by
            simp only [window, spanBytes, hs, hend, ha, List.take_take, hb1]
            rw [Nat.min_eq_left hle]
            congr 1
            omega
          have hdl : ((window r1).take (core.convert.num.FromUsizeU8.from hd.cid_len).val).length =
              hd.cid_len.val := by
            rw [List.length_take, window_length r1 h1, hcid]; omega
          refine ⟨quic.PreferredHead.bytes hd ++
            ((window r1).take (core.convert.num.FromUsizeU8.from hd.cid_len).val ++ tk.val), ?_, ?_⟩
          · exact took_trans t1 (took_trans t2 t3)
          · simp only [addressOf]
            rw [← hd']
            have hcidl : (octs ((window r1).take
                (core.convert.num.FromUsizeU8.from hd.cid_len).val)).length = hd.cid_len.val := by
              rw [List.length_map, hdl]
            refine ⟨by simp, by have := (core.num.U16.from_be_bytes hd.ipv4_port).hBounds; simpa using this,
              by simp, by have := (core.num.U16.from_be_bytes hd.ipv6_port).hBounds; simpa using this,
              by rw [hcidl]; have := hd.cid_len.hBounds; simpa using this, by simp, ?_⟩
            simp only [quic.PreferredHead.bytes, QuicSpec.beBytes, be16_bytes, List.map_append,
              List.map_cons, List.map_nil, oct_ofNat, hcidl, List.append_assoc, List.cons_append,
              List.nil_append]
            rw [List.length_map, hdl]

/-- The spec's reading of a translated parameter value whose octets are `V`. -/
def ValueMeaning (bs : Slice U8) (V : QuicSpec.Bytes) : quic.ParameterValue → Prop
  | .Number n => QuicSpec.IntegerValue n.value.val V
  | .Preferred a => QuicSpec.PreferredAddressEnc (addressOf bs a) V
  | .Bytes sp => V = octs (spanBytes bs sp)

/-- A reader with nothing left after taking `c` took all of its part. -/
theorem took_all {r r' : quic.wire.Reader} {c : List U8} (t : Took r r' c)
    (hz : core.num.Usize.saturating_sub r'.end r'.at = 0#usize) : window r = c := by
  obtain ⟨-, -, -, -, hw⟩ := t
  rw [hw, left_zero r' hz, List.append_nil]

theorem read_value_spec (id : U64) (body : quic.wire.Reader) (h : Ok' body) :
    quic.TransportParameter.read_value id body ⦃ res _ =>
      match res with
      | .Ok v => ValueMeaning body.bytes (octs (window body)) v
      | .Err _ => True ⦄ := by
  unfold quic.TransportParameter.read_value
  split
  · step with varint_took body h as ⟨res, r1, hres⟩
    cases res with
    | Err e => err_case
    | Ok n =>
      obtain ⟨c, t, enc, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val]
      split
      · simp
      · rename_i hz
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
        simp only [spec_ok, ValueMeaning]
        rw [took_all t hz]
        exact enc
  · step with varint_took body h as ⟨res, r1, hres⟩
    cases res with
    | Err e => err_case
    | Ok n =>
      obtain ⟨c, t, enc, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val]
      split
      · simp
      · rename_i hz
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
        simp only [spec_ok, ValueMeaning]
        rw [took_all t hz]
        exact enc
  · step with preferred_took body h as ⟨res, r1, hres⟩
    cases res with
    | Err e => err_case
    | Ok a =>
      obtain ⟨c, t, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val]
      split
      · simp
      · rename_i hz
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
        simp only [spec_ok, ValueMeaning]
        rw [took_all t hz]
        exact enc
  · split
    · split
      · step with varint_took body h as ⟨res, r1, hres⟩
        cases res with
        | Err e => err_case
        | Ok n =>
          obtain ⟨c, t, enc, -⟩ := hres
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val]
          split
          · simp
          · rename_i hz
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
            simp only [spec_ok, ValueMeaning]
            rw [took_all t hz]
            exact enc
      · step with rest_took body h as ⟨sp, r1, t, _, _, _⟩
        simp only [left_val, bind_ok]
        split
        · simp
        · rename_i hz
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
          simp only [spec_ok, ValueMeaning]
          rw [took_all t hz]
          exact rfl
    · step with rest_took body h as ⟨sp, r1, t, _, _, _⟩
      simp only [left_val, bind_ok]
      split
      · simp
      · rename_i hz
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
        simp only [spec_ok, ValueMeaning]
        rw [took_all t hz]
        exact rfl

theorem vvalid_ok (n : quic.varint.VarInt) : quic.varint.VarInt.valid n ⦃ _ => True ⦄ :=
  spec_mono (QuicWriterFacts.valid_spec n) (fun _ _ => trivial)

theorem pvalid_ok (v : quic.ParameterValue) (id : U64) :
    quic.ParameterValue.valid v id ⦃ _ => True ⦄ := by
  unfold quic.ParameterValue.valid quic.MAX_STREAM_COUNT
  split
  · repeat' split
    all_goals first
      | exact vvalid_ok _
      | (simp; done)
      | (step with vvalid_ok as ⟨b⟩
         split <;> first | (simp; done) | (step as ⟨i, hi, _⟩))
  · repeat' split
    all_goals simp
  · repeat' split
    all_goals simp [fictionet_codec.parse.Span.len, fictionet_codec.parse.Span.is_empty]

theorem param_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok p => ∃ (c : List U8) (V : QuicSpec.Bytes), Took r r' c ∧
          QuicSpec.TransportParameterEnc p.id.value.val V (octs c) ∧
          ValueMeaning r.bytes V p.value
      | .Err _ => True ⦄ := by
  unfold quic.TransportParameter.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok vid =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    have h1 := took_ok h t1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok vlen =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      have h2 := took_ok h1 t2
      have hs := sat_sub_val r2.end r2.at
      have hc := cast_u64_val (core.num.Usize.saturating_sub r2.end r2.at)
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val, lift]
      split
      · simp
      · rename_i hgt
        have hle : vlen.value.val ≤ (core.num.Usize.saturating_sub r2.end r2.at).val := by
          simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hgt
          rw [hc] at hgt; exact hgt
        have hcu := cast_usize_val vlen.value (core.num.Usize.saturating_sub r2.end r2.at) hle
        step with part_spec r2 (UScalar.cast .Usize vlen.value) h2 as ⟨res3, r3, hres3⟩
        cases res3 with
        | Err e => err_case
        | Ok body =>
          obtain ⟨t3, hbody, hbb, hbl⟩ := hres3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with read_value_spec vid.value body hbody as ⟨res4, b4, hres4⟩
          cases res4 with
          | Err e =>
            cases e <;> simp
          | Ok value =>
            simp only
            step with pvalid_ok as ⟨b⟩
            split
            · simp only [spec_ok]
              have hbt1 := took_bytes_eq t1
              have hbt2 := took_bytes_eq t2
              refine ⟨c1 ++ c2 ++ window body, octs (window body), ?_, ⟨octs (c1 ++ c2), ?_, ?_⟩, ?_⟩
              · have := took_trans t1 (took_trans t2 t3)
                simpa [List.append_assoc] using this
              · rw [List.length_map, hbl, hcu]
                exact varints_cons e1 (varints_one e2)
              · simp [List.map_append]
              · rw [hbb, hbt2, hbt1] at hres4
                exact hres4
            · simp

end QuicParamFacts
