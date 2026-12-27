import QuicProofs.Effect.FrameRead
import QuicProofs.Effect.WriterFacts

/-! # Reading QUIC transport parameters: effect lemmas

What `TransportParameter::read_from`, its value reader and
`PreferredAddress::read_from` (`src/quic.rs`) take from a reader's part,
and what the QUIC RFC spec says those octets encode (RFC 9000 section 18). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicParamFacts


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
    obtain ⟨hle, hadv, hs, hend⟩ := hres
    simp only [spec_ok]
    have t := took_of_adv h hadv
    have hwin : window { r1 with «at» := sp.start, «end» := sp.end } = (window r).take count.val := by
      simp only [window, hs, hend, hadv.bytes, hadv.at_eq]
      rw [List.take_take, Nat.min_eq_left hle]
      congr 1
      omega
    obtain ⟨h1, h2⟩ := h
    have hbody_ok : Ok' { r1 with «at» := sp.start, «end» := sp.end } := by
      refine ⟨?_, ?_⟩
      · simp only [hs, hend, hadv.at_eq]; omega
      · simp only [hend, hadv.bytes]; exact le_trans hadv.at_le h2
    refine ⟨by rw [hwin]; exact t, hbody_ok, hadv.bytes, ?_⟩
    rw [hwin, List.length_take, window_length r ⟨h1, h2⟩]
    omega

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

theorem preferred_head_pz_size_val :
    quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE = 25#usize := by
  unfold quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE
  rfl

theorem preferred_head_pz_size :
    (quic.PreferredHead.Insts.Fictionet_pzFromBytes :
      fictionet_pz.FromBytes quic.PreferredHead).SIZE = ok 25#usize := by
  unfold quic.PreferredHead.Insts.Fictionet_pzFromBytes
    quic.PreferredHead.Insts.Fictionet_pzFromBytes.SIZE
  rfl

/-- The 25 octets of a preferred address's fixed part. -/
theorem preferredHead_bytes_eq (v : quic.PreferredHead) :
    quic.PreferredHead.bytes v =
      v.ipv4.val ++ (v.ipv4_port.val ++ (v.ipv6.val ++ (v.ipv6_port.val ++ [v.cid_len]))) := rfl

theorem head_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.read quic.PreferredHead.Insts.Fictionet_pzFromBytes r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' (quic.PreferredHead.bytes x)
      | .Err _ => True ⦄ := by
  apply spec_mono (reader_read_spec quic.PreferredHead.Insts.Fictionet_pzFromBytes 25#usize
    preferred_head_pz_size r h (fun x bs => quic.PreferredHead.bytes x = bs) (by
      intro s hsl
      show quic.PreferredHead.Insts.Fictionet_pzFromBytes.read_from_prefix s ⦃ _ => _ ⦄
      rw [quic.PreferredHead.read_from_prefix_eq]
      have hlen : ¬ s.length < (25#usize).val := by rw [hsl]; decide
      simp only [Pz.readOf, hlen, ↓reduceDIte, spec_ok]
      rw [quic.PreferredHead.read_write, Pz.headOf_val]
      have : (25#usize).val = s.val.length := by simpa [Slice.length] using hsl.symm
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

/-- The spec's preferred address of a translated one, its connection ID
read from `bs`. -/
def addressOf (bs : Slice U8) (a : quic.PreferredAddress) : QuicSpec.PreferredAddress :=
  QuicSpec.PreferredAddress.mk (octs a.ipv4.val) a.ipv4_port.val (octs a.ipv6.val) a.ipv6_port.val
    (octs (spanBytes bs a.connection_id)) (octs a.reset_token.val)

theorem preferredAddressEnc_of {pa : QuicSpec.PreferredAddress} {bs : QuicSpec.Bytes}
    (h4 : pa.ipv4.length = 4) (hp4 : pa.ipv4Port < 2 ^ 16)
    (h6 : pa.ipv6.length = 16) (hp6 : pa.ipv6Port < 2 ^ 16)
    (hc : pa.connectionId.length < 2 ^ 8) (ht : pa.resetToken.length = 16)
    (hbs : bs = pa.ipv4 ++ QuicSpec.beBytes 2 pa.ipv4Port ++ pa.ipv6 ++
      QuicSpec.beBytes 2 pa.ipv6Port ++ [UInt8.ofNat pa.connectionId.length] ++
      pa.connectionId ++ pa.resetToken) :
    QuicSpec.PreferredAddressEnc pa bs := by
  refine ⟨h4, hp4, h6, ?_⟩
  refine ⟨hp6, hc, ht, hbs⟩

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
      simp only [bind_ok, lift]
      step with span_spec r1 (core.convert.num.FromUsizeU8.from hd.cid_len) h1 as ⟨res3, r2, hres3⟩
      cases res3 with
      | Err e => err_case
      | Ok sp =>
        obtain ⟨hle, hadv, hs, hend⟩ := hres3
        have t2 := took_of_adv h1 hadv
        have h2' := took_ok h1 t2
        simp only [bind_ok]
        step with array_took r2 h2' 16#usize as ⟨res4, r3, hres4⟩
        cases res4 with
        | Err e => err_case
        | Ok tk =>
          have t3 := hres4
          simp only [bind_ok,
            fictionet_pz.byteorder.U16.get, spec_ok]
          have hcid : (core.convert.num.FromUsizeU8.from hd.cid_len).val = hd.cid_len.val :=
            core.convert.num.FromUsizeU8.from_val_eq _
          have hb1 := took_bytes_eq t1
          have hd' : (window r1).take (core.convert.num.FromUsizeU8.from hd.cid_len).val =
              spanBytes r.bytes sp := by
            simp only [window, spanBytes, hs, hend, hadv.at_eq, List.take_take, hb1]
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
            refine preferredAddressEnc_of (by simp)
              (by have := (core.num.U16.from_be_bytes hd.ipv4_port).hBounds; simpa using this)
              (by simp)
              (by have := (core.num.U16.from_be_bytes hd.ipv6_port).hBounds; simpa using this)
              (by rw [hcidl]; have := hd.cid_len.hBounds; simpa using this) (by simp) ?_
            simp only [quic.PreferredHead.bytes, QuicSpec.beBytes, be16_bytes, List.map_append,
              List.map_cons, oct_ofNat, List.append_assoc, List.cons_append,
              List.nil_append]
            rw [List.length_map, hdl]

/-- The spec's reading of a translated parameter value whose octets are `V`. -/
def ValueMeaning (bs : Slice U8) (V : QuicSpec.Bytes) : quic.ParameterValue → Prop
  | .Number n => QuicSpec.IntegerValue n.value.val V
  | .Preferred a => QuicSpec.PreferredAddressEnc (addressOf bs a) V
  | .Bytes sp => V = octs (spanBytes bs sp)

/-- Output facts of `TransportParameter::read_from`. -/
structure ParamReadOk (r r' : quic.wire.Reader) (p : quic.TransportParameter)
    (c : List U8) (V : QuicSpec.Bytes) : Prop where
  took : Took r r' c
  enc : QuicSpec.TransportParameterEnc p.id.value.val V (octs c)
  meaning : ValueMeaning r.bytes V p.value

/-- A reader with nothing left after taking `c` took all of its part. -/
theorem took_all {r r' : quic.wire.Reader} {c : List U8} (t : Took r r' c)
    (hz : core.num.Usize.saturating_sub r'.end r'.at = 0#usize) : window r = c := by
  rw [t.window_eq, left_zero r' hz, List.append_nil]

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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [left_val]
      simp only [bind_ok]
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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [left_val]
      simp only [bind_ok]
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
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      rw [left_val]
      simp only [bind_ok]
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
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          rw [left_val]
          simp only [bind_ok]
          split
          · simp
          · rename_i hz
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
            simp only [spec_ok, ValueMeaning]
            rw [took_all t hz]
            exact enc
      · step with rest_took body h as ⟨sp, r1, hrest⟩
        rw [left_val]
        simp only [bind_ok]
        split
        · simp
        · rename_i hz
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
          simp only [spec_ok, ValueMeaning]
          rw [took_all hrest.took hz]
          exact rfl
    · step with rest_took body h as ⟨sp, r1, hrest⟩
      rw [left_val]
      simp only [bind_ok]
      split
      · simp
      · rename_i hz
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
        simp only [spec_ok, ValueMeaning]
        rw [took_all hrest.took hz]
        exact rfl

theorem vvalid_ok (n : quic.varint.VarInt) : quic.varint.VarInt.valid n ⦃ _ => True ⦄ :=
  spec_mono (QuicWriterFacts.valid_spec n) (fun _ _ => trivial)

theorem pvalid_ok (v : quic.ParameterValue) (id : U64) :
    quic.ParameterValue.valid v id ⦃ _ => True ⦄ := by
  unfold quic.ParameterValue.valid
  simp only [max_stream_count_eq]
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
      | .Ok p => ∃ (c : List U8) (V : QuicSpec.Bytes), ParamReadOk r r' p c V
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
      simp only [bind_ok]
      rw [left_val]
      simp only [bind_ok, lift]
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
          simp only [bind_ok]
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
              refine ⟨c1 ++ c2 ++ window body, octs (window body),
                ParamReadOk.mk ?_ ⟨octs (c1 ++ c2), ?_, ?_⟩ ?_⟩
              · have := took_trans t1 (took_trans t2 t3)
                simpa [List.append_assoc] using this
              · rw [List.length_map, hbl, hcu]
                exact varints_cons e1 (varints_one e2)
              · simp [List.map_append]
              · rw [hbb, hbt2, hbt1] at hres4
                exact hres4
            · simp

end QuicParamFacts
