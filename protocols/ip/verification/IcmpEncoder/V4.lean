import IcmpEncoder.Helpers

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
open Ipv4Write (wr wr_length)
open IcmpChecksum (toWire_wire natBytes_wire overwrite_wire wr_same wr_append byteAt_wr pseudo pseudo_wire
  pseudo_length pseudo_mod seal_form)
open IcmpWrite (fieldsOf write_ok_cases checksum_verifies_of_withChecksum be16_eq be32_eq
  beNat_append_left beNat_append_right be16_wire_beBytes be32_wire_beBytes be16_fields be32_fields
  sent_code_v4 sent_code_v6 byteAt_lt u8_val_lt u16_val_lt u32_val_lt wire_toWire)

set_option autoImplicit false

namespace IcmpEncoder

/-- The octets of translated bytes, as the spec reads them. -/
local notation:max "wire" l:arg => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


namespace IcmpEncoderInternal

/-! ## Per-message specifications of the ICMPv4 and ICMPv6 encoder pipelines -/

def finishEncode4 (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))

theorem finishEncode4_err {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {e : icmp.Error} {buf : Slice U8}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Err e, buf)) :
    finishEncode4 msg body = ok none := by
  unfold finishEncode4
  exact bind_eq_of hw rfl

theorem finishEncode4_ok {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {n : Usize} {buf buf' : Slice U8} {cs : U16}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf))
    (hcs : (do
      let st ← fictionet_codec.checksum.Internet.new
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) = ok cs)
    (hput : icmp.put16 buf 2#usize cs = ok buf') :
    finishEncode4 msg body = ok (some ((wire (buf'.val.take n.val)) ++ body)) := by
  unfold finishEncode4
  exact bind_eq_of hw (bind_eq_of hcs (bind_eq_of hput rfl))


def runEncode4 (x : Icmp4Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) ←
    match x with
    | .echoReply c id sq data =>
      ok (if c = 0 then some (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .destinationUnreachable c mtu orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig))
      ok (if okq then
        some (.V4DestinationUnreachable (UScalar.mk c)
          (match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)), orig)
        else none)
    | .sourceQuench _ orig => ok (some (.V4SourceQuench, orig))
    | .redirect c gw orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig))
      ok (if okq then
        some (.V4Redirect (UScalar.mk c)
          (Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])), orig)
        else none)
    | .echo c id sq data =>
      ok (if c = 0 then some (.V4EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
        else none)
    | .timeExceeded c orig => do
      let okq ← icmp.valid_v4_quote (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig))
      ok (if okq then some (.V4TimeExceeded (UScalar.mk c), orig) else none)
    | .parameterProblem c ptr orig => do
      let qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le' orig)
      let okq ← icmp.valid_v4_quote qslice
      if okq then ok (some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig))
      else if c = 0 ∧ ptr = 0 then do
        let okr ← icmp.reportable_v4_bad_ihl qslice
        ok (if okr then some (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr), orig) else none)
      else ok none
    | .timestamp c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampRequest
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .timestampReply c id sq o r t =>
      ok (if c = 0 then
        some (.V4TimestampReply
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t }, [])
        else none)
    | .informationRequest c id sq =>
      ok (if c = 0 then
        some (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .informationReply c id sq =>
      ok (if c = 0 then
        some (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, [])
        else none)
    | .unknown t c body => ok (some (.V4Unknown (UScalar.mk t) (UScalar.mk c), body))
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode4 msg body

theorem runEncode4_spec_echo (isReq : Bool) (c : BitVec 8) (id sq : BitVec 16)
    (data : FictionetSpec.Ip.Bytes) :
    let x := match isReq with | true => Icmp4Message.echo c id sq data | false => Icmp4Message.echoReply c id sq data
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  cases isReq
  · dsimp only
    unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          data .V4 0#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 0#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 0 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 0#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil, Nat.add_zero,
          List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 0#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hcv] at herr; omega
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hid, hsq, hdrop8]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 0 := icmp4Meaning_type_0 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Option.some.injEq, Icmp4Message.echoReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · dsimp only
    unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          data .V4 8#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 8#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩
      cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 8 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 8#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil, Nat.add_zero,
          List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 8#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hcv] at herr; omega
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hid, hsq, hdrop8]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 8 := icmp4Meaning_type_8 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Option.some.injEq, Icmp4Message.echo.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0

theorem runEncode4_spec_fixed (x : Icmp4Message)
    (hfix : (∃ c id sq o r t, x = .timestamp c id sq o r t ∨ x = .timestampReply c id sq o r t) ∨
      (∃ c id sq, x = .informationRequest c id sq ∨ x = .informationReply c id sq)) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  rcases hfix with ⟨c, id, sq, o, r, t, rfl | rfl⟩ | ⟨c, id, sq, rfl | rfl⟩
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4TimestampRequest
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t })
          [] .V4 13#u8 0#u8 20#usize rfl
          (check_sent_code_v4_ok 13#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (20#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 13 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen20 : out.length = 20 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 13#u8 0#u8 0#u16 []
          (Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 13#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat)
          (Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      have ho : be32 out 8 = o.toNat := by
        rw [be32_of_byteAt_eq _ _ 8 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat)
          (Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ []) o.toNat o.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have hr : be32 out 12 = r.toNat := by
        rw [be32_of_byteAt_eq _ _ 12 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat)
          (Wire.beBytes 4 t.toNat ++ []) r.toNat r.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have ht : be32 out 16 = t.toNat := by
        rw [be32_of_byteAt_eq _ _ 16 hbe (by omega)]
        have h := be32_fields 13#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat)
          [] t.toNat t.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen20, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen20, hid, hsq, ho, hr, ht]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 13 := icmp4Meaning_type_13 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.timestamp.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4TimestampReply
          { echo := { identifier := UScalar.mk id, sequence := UScalar.mk sq },
            originate := UScalar.mk o, receive := UScalar.mk r, transmit := UScalar.mk t })
          [] .V4 14#u8 0#u8 20#usize rfl
          (check_sent_code_v4_ok 14#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (20#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 14 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen20 : out.length = 20 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 14#u8 0#u8 0#u16 []
          (Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 14#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat)
          (Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ [])
          sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      have ho : be32 out 8 = o.toNat := by
        rw [be32_of_byteAt_eq _ _ 8 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat)
          (Wire.beBytes 4 r.toNat ++ Wire.beBytes 4 t.toNat ++ []) o.toNat o.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have hr : be32 out 12 = r.toNat := by
        rw [be32_of_byteAt_eq _ _ 12 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat)
          (Wire.beBytes 4 t.toNat ++ []) r.toNat r.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      have ht : be32 out 16 = t.toNat := by
        rw [be32_of_byteAt_eq _ _ 16 hbe (by omega)]
        have h := be32_fields 14#u8 0#u8 0#u16
          (Wire.beBytes 2 id.toNat ++ Wire.beBytes 2 sq.toNat ++ Wire.beBytes 4 o.toNat ++ Wire.beBytes 4 r.toNat)
          [] t.toNat t.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.length_append,
          Wire.length_beBytes, Nat.reduceAdd, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen20, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen20, hid, hsq, ho, hr, ht]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 14 := icmp4Meaning_type_14 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.timestampReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4InformationRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          [] .V4 15#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 15#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 15 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 15#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ []) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 15#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) [] sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen8, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen8, hid, hsq]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 15 := icmp4Meaning_type_15 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.informationRequest.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode4; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, _, hb0, hb1, hbe⟩ :=
        write_stream4_ok (.V4InformationReply { identifier := UScalar.mk id, sequence := UScalar.mk sq })
          [] .V4 16#u8 0#u8 8#usize rfl
          (check_sent_code_v4_ok 16#u8 0#u8 (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ [] = out at hlen hwc hcv hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 16 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 := hlen
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 16#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ []) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 16#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) [] sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, toWire, List.map_nil, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], trivial, trivial⟩
      · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
          icmp4CodeZeroTypes, hlen8, hcv] at herr
      · unfold icmp4Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, hlen8, hid, hsq]
    · rw [ite_neg hc0, bind_ok]; rw [WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
      have ht : icmpType m = 16 := icmp4Meaning_type_16 hmean
      have hcode0 := icmp4_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (by decide)
      unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
        Icmp4Message.informationReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0

theorem runEncode4_spec_error (x : Icmp4Message)
    (herr : (∃ c mtu orig, x = .destinationUnreachable c mtu orig) ∨
      (∃ c gw orig, x = .redirect c gw orig) ∨
      (∃ c orig, x = .timeExceeded c orig) ∨
      (∃ c ptr orig, x = .parameterProblem c ptr orig)) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  rcases herr with ⟨c, mtu, orig, rfl⟩ | ⟨c, gw, orig, rfl⟩ | ⟨c, orig, rfl⟩ | ⟨c, ptr, orig, rfl⟩
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      set nmtu : icmp.NextHopMtu := match mtu with | none => .Unused | some v => .Mtu (UScalar.mk v)
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4DestinationUnreachable (UScalar.mk c) nmtu }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _, _, _, hc15⟩
        have hnotshort : ¬ m.length < icmp4MinLength (icmpType m) := hnoerr .truncated
        have ht : icmpType m = 3 := icmp4Meaning_type_3 hmean
        unfold icmp4Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Option.some.injEq,
          Icmp4Message.destinationUnreachable.injEq] at hmean
        have hcode_val : icmpCode m = c.toNat := by
          have hlt256 : icmpCode m < 256 := byteAt_lt m 1
          rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]
        have hmtu_ok : icmp.check_next_hop_mtu (.V4DestinationUnreachable (UScalar.mk c) nmtu) = ok (.Ok ()) := by
          cases mtu with
          | none =>
            have hne4 : icmpCode m ≠ 4 := fun e => by have h2 := hmean.2.1; simp [e] at h2
            have hne4' : (UScalar.mk c : U8) ≠ 4#u8 := fun e => hne4 (by rw [hcode_val]; exact congrArg UScalar.val e)
            simp [nmtu, icmp.check_next_hop_mtu, hne4']
          | some v =>
            have heq4 : icmpCode m = 4 := by by_contra hne; have h2 := hmean.2.1; simp [hne] at h2
            have heq4' : (UScalar.mk c : U8) = 4#u8 := UScalar.eq_of_val_eq (by show c.toNat = 4; omega)
            simp [nmtu, icmp.check_next_hop_mtu, heq4']
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4DestinationUnreachable (UScalar.mk c) nmtu)
          .V4 3#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 3#u8 (UScalar.mk c) (Or.inl ⟨rfl, hc15⟩)) hmtu_ok rfl (by scalar_tac)
        rw [hw1] at hw0
        have := (Prod.mk.inj (ok_inj hw0)).1
        cases this
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc15 : c.toNat ≤ 15 := (sent_code_v4 3#u8 (UScalar.mk c) hsc).2.1 rfl
        have hc4_iff : c.toNat = 4 ↔ mtu.isSome := by
          cases mtu with
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
            intro e; have : (UScalar.mk c : U8) = 4#u8 := UScalar.eq_of_val_eq e
            simp [nmtu, icmp.check_next_hop_mtu, this] at hmtu
          | some v =>
            simp only [Option.isSome_some, iff_true]
            by_cases hc4 : (UScalar.mk c : U8) = 4#u8
            · exact congrArg UScalar.val hc4
            · simp [nmtu, icmp.check_next_hop_mtu, hc4] at hmtu
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4DestinationUnreachable (UScalar.mk c) nmtu) orig
            .V4 3#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 3 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 =
            match mtu with | none => 0 | some v => v.toNat := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          cases mtu with
          | none =>
            have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire orig) 0 (by norm_num)
            simpa only [nmtu, fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
              Nat.add_zero, List.append_assoc] using h
          | some v =>
            have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire orig) v.toNat (by have := v.isLt; omega)
            simpa only [nmtu, fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
              Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hq, hc15⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          have hns : ¬ out.length < icmp4MinLength 3 := by
            simp [icmp4MinLength]; omega
          simp only [icmpType, icmpCode, hb0', hb1', hdrop8, hns, ↓reduceIte,
            OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ofNat8_toNat]
          cases mtu with
          | none =>
            have hne : c.toNat ≠ 4 := fun e => Bool.false_ne_true (hc4_iff.mp e)
            simp [hne]
          | some v =>
            have heq : c.toNat = 4 := hc4_iff.mpr rfl
            rw [be32_eq] at hw4
            change ((byteAt out 4 * 256 + byteAt out 5) * 256 + byteAt out 6) * 256 + byteAt out 7 = v.toNat at hw4
            have hbe6 : be16 out 6 = v.toNat := by
              rw [be16_eq]; change byteAt out 6 * 256 + byteAt out 7 = v.toNat
              exact be16_of_be32_lt v.isLt hw4
            simp [heq, hbe6]
        · intro k' hk'
          simp only [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets] at hk'
          rw [be32_eq] at hw4
          simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          cases mtu with
          | none =>
            have hne : c.toNat ≠ 4 := fun e => Bool.false_ne_true (hc4_iff.mp e)
            dsimp only at hw4
            simp [hne] at hk'; rcases hk' with rfl | rfl | rfl | rfl <;> omega
          | some v =>
            have heq : c.toNat = 4 := hc4_iff.mpr rfl
            dsimp only at hw4
            have hvlt := v.isLt
            simp [heq] at hk'; rcases hk' with rfl | rfl <;> omega
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      set garr := Std.Array.make 4#usize (Wire.beBytes 4 gw.toNat) (by simp [Wire.length_beBytes])
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4Redirect (UScalar.mk c) garr }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc3⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4Redirect (UScalar.mk c) garr)
          .V4 5#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 5#u8 (UScalar.mk c) (Or.inr (Or.inl ⟨rfl, hc3⟩))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc3 : c.toNat ≤ 3 := (sent_code_v4 5#u8 (UScalar.mk c) hsc).2.2.1 rfl
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4Redirect (UScalar.mk c) garr) orig
            .V4 5#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 5 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hgw : be32 out 4 = gw.toNat := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 5#u8 (UScalar.mk c) 0#u16 [] (toWire orig) gw.toNat gw.isLt
          simpa only [garr, fieldsOf, u16_zero_val, uscalar_mk_val, array_make_val, List.nil_append,
            List.length_nil, Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', icmp4UnusedOctets], hq, hc3⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8, hgw]
  · unfold runEncode4; dsimp only
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec (Slice.from (toWire (orig.take 60)) (slice_take60_le' orig)))
    rw [hqv, bind_ok]
    cases qv with
    | false =>
      rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, _, _, _, _, hq, _⟩
      exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
        Bool.false_ne_true
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      simp only [↓reduceIte, bind_ok]
      change finishEncode4 _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4TimeExceeded (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc1⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4TimeExceeded (UScalar.mk c))
          .V4 11#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 11#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hc1⟩)))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc1 : c.toNat ≤ 1 := (sent_code_v4 11#u8 (UScalar.mk c) hsc).2.2.2.1 (Or.inl rfl)
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4TimeExceeded (UScalar.mk c)) orig
            .V4 11#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 11 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 = 0 := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 11#u8 (UScalar.mk c) 0#u16 [] (toWire orig) 0 (by norm_num)
          simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
            Nat.add_zero, List.append_assoc] using h
        have hq20 := hq.1; have hqhl := hq.2.2.2
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hq, hc1⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8] at herr <;> omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8]
        · intro k' hk'
          simp only [icmpType, icmpCode, hb0', hb1', icmp4UnusedOctets] at hk'
          rw [be32_eq] at hw4; simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          simp at hk'; rcases hk' with rfl | rfl | rfl | rfl <;> omega
  · unfold runEncode4; dsimp only
    set qslice := Slice.from (toWire (orig.take 60)) (slice_take60_le' orig)
    have htail :
        ((orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig) ∨
          (c.toNat = 0 ∧ ptr.toNat = 0 ∧ V4BadIhlReportable orig)) →
        finishEncode4 (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) orig ⦃ res =>
          (∀ b, res = some b → Icmp4Encodes (.parameterProblem c ptr orig) b) ∧
          ((∃ b, Icmp4Encodes (.parameterProblem c ptr orig) b) → ∃ b, res = some b) ⦄ := by
      intro hdata
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode4_err hw0, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, _, hc1⟩
        obtain ⟨buf1, hw1, _⟩ := write_zero_buffer_ok (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr))
          .V4 12#u8 (UScalar.mk c) 8#usize rfl
          (check_sent_code_v4_ok 12#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hc1⟩)))) rfl rfl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        simp [icmp.sent_length] at hsl; subst hsl
        have hc1 : c.toNat ≤ 1 := (sent_code_v4 12#u8 (UScalar.mk c) hsc).2.2.2.1 (Or.inr rfl)
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
          write_stream4_ok (.V4ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) orig
            .V4 12#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
        rw [finishEncode4_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (8#usize).val)) ++ orig = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
        have hb0' : byteAt out 0 = 12 := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen8 : out.length = 8 + orig.length := hlen
        have hdrop8 : out.drop 8 = orig := hdrop
        have hw4 : be32 out 4 = ptr.toNat * 2 ^ 24 := by
          rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
          have h := be32_fields 12#u8 (UScalar.mk c) 0#u16 [] (toWire orig) (ptr.toNat * 2 ^ 24)
            (by have := ptr.isLt; omega)
          simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
            Nat.add_zero, List.append_assoc] using h
        have h4 : byteAt out 4 = ptr.toNat ∧ byteAt out 5 = 0 ∧ byteAt out 6 = 0 ∧ byteAt out 7 = 0 := by
          rw [be32_eq] at hw4; simp only [Nat.reduceAdd] at hw4
          have := byteAt_lt out 4; have := byteAt_lt out 5; have := byteAt_lt out 6; have := byteAt_lt out 7
          have := ptr.isLt
          refine ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨fun err herr => ?_, ?_, hwc, ?_, hdata, hc1⟩
        · cases err <;> simp [Icmp4HasError, icmpType, icmpCode, hb0', hb1', icmp4MinLength, icmp4FixedLength,
            icmp4CodeZeroTypes, hcv, hdrop8, h4.1] at herr
          · omega
          · rcases hdata with ⟨hq20, _, _, hqhl⟩ | ⟨hc0, hp0, hbad⟩
            · split at herr <;> omega
            · simp [hc0, hp0, hbad.2.2.1] at herr; have := hbad.1; omega
        · unfold icmp4Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp4MinLength, show ¬ out.length < 8 by omega, hdrop8, h4.1]
        · intro k' hk'
          simp [icmpType, hb0', icmp4UnusedOctets] at hk'
          rcases hk' with rfl | rfl | rfl <;> simp [h4]
    obtain ⟨qv, hqv, hqvp⟩ := ok_of_spec (valid_v4_quote_spec qslice)
    rw [hqv, bind_ok]
    cases qv with
    | true =>
      have hq : orig.length ≥ 20 ∧ v4Version orig = 4 ∧ v4Ihl orig ≥ 5 ∧ orig.length ≥ v4HeaderLen orig := by
        have h1 := hqvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (valid_v4_quote_take60 orig).mp h1
      simp only [↓reduceIte, bind_ok]
      exact htail (Or.inl hq)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcp : c = 0 ∧ ptr = 0
      · obtain ⟨rfl, rfl⟩ := hcp
        simp only [and_self, ↓reduceIte]
        obtain ⟨rv, hrv, hrvp⟩ := ok_of_spec (icmp4_bad_ihl_reportable qslice)
        rw [hrv, bind_ok]
        cases rv with
        | true =>
          have hbad : V4BadIhlReportable orig := by
            have h1 := hrvp.mp rfl; rw [Slice.from_val, wire_toWire] at h1; exact (bad_ihl_take60 orig).mp h1
          simp only [↓reduceIte, bind_ok]
          exact htail (Or.inr ⟨rfl, rfl, hbad⟩)
        | false =>
          rw [ite_neg Bool.false_ne_true, bind_ok, WP.spec_ok]
          refine ⟨fun _ h => (by cases h), ?_⟩
          rintro ⟨m, _, _, _, _, hq | ⟨_, _, hbad⟩, _⟩
          · exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
              Bool.false_ne_true
          · exact absurd (hrvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (bad_ihl_take60 orig).mpr hbad))
              Bool.false_ne_true
      · simp only [hcp, ↓reduceIte, bind_ok, WP.spec_ok]
        refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, _, _, _, _, hq | ⟨hc0, hp0, _⟩, _⟩
        · exact absurd (hqvp.mpr (by rw [Slice.from_val, wire_toWire]; exact (valid_v4_quote_take60 orig).mpr hq))
            Bool.false_ne_true
        · exact absurd ⟨BitVec.eq_of_toNat_eq hc0, BitVec.eq_of_toNat_eq hp0⟩ hcp

theorem runEncode4_spec (x : Icmp4Message) :
    runEncode4 x ⦃ res =>
      (∀ b, res = some b → Icmp4Encodes x b) ∧
      ((∃ b, Icmp4Encodes x b) → ∃ b, res = some b) ⦄ := by
  cases x with
  | echoReply c id sq data => exact runEncode4_spec_echo false c id sq data
  | echo c id sq data => exact runEncode4_spec_echo true c id sq data
  | destinationUnreachable c mtu orig =>
    exact runEncode4_spec_error _ (Or.inl ⟨c, mtu, orig, rfl⟩)
  | redirect c gw orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inl ⟨c, gw, orig, rfl⟩))
  | timeExceeded c orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inr (Or.inl ⟨c, orig, rfl⟩)))
  | parameterProblem c ptr orig =>
    exact runEncode4_spec_error _ (Or.inr (Or.inr (Or.inr ⟨c, ptr, orig, rfl⟩)))
  | timestamp c id sq o r t =>
    exact runEncode4_spec_fixed _ (Or.inl ⟨c, id, sq, o, r, t, Or.inl rfl⟩)
  | timestampReply c id sq o r t =>
    exact runEncode4_spec_fixed _ (Or.inl ⟨c, id, sq, o, r, t, Or.inr rfl⟩)
  | informationRequest c id sq =>
    exact runEncode4_spec_fixed _ (Or.inr ⟨c, id, sq, Or.inl rfl⟩)
  | informationReply c id sq =>
    exact runEncode4_spec_fixed _ (Or.inr ⟨c, id, sq, Or.inr rfl⟩)
  | sourceQuench c orig =>
    unfold runEncode4; dsimp only
    simp only [bind_ok]
    obtain ⟨⟨r, o⟩, h1, h2⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V4SourceQuench }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode4_err h1, WP.spec_ok]
      exact ⟨fun _ h => (by cases h), fun ⟨_, _, _, _, _, _, hc⟩ => hc.elim⟩
    | Ok n =>
      obtain ⟨_, _, _, hkc, hsc, _⟩ := h2
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      exact ((sent_code_v4 4#u8 0#u8 hsc).1 rfl).elim
  | unknown t c body =>
    unfold runEncode4; dsimp only
    simp only [bind_ok]
    obtain ⟨⟨r, o⟩, h1, h2⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V4Unknown (UScalar.mk t) (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode4_err h1, WP.spec_ok]
      exact ⟨fun _ h => (by cases h), fun ⟨_, _, _, _, _, _, hc⟩ => hc.elim⟩
    | Ok n =>
      obtain ⟨_, _, _, _, _, _, hsl, _⟩ := h2
      simp [icmp.sent_length] at hsl


end IcmpEncoderInternal

end IcmpEncoder
