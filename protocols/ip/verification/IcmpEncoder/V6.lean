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

def finishEncode6 (s d : BitVec 128) (msg : icmp.Message) (body : FictionetSpec.Ip.Bytes) :
    Result (Option FictionetSpec.Ip.Bytes) := do
  let (r, buf) ← icmp.write { checksum := 0#u16, message := msg }
    (Array.to_slice (Std.Array.repeat 20#usize 0#u8))
  match r with
  | .Err _ => ok none
  | .Ok n => do
    let cs ← (do
      let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
        (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1)
    let buf' ← icmp.put16 buf 2#usize cs
    ok (some ((wire (buf'.val.take n.val)) ++ body))

theorem finishEncode6_err {s d : BitVec 128} {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {e : icmp.Error} {buf : Slice U8}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Err e, buf)) :
    finishEncode6 s d msg body = ok none := by
  unfold finishEncode6
  exact bind_eq_of hw rfl

theorem finishEncode6_ok {s d : BitVec 128} {msg : icmp.Message} {body : FictionetSpec.Ip.Bytes}
    {n : Usize} {buf buf' : Slice U8} {cs : U16}
    (hw : icmp.write { checksum := 0#u16, message := msg }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)) = ok (.Ok n, buf))
    (hcs : (do
      let st ← icmp.pseudo6 (UScalar.mk s) (UScalar.mk d)
        (UScalar.mk (BitVec.ofNat 32 (n.val + body.length)))
      let st1 ← (buf.val.take n.val ++ toWire body).foldlM
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.byte st
      fictionet_codec.checksum.Internet.value st1) = ok cs)
    (hput : icmp.put16 buf 2#usize cs = ok buf') :
    finishEncode6 s d msg body = ok (some ((wire (buf'.val.take n.val)) ++ body)) := by
  unfold finishEncode6
  exact bind_eq_of hw (bind_eq_of hcs (bind_eq_of hput rfl))


def runEncode6 (s d : BitVec 128) (x : Icmp6Message) : Result (Option FictionetSpec.Ip.Bytes) := do
  let prepared : Option (icmp.Message × FictionetSpec.Ip.Bytes) :=
    match x with
    | .destinationUnreachable c inv => some (.V6DestinationUnreachable (UScalar.mk c), inv)
    | .packetTooBig mtu inv => some (.V6PacketTooBig (UScalar.mk mtu), inv)
    | .timeExceeded c inv => some (.V6TimeExceeded (UScalar.mk c), inv)
    | .parameterProblem c ptr inv => some (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr), inv)
    | .echoRequest c id sq data =>
      if c = 0 then some (.V6EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .echoReply c id sq data =>
      if c = 0 then some (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }, data)
      else none
    | .otherError t c body =>
      if t.toNat < 128 then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
    | .otherInformational t c body =>
      if 128 ≤ t.toNat then some (.V6Unknown (UScalar.mk t) (UScalar.mk c), body)
      else none
  match prepared with
  | none => ok none
  | some (msg, body) => finishEncode6 s d msg body

theorem runEncode6_spec_known (s d : BitVec 128) (x : Icmp6Message)
    (hk : (∃ c inv, x = .destinationUnreachable c inv) ∨
      (∃ mtu inv, x = .packetTooBig mtu inv) ∨
      (∃ c inv, x = .timeExceeded c inv) ∨
      (∃ c ptr inv, x = .parameterProblem c ptr inv)) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  rcases hk with ⟨c, inv, rfl⟩ | ⟨mtu, inv, rfl⟩ | ⟨c, inv, rfl⟩ | ⟨c, ptr, inv, rfl⟩
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6DestinationUnreachable (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, hc1, _, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 1 := icmp6Meaning_type_1 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Option.some.injEq, Icmp6Message.destinationUnreachable.injEq] at hmean
      have hc6 : c.toNat ≤ 6 := by
        have := hc1 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6DestinationUnreachable (UScalar.mk c))
        .V6 1#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 1#u8 (UScalar.mk c) (Or.inl ⟨rfl, hc6⟩)) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc6 : c.toNat ≤ 6 := (sent_code_v6 1#u8 (UScalar.mk c) hsc).1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6DestinationUnreachable (UScalar.mk c)) inv
          .V6 1#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 1 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = 0 := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 1#u8 (UScalar.mk c) 0#u16 [] (toWire inv) 0 (by norm_num)
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hw4], by simp [icmpType, hb0'],
        by simp [icmpType, icmpCode, hb0', hb1', hc6], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8]
  · unfold runEncode6; dsimp only
    obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
      write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6PacketTooBig (UScalar.mk mtu)) inv
        .V6 2#u8 0#u8 8#usize rfl (check_sent_code_v6_ok 2#u8 0#u8 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rfl rfl (by scalar_tac)
    rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
    refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
    generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
    have hb0' : byteAt out 0 = 2 := hb0
    have hb1' : byteAt out 1 = 0 := hb1
    have hlen8 : out.length = 8 + inv.length := hlen
    have hdrop8 : out.drop 8 = inv := hdrop
    have hw4 : be32 out 4 = mtu.toNat := by
      rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
      have h := be32_fields 2#u8 0#u8 0#u16 [] (toWire inv) mtu.toNat mtu.isLt
      simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
        Nat.add_zero, List.append_assoc] using h
    refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1'],
      by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
    · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
    · unfold icmp6Meaning
      simp [icmpType, hb0', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hw4]
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6TimeExceeded (UScalar.mk c) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, _, hc3, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 3 := icmp6Meaning_type_3 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.timeExceeded.injEq] at hmean
      have hc1' : c.toNat ≤ 1 := by
        have := hc3 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6TimeExceeded (UScalar.mk c))
        .V6 3#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 3#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inl ⟨rfl, hc1'⟩)))) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc1 : c.toNat ≤ 1 := (sent_code_v6 3#u8 (UScalar.mk c) hsc).2.2.1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6TimeExceeded (UScalar.mk c)) inv
          .V6 3#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 3 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = 0 := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 3#u8 (UScalar.mk c) 0#u16 [] (toWire inv) 0 (by norm_num)
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hw4], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1', hc1], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8]
  · unfold runEncode6; dsimp only
    obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
      { checksum := 0#u16, message := .V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr) }
      (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
    cases r with
    | Err _ =>
      rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _, _, _, _, _, hc4⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 4 := icmp6Meaning_type_4 hmean
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.parameterProblem.injEq] at hmean
      have hc3' : c.toNat ≤ 3 := by
        have := hc4 ht; have hlt256 : icmpCode m < 256 := byteAt_lt m 1
        rw [← hmean.1]; simp [Nat.mod_eq_of_lt hlt256]; omega
      obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr))
        .V6 4#u8 (UScalar.mk c) 8#usize rfl
        (check_sent_code_v6_ok 4#u8 (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hc3'⟩))))) rfl rfl (by scalar_tac)
      rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
    | Ok n =>
      obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
      simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
      simp [icmp.sent_length] at hsl; subst hsl
      have hc3 : c.toNat ≤ 3 := (sent_code_v6 4#u8 (UScalar.mk c) hsc).2.2.2.1 rfl
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6ParameterProblem (UScalar.mk c) (UScalar.mk ptr)) inv
          .V6 4#u8 (UScalar.mk c) 8#usize rfl hsc hmtu rfl (by scalar_tac)
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ inv = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 4 := hb0
      have hb1' : byteAt out 1 = c.toNat := hb1
      have hlen8 : out.length = 8 + inv.length := hlen
      have hdrop8 : out.drop 8 = inv := hdrop
      have hw4 : be32 out 4 = ptr.toNat := by
        rw [be32_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be32_fields 4#u8 (UScalar.mk c) 0#u16 [] (toWire inv) ptr.toNat ptr.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, icmpCode, hb0', hb1', hc3]⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hw4]

theorem runEncode6_spec_rest (s d : BitVec 128) (x : Icmp6Message)
    (hr : (∃ c id sq data, x = .echoRequest c id sq data ∨ x = .echoReply c id sq data) ∨
      (∃ t c body, x = .otherError t c body ∨ x = .otherInformational t c body)) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  rcases hr with ⟨c, id, sq, data, rfl | rfl⟩ | ⟨t, c, body, rfl | rfl⟩
  · unfold runEncode6; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d)
          (.V6EchoRequest { identifier := UScalar.mk id, sequence := UScalar.mk sq }) data
          .V6 128#u8 0#u8 8#usize rfl
          (check_sent_code_v6_ok 128#u8 0#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 128 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 128#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 128#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hid, hsq]
    · rw [ite_neg hc0, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 128 := icmp6Meaning_type_128 hmean
      have hcode0 := icmp6_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (Or.inl rfl)
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.echoRequest.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode6; dsimp only
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, hbe⟩ :=
        write_stream6_ok (UScalar.mk s) (UScalar.mk d)
          (.V6EchoReply { identifier := UScalar.mk id, sequence := UScalar.mk sq }) data
          .V6 129#u8 0#u8 8#usize rfl
          (check_sent_code_v6_ok 129#u8 0#u8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))))))
          rfl rfl (by scalar_tac)
      rw [ite_pos rfl]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
      generalize (wire (buf'.val.take (8#usize).val)) ++ data = out at hlen hwc hcv hdrop hb0 hb1 hbe ⊢
      have hb0' : byteAt out 0 = 129 := hb0
      have hb1' : byteAt out 1 = 0 := hb1
      have hlen8 : out.length = 8 + data.length := hlen
      have hdrop8 : out.drop 8 = data := hdrop
      have hid : be16 out 4 = id.toNat := by
        rw [be16_of_byteAt_eq _ _ 4 hbe (by omega)]
        have h := be16_fields 129#u8 0#u8 0#u16 [] (Wire.beBytes 2 sq.toNat ++ toWire data) id.toNat id.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, List.nil_append, List.length_nil,
          Nat.add_zero, List.append_assoc] using h
      have hsq : be16 out 6 = sq.toNat := by
        rw [be16_of_byteAt_eq _ _ 6 hbe (by omega)]
        have h := be16_fields 129#u8 0#u8 0#u16 (Wire.beBytes 2 id.toNat) (toWire data) sq.toNat sq.isLt
        simpa only [fieldsOf, u16_zero_val, uscalar_mk_val, Wire.length_beBytes, Nat.reduceAdd,
          List.append_assoc] using h
      refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0'], by simp [icmpType, hb0'],
        by simp [icmpType, hb0'], by simp [icmpType, hb0'], by simp [icmpType, hb0']⟩
      · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hcv] at herr; omega
      · unfold icmp6Meaning
        simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, show ¬ out.length < 8 by omega, hdrop8, hid, hsq]
    · rw [ite_neg hc0, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      have ht : icmpType m = 129 := icmp6Meaning_type_129 hmean
      have hcode0 := icmp6_meaning_code0 hnoerr (by rw [← ht]; exact hnotshort) ht (Or.inr rfl)
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      simp only [ht, ↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Icmp6Message.echoReply.injEq] at hmean
      exact absurd (by rw [← hmean.1, hcode0]; rfl) hc0
  · unfold runEncode6; dsimp only
    by_cases htlt : t.toNat < 128
    · rw [ite_pos htlt]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V6Unknown (UScalar.mk t) (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _⟩
        have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
        unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        have hunk : icmp6IsKnown (icmpType m) = false ∧ BitVec.ofNat 8 (icmpType m) = t := by
          split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · exact ⟨by simp [icmp6IsKnown, h1, h2, h3, h4, h128, h129],
              (Icmp6Message.otherError.inj (Option.some.inj hmean)).1⟩
          · cases hmean
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have ht_eq : t.toNat = icmpType m := by
          rw [← hunk.2]; simp [Nat.mod_eq_of_lt hlt256]
        have htk : icmp6IsKnown t.toNat = false := by rw [ht_eq]; exact hunk.1
        have hsl : icmp.sent_length (.V6Unknown (UScalar.mk t) (UScalar.mk c)) = ok (.Ok 4#usize) := by
          obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
          have hL4 : L = 4#usize := by
            apply UScalar.eq_of_val_eq
            rw [hLp]; unfold IcmpHeaderRfc.hlen6
            simp only [icmp6IsKnown, decide_eq_false_iff_not, not_or] at htk
            have hv : (UScalar.mk t : U8).val = t.toNat := rfl
            rw [hv]
            simp [htk]
          unfold icmp.sent_length; dsimp only; rw [hL, hL4]; simp
        obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6Unknown (UScalar.mk t) (UScalar.mk c))
          .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl
          (check_sent_code_v6_ok (UScalar.mk t) (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htk))))))
          rfl hsl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
        have hne : t.toNat ≠ 1 ∧ t.toNat ≠ 2 ∧ t.toNat ≠ 3 ∧ t.toNat ≠ 4 ∧
            t.toNat ≠ 128 ∧ t.toNat ≠ 129 := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · rename_i h4; rw [h4] at hLp
            unfold IcmpHeaderRfc.hlen6 at hLp
            have h4v : (4#usize : Usize).val = 4 := rfl
            rw [h4v] at hLp
            split_ifs at hLp with hk
            · omega
            · simp only [not_or] at hk; exact hk
          · cases ok_inj hsl
        have hn4 : n = 4#usize := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · exact (core.result.Result.Ok.inj (ok_inj hsl)).symm
          · cases ok_inj hsl
        subst hn4
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, _⟩ :=
          write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6Unknown (UScalar.mk t) (UScalar.mk c)) body
            .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl hsc hmtu hsl (by scalar_tac)
        rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (4#usize).val)) ++ body = out at hlen hwc hcv hdrop hb0 hb1 ⊢
        have hb0' : byteAt out 0 = t.toNat := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen4 : out.length = 4 + body.length := hlen
        have hdrop4 : out.drop 4 = body := hdrop
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne],
          by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne]⟩
        · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, hcv] at herr; omega
        · unfold icmp6Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, show ¬ out.length < 4 by omega, htlt, hdrop4]
    · rw [ite_neg htlt, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · have heq := (Icmp6Message.otherError.inj (Option.some.inj hmean)).1
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have : t.toNat = icmpType m := by rw [← heq]; simp [Nat.mod_eq_of_lt hlt256]
        omega
      · cases hmean
  · unfold runEncode6; dsimp only
    by_cases htge : 128 ≤ t.toNat
    · rw [ite_pos htge]
      change finishEncode6 _ _ _ _ ⦃ _ ⦄
      obtain ⟨⟨r, buf0⟩, hw0, hwp0⟩ := ok_of_spec (write_ok_cases
        { checksum := 0#u16, message := .V6Unknown (UScalar.mk t) (UScalar.mk c) }
        (Array.to_slice (Std.Array.repeat 20#usize 0#u8)))
      cases r with
      | Err _ =>
        rw [finishEncode6_err hw0, WP.spec_ok]; refine ⟨fun _ h => (by cases h), ?_⟩
        rintro ⟨m, hnoerr, hmean, _⟩
        have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
        unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
        have hunk : icmp6IsKnown (icmpType m) = false ∧ BitVec.ofNat 8 (icmpType m) = t := by
          split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · cases hmean
          · exact ⟨by simp [icmp6IsKnown, h1, h2, h3, h4, h128, h129],
              (Icmp6Message.otherInformational.inj (Option.some.inj hmean)).1⟩
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have ht_eq : t.toNat = icmpType m := by
          rw [← hunk.2]; simp [Nat.mod_eq_of_lt hlt256]
        have htk : icmp6IsKnown t.toNat = false := by rw [ht_eq]; exact hunk.1
        have hsl : icmp.sent_length (.V6Unknown (UScalar.mk t) (UScalar.mk c)) = ok (.Ok 4#usize) := by
          obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
          have hL4 : L = 4#usize := by
            apply UScalar.eq_of_val_eq
            rw [hLp]; unfold IcmpHeaderRfc.hlen6
            simp only [icmp6IsKnown, decide_eq_false_iff_not, not_or] at htk
            have hv : (UScalar.mk t : U8).val = t.toNat := rfl
            rw [hv]
            simp [htk]
          unfold icmp.sent_length; dsimp only; rw [hL, hL4]; simp
        obtain ⟨_, hw1, _⟩ := write_zero_buffer_ok (.V6Unknown (UScalar.mk t) (UScalar.mk c))
          .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl
          (check_sent_code_v6_ok (UScalar.mk t) (UScalar.mk c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htk))))))
          rfl hsl (by scalar_tac)
        rw [hw1] at hw0; cases (Prod.mk.inj (ok_inj hw0)).1
      | Ok n =>
        obtain ⟨fam, k, c', hkc, hsc, hmtu, hsl, _, _, _, _⟩ := hwp0
        simp [icmp.kind_and_code] at hkc; obtain ⟨rfl, rfl, rfl⟩ := hkc
        obtain ⟨L, hL, hLp⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (UScalar.mk t))
        have hne : t.toNat ≠ 1 ∧ t.toNat ≠ 2 ∧ t.toNat ≠ 3 ∧ t.toNat ≠ 4 ∧
            t.toNat ≠ 128 ∧ t.toNat ≠ 129 := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · rename_i h4; rw [h4] at hLp
            unfold IcmpHeaderRfc.hlen6 at hLp
            have h4v : (4#usize : Usize).val = 4 := rfl
            rw [h4v] at hLp
            split_ifs at hLp with hk
            · omega
            · simp only [not_or] at hk; exact hk
          · cases ok_inj hsl
        have hn4 : n = 4#usize := by
          unfold icmp.sent_length at hsl; dsimp only at hsl; rw [hL, bind_ok] at hsl
          split at hsl
          · exact (core.result.Result.Ok.inj (ok_inj hsl)).symm
          · cases ok_inj hsl
        subst hn4
        obtain ⟨buf, cs, buf', hw, hcs, hput, hlen, hwc, hcv, hdrop, hb0, hb1, _⟩ :=
          write_stream6_ok (UScalar.mk s) (UScalar.mk d) (.V6Unknown (UScalar.mk t) (UScalar.mk c)) body
            .V6 (UScalar.mk t) (UScalar.mk c) 4#usize rfl hsc hmtu hsl (by scalar_tac)
        rw [finishEncode6_ok hw hcs hput, WP.spec_ok]
        refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩; cases hb
        generalize (wire (buf'.val.take (4#usize).val)) ++ body = out at hlen hwc hcv hdrop hb0 hb1 ⊢
        have hb0' : byteAt out 0 = t.toNat := hb0
        have hb1' : byteAt out 1 = c.toNat := hb1
        have hlen4 : out.length = 4 + body.length := hlen
        have hdrop4 : out.drop 4 = body := hdrop
        refine ⟨fun err herr => ?_, ?_, hwc, by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne],
          by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne], by simp [icmpType, hb0', hne]⟩
        · cases err <;> simp [Icmp6HasError, icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, hcv] at herr; omega
        · unfold icmp6Meaning
          simp [icmpType, icmpCode, hb0', hb1', icmp6IsKnown, hne, show ¬ out.length < 4 by omega,
            show ¬ t.toNat < 128 by omega, hdrop4]
    · rw [ite_neg htge, WP.spec_ok]
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro ⟨m, hnoerr, hmean, _⟩
      have hnotshort : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hnoerr .truncated
      unfold icmp6Meaning at hmean; simp only [hnotshort, ↓reduceIte] at hmean
      split_ifs at hmean with h1 h2 h3 h4 h128 h129 hlt
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · cases hmean
      · have heq := (Icmp6Message.otherInformational.inj (Option.some.inj hmean)).1
        have hlt256 : icmpType m < 256 := byteAt_lt m 0
        have : t.toNat = icmpType m := by rw [← heq]; simp [Nat.mod_eq_of_lt hlt256]
        omega

theorem runEncode6_spec (s d : BitVec 128) (x : Icmp6Message) :
    runEncode6 s d x ⦃ res =>
      (∀ b, res = some b → Icmp6Encodes s d x b) ∧
      ((∃ b, Icmp6Encodes s d x b) → ∃ b, res = some b) ⦄ := by
  cases x with
  | destinationUnreachable c inv => exact runEncode6_spec_known s d _ (Or.inl ⟨c, inv, rfl⟩)
  | packetTooBig mtu inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inl ⟨mtu, inv, rfl⟩))
  | timeExceeded c inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inr (Or.inl ⟨c, inv, rfl⟩)))
  | parameterProblem c ptr inv => exact runEncode6_spec_known s d _ (Or.inr (Or.inr (Or.inr ⟨c, ptr, inv, rfl⟩)))
  | echoRequest c id sq data => exact runEncode6_spec_rest s d _ (Or.inl ⟨c, id, sq, data, Or.inl rfl⟩)
  | echoReply c id sq data => exact runEncode6_spec_rest s d _ (Or.inl ⟨c, id, sq, data, Or.inr rfl⟩)
  | otherError t c body => exact runEncode6_spec_rest s d _ (Or.inr ⟨t, c, body, Or.inl rfl⟩)
  | otherInformational t c body => exact runEncode6_spec_rest s d _ (Or.inr ⟨t, c, body, Or.inr rfl⟩)


end IcmpEncoderInternal

end IcmpEncoder
