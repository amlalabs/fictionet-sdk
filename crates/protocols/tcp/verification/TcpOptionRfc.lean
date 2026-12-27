import FictionetProtoTcp
import CodecMeaning.Checksum
import CodecMeaning.Emit
import TcpProtoSpec.WireRoundTrip
import TcpSegmentRfc

/-! # One TCP option written, against the RFC spec

`option_emitter_rfc`: `TcpOption::emitter` of `crates/protocols/tcp/src/tcp.rs`,
for every option and every source of unknown data, either refuses (a
Window Scale shift above fourteen, a kind it has a variant for, data
outside the bytes given, more than forty octets, or a length the kind's
format does not allow, RFC 2018) or gives an emitter that writes, in one
call with room for it, the option's octets: kind and, for every kind but
End of Option List and No-Operation, length and data (RFC 9293 section
3.1). The spec's option parser reads them as that one option
(`TcpProtoSpec.parseOptions`), and for the kinds the spec encodes they are
its encoding (`WireRoundTrip.encodeOption`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

set_option autoImplicit false

namespace TcpOptionRfc

open TcpSegmentRfc (tb tb_cons ok_of_spec u16_to_be_bytes toNat_ofNat_u8 uscalar_mk_val)

/-- An emitter that writes `W` writes all of it in one call with room for
it, and says it is done. -/
theorem one_room {S : Type} {I : emit.Emit S} {e : S} {W : Wire.Bytes} (h : Writes I e W) :
    ∀ room : Slice U8, W.length ≤ room.length → ∃ (n : Usize) (e' : S) (room' : Slice U8),
      I.emit e room = ok ((n, true), e', room') ∧ room'.val = W ++ room.val.drop W.length := by
  intro room hroom
  obtain ⟨n, done, e', room', h1, h2, h3, h4, -⟩ := h 1 room
  have hn : n.val = W.length := by
    have : room.val.length = room.length := rfl
    omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', room', h1, ?_⟩
  rw [h3, hn, List.take_length]

/-- What an option's emitter writes in one call, through `OptionEncoder`. -/
def OneCall (e : tcp.OptionEncoder) (W : List U8) : Prop :=
  ∀ room : Slice U8, W.length ≤ room.length → ∃ (n : Usize) (e' : tcp.OptionEncoder) (room' : Slice U8),
    tcp.OptionEncoder.Insts.Fictionet_codecEmitEmit.emit e room = ok ((n, true), e', room') ∧
    room'.val = W ++ room.val.drop W.length

theorem one_single {N : Usize} (wrap : emit.PutArray N → tcp.OptionEncoder)
    (hw : ∀ (a : emit.PutArray N) (out : Slice U8), tcp.OptionEncoder.Insts.Fictionet_codecEmitEmit.emit (wrap a) out =
      (do let (p, e1, out1) ← emit.PutArray.Insts.Fictionet_codecEmitEmit.emit a out; ok (p, wrap e1, out1)))
    (arr : Std.Array U8 N) (e : emit.PutArray N) (he : emit.PutArray.new arr = ok e) :
    OneCall (wrap e) arr.val := by
  intro room hroom
  obtain ⟨n, e', room', h1, h2⟩ := one_room (putArray_writes arr e he) room hroom
  refine ⟨n, wrap e', room', ?_, h2⟩
  rw [hw]
  have h1' : emit.PutArray.Insts.Fictionet_codecEmitEmit.emit e room = ok ((n, true), e', room') := h1
  rw [h1']
  simp only [bind_ok]
  rfl

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l


theorem byte_ofNat (n : Nat) : UInt8.ofNat (Wire.byte n).val = UInt8.ofNat n := by
  apply UInt8.toNat.inj; simp [Wire.byte_val]

/-- A whole option alone: the spec's parser reads the option. -/
theorem parse_one (x : TcpProtoSpec.TcpOption) (hx : TcpProtoSpec.WireRoundTrip.OptionEncodable x) :
    TcpProtoSpec.parseOptions (TcpProtoSpec.WireRoundTrip.encodeOption x) = .ok [x] := by
  have h := TcpProtoSpec.WireRoundTrip.parseOptions_encodeOption x hx []
  rw [List.append_nil, TcpProtoSpec.parseOptions.eq_1] at h
  exact h

theorem mss_case (v : U16) (bytes : Slice U8) :
    tcp.TcpOption.emitter (.MaximumSegmentSize v) bytes ⦃ r => match r with
      | .Ok e => ∃ W : List U8, OneCall e W ∧
          tb W = TcpProtoSpec.WireRoundTrip.encodeOption (.mss (UInt16.ofNat v.val)) ∧
          TcpProtoSpec.parseOptions (tb W) = .ok [.mss (UInt16.ofNat v.val)]
      | .Err _ => False ⦄ := by
  unfold tcp.TcpOption.emitter
  simp only [lift, bind_ok]
  step as ⟨a1, ha1⟩
  step as ⟨b, hb⟩
  obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new (Array.make 4#usize [2#u8, 4#u8, a1, b] (by simp)) = ok pa :=
    ⟨_, rfl⟩
  rw [hpa]
  simp only [bind_ok, WP.spec_ok]
  have henc : tb [2#u8, 4#u8, a1, b] = TcpProtoSpec.WireRoundTrip.encodeOption (.mss (UInt16.ofNat v.val)) := by
    rw [ha1, hb]
    simp only [u16_to_be_bytes]
    simp [tb, TcpProtoSpec.WireRoundTrip.encodeOption, Wire.beBytes, byte_ofNat, TcpProtoSpec.kindMss]
  refine ⟨[2#u8, 4#u8, a1, b], one_single .MaximumSegmentSize (fun _ _ => rfl) _ pa hpa, henc, ?_⟩
  rw [henc]; exact parse_one _ trivial


theorem ws_case (c : U8) (bytes : Slice U8) :
    tcp.TcpOption.emitter (.WindowScale c) bytes ⦃ r => match r with
      | .Ok e => ∃ W : List U8, OneCall e W ∧ c.val ≤ TcpProtoSpec.maxShift ∧
          tb W = TcpProtoSpec.WireRoundTrip.encodeOption (.windowScale (UInt8.ofNat c.val)) ∧
          TcpProtoSpec.parseOptions (tb W) = .ok [.windowScale (UInt8.ofNat c.val)]
      | .Err _ => TcpProtoSpec.maxShift < c.val ⦄ := by
  unfold tcp.TcpOption.emitter
  by_cases h14 : 14 < c.val
  · have : c > 14#u8 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok, TcpProtoSpec.maxShift]
    exact h14
  · have : ¬ c > 14#u8 := by scalar_tac
    simp only [this, ↓reduceIte]
    obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new (Array.make 3#usize [3#u8, 3#u8, c] (by simp)) = ok pa :=
      ⟨_, rfl⟩
    rw [hpa]
    simp only [bind_ok, WP.spec_ok]
    have henc : tb [3#u8, 3#u8, c] =
        TcpProtoSpec.WireRoundTrip.encodeOption (.windowScale (UInt8.ofNat c.val)) := by
      simp [tb, TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.kindWindowScale]
    refine ⟨[3#u8, 3#u8, c], one_single .WindowScale (fun _ _ => rfl) _ pa hpa,
      by simp [TcpProtoSpec.maxShift]; omega, henc, ?_⟩
    rw [henc]; exact parse_one _ trivial

theorem ts_case (v e : U32) (bytes : Slice U8) :
    tcp.TcpOption.emitter (.Timestamp v e) bytes ⦃ r => match r with
      | .Ok en => ∃ W : List U8, OneCall en W ∧
          tb W = TcpProtoSpec.WireRoundTrip.encodeOption (.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)) ∧
          TcpProtoSpec.parseOptions (tb W) = .ok [.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)]
      | .Err _ => False ⦄ := by
  unfold tcp.TcpOption.emitter
  simp only [lift, bind_ok]
  step as ⟨v0, hv0⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  step as ⟨v3, hv3⟩
  step as ⟨e0, he0⟩
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new (Array.make 10#usize [8#u8, 10#u8, v0, v1, v2, v3, e0, e1, e2, e3]
      (by simp)) = ok pa := ⟨_, rfl⟩
  rw [hpa]
  simp only [bind_ok, WP.spec_ok]
  have henc : tb [8#u8, 10#u8, v0, v1, v2, v3, e0, e1, e2, e3] =
      TcpProtoSpec.WireRoundTrip.encodeOption (.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)) := by
    rw [hv0, hv1, hv2, hv3, he0, he1, he2, he3]
    simp only [u32_to_be_bytes]
    simp [tb, TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4, Wire.beBytes,
      byte_ofNat, TcpProtoSpec.kindTimestamps]
  refine ⟨[8#u8, 10#u8, v0, v1, v2, v3, e0, e1, e2, e3], one_single .Timestamp (fun _ _ => rfl) _ pa hpa, henc, ?_⟩
  rw [henc]; exact parse_one _ trivial


theorem other_case (k : U8) (d : parse.Span) (bytes : Slice U8) :
    tcp.TcpOption.emitter (.Other k d) bytes ⦃ r => match r with
      | .Ok e => ∃ W : List U8, OneCall e W ∧
          d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length ∧
          tb W = UInt8.ofNat k.val :: UInt8.ofNat (2 + (d.end.val - d.start.val)) ::
            tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val)) ∧
          TcpProtoSpec.parseOptions (tb W) =
            .ok [TcpProtoSpec.decodeOption (UInt8.ofNat k.val)
              (tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val)))]
      | .Err _ =>
          k.val ≤ 3 ∨ k.val = 8 ∨ ¬ (d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length) ∨
          40 < 2 + (d.end.val - d.start.val) ∨
          TcpProtoSpec.wrongLength (UInt8.ofNat k.val) (2 + (d.end.val - d.start.val)) = true ⦄ := by
  unfold tcp.TcpOption.emitter parse.Span.of
  simp only
  by_cases h3 : k.val ≤ 3
  · have : k ≤ 3#u8 := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact Or.inl h3
  have : ¬ k ≤ 3#u8 := by scalar_tac
  simp only [this, ↓reduceIte]
  by_cases h8 : k.val = 8
  · have : k = 8#u8 := UScalar.eq_of_val_eq (by simp [h8])
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact Or.inr (Or.inl (by simp))
  have : ¬ k = 8#u8 := fun e => h8 (by rw [e]; rfl)
  simp only [this, ↓reduceIte]
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  have hbv : bytes.val.length = bytes.length := rfl
  have hres : ∀ (e : tcp.Error),
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual tcp.OptionEncoder
        (core.convert.FromSame tcp.Error) (.Err e) = ok (.Err e) := by
    intro e
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  by_cases hin : d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length
  · have hc1 : d.start ≤ d.end := by scalar_tac
    have hc2 : d.end.val ≤ bytes.length := hin.2
    simp only [hc1, hc2, and_self, ↓reduceIte, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    generalize hD : (Slice.from (List.slice d.start.val d.end.val bytes.val) _ : Slice U8) = D
    have hDv : D.val = (bytes.val.drop d.start.val).take (d.end.val - d.start.val) := by
      rw [← hD]; simp [List.slice]
    have hDl : D.val.length = d.end.val - d.start.val := by rw [hDv]; simp; omega
    have spec := Usize.checked_add_bv_spec (Slice.len D) 2#usize
    by_cases hbig : 40 < 2 + (d.end.val - d.start.val)
    · cases hA : Usize.checked_add (Slice.len D) 2#usize with
      | none =>
        simp only [lift, bind_ok, hres, WP.spec_ok]
        exact Or.inr (Or.inr (Or.inr (Or.inl hbig)))
      | some m =>
        rw [hA] at spec
        simp only at spec
        have hm : m > tcp.MAX_OPTIONS := by simp [tcp.MAX_OPTIONS]; scalar_tac
        simp only [lift, bind_ok, hm, ↓reduceIte, WP.spec_ok]
        exact Or.inr (Or.inr (Or.inr (Or.inl hbig)))
    · cases hA : Usize.checked_add (Slice.len D) 2#usize with
      | none => rw [hA] at spec; simp at spec; scalar_tac
      | some m =>
        rw [hA] at spec
        simp only at spec
        have hmv : m.val = 2 + (d.end.val - d.start.val) := by scalar_tac
        have hm : ¬ m > tcp.MAX_OPTIONS := by simp [tcp.MAX_OPTIONS]; scalar_tac
        simp only [lift, bind_ok, hm, ↓reduceIte]
        step with TcpSegmentRfc.wrong_length_spec as ⟨b, hb⟩
        rw [hmv] at hb
        cases b with
        | true =>
          simp only [↓reduceIte, WP.spec_ok]
          exact Or.inr (Or.inr (Or.inr (Or.inr hb.symm)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new
              (Array.make 2#usize [k, UScalar.cast UScalarTy.U8 m] (by simp)) = ok pa := ⟨_, rfl⟩
          rw [hpa, bind_ok, putBytes_new, bind_ok]
          obtain ⟨sq, hsq⟩ : ∃ sq, parse.Seq.new pa (⟨D⟩ : emit.PutBytes) = ok sq := ⟨_, rfl⟩
          rw [hsq, bind_ok, WP.spec_ok]
          have hw := seq_writes _ _ (putArray_writes _ pa hpa) (putBytes_writes D ⟨D⟩ rfl) sq hsq
          have hcast : (UScalar.cast UScalarTy.U8 m).val = 2 + (d.end.val - d.start.val) := by
            simp [UScalar.cast_val_eq]; omega
          have htbW : tb ([k, UScalar.cast UScalarTy.U8 m] ++ D.val) =
              UInt8.ofNat k.val :: UInt8.ofNat (2 + (d.end.val - d.start.val)) ::
                tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val)) := by
            simp only [tb, List.cons_append, List.nil_append, List.map_cons, hcast, hDv]
          refine ⟨[k, UScalar.cast UScalarTy.U8 m] ++ D.val, ?_, hin.1, htbW, ?_⟩
          · intro room hroom
            obtain ⟨n, e', room', h1, h2⟩ := one_room hw room (by simpa using hroom)
            refine ⟨n, .Other e', room', ?_, by simpa using h2⟩
            have h1' : parse.Seq.Insts.Fictionet_codecEmitEmit.emit
                (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize)
                emit.PutBytes.Insts.Fictionet_codecEmitEmit sq room = ok ((n, true), e', room') := h1
            simp only [tcp.OptionEncoder.Insts.Fictionet_codecEmitEmit.emit, h1', bind_ok]
            rfl
          · rw [htbW]
            have hk0 : UInt8.ofNat k.val ≠ TcpProtoSpec.kindEol := by
              rw [Ne, TcpSegmentRfc.ofNat_eq_iff]; simp [TcpProtoSpec.kindEol]; omega
            have hk1 : UInt8.ofNat k.val ≠ TcpProtoSpec.kindNop := by
              rw [Ne, TcpSegmentRfc.ofNat_eq_iff]; simp [TcpProtoSpec.kindNop]; omega
            have hlenD : (tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val))).length =
                d.end.val - d.start.val := by rw [← hDv, TcpSegmentRfc.tb_length, hDl]
            have h := TcpProtoSpec.WireRoundTrip.parseOptions_kld (UInt8.ofNat k.val)
              (tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val))) [] hk0 hk1
              (by rw [hlenD]; omega) (by rw [hlenD]; exact hb.symm)
            rw [hlenD, List.append_nil, TcpProtoSpec.parseOptions.eq_1] at h
            exact h
  · have : ¬ (d.start ≤ d.end ∧ d.end ≤ Slice.len bytes) := by
      intro h; apply hin; constructor <;> scalar_tac
    have hno : ¬ (d.start ≤ d.end ∧ d.end.val ≤ bytes.length) := by
      intro h; apply hin; exact ⟨by scalar_tac, h.2⟩
    simp only [hno, ↓reduceIte, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [hres]
    simp only [WP.spec_ok]
    exact Or.inr (Or.inr (Or.inl hin))

theorem emitter_rfc_internal (o : tcp.TcpOption) (bytes : Slice U8) :
    ∃ r, tcp.TcpOption.emitter o bytes = ok r ∧
      match r with
      | .Ok e => ∃ W : List U8, OneCall e W ∧
          (match o with
          | .End => tb W = [TcpProtoSpec.kindEol] ∧ TcpProtoSpec.parseOptions (tb W) = .ok []
          | .Nop => tb W = [TcpProtoSpec.kindNop] ∧ TcpProtoSpec.parseOptions (tb W) = .ok []
          | .MaximumSegmentSize v =>
              tb W = TcpProtoSpec.WireRoundTrip.encodeOption (.mss (UInt16.ofNat v.val)) ∧
              TcpProtoSpec.parseOptions (tb W) = .ok [.mss (UInt16.ofNat v.val)]
          | .WindowScale c =>
              c.val ≤ TcpProtoSpec.maxShift ∧
              tb W = TcpProtoSpec.WireRoundTrip.encodeOption (.windowScale (UInt8.ofNat c.val)) ∧
              TcpProtoSpec.parseOptions (tb W) = .ok [.windowScale (UInt8.ofNat c.val)]
          | .Timestamp v e =>
              tb W = TcpProtoSpec.WireRoundTrip.encodeOption
                (.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)) ∧
              TcpProtoSpec.parseOptions (tb W) = .ok [.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)]
          | .Other k d =>
              d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length ∧
              tb W = UInt8.ofNat k.val :: UInt8.ofNat (2 + (d.end.val - d.start.val)) ::
                tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val)) ∧
              TcpProtoSpec.parseOptions (tb W) =
                .ok [TcpProtoSpec.decodeOption (UInt8.ofNat k.val)
                  (tb ((bytes.val.drop d.start.val).take (d.end.val - d.start.val)))])
      | .Err _ =>
          match o with
          | .WindowScale c => TcpProtoSpec.maxShift < c.val
          | .Other k d =>
              k.val ≤ 3 ∨ k.val = 8 ∨ ¬ (d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length) ∨
              40 < 2 + (d.end.val - d.start.val) ∨
              TcpProtoSpec.wrongLength (UInt8.ofNat k.val) (2 + (d.end.val - d.start.val)) = true
          | _ => False := by
  unfold tcp.TcpOption.emitter
  have hnew : ∀ {N : Usize} (arr : Std.Array U8 N), ∃ pa, emit.PutArray.new arr = ok pa := fun arr => ⟨_, rfl⟩
  cases o with
  | End =>
    obtain ⟨pa, hpa⟩ := hnew (Array.make 1#usize [0#u8] (by simp))
    refine ⟨.Ok (.Single pa), by simp only [hpa, bind_ok], [0#u8], one_single .Single (fun a out => rfl) _ pa hpa, ?_⟩
    simp [tb, TcpProtoSpec.kindEol, TcpProtoSpec.parseOptions]
  | Nop =>
    obtain ⟨pa, hpa⟩ := hnew (Array.make 1#usize [1#u8] (by simp))
    refine ⟨.Ok (.Single pa), by simp only [hpa, bind_ok], [1#u8], one_single .Single (fun a out => rfl) _ pa hpa, ?_⟩
    simp [tb, TcpProtoSpec.kindNop, TcpProtoSpec.kindEol, TcpProtoSpec.parseOptions]
  | MaximumSegmentSize v =>
    obtain ⟨r, hr, hq⟩ := ok_of_spec (mss_case v bytes)
    unfold tcp.TcpOption.emitter at hr
    refine ⟨r, hr, ?_⟩
    cases r with
    | Ok e => exact hq
    | Err _ => exact hq.elim
  | WindowScale c =>
    obtain ⟨r, hr, hq⟩ := ok_of_spec (ws_case c bytes)
    unfold tcp.TcpOption.emitter at hr
    exact ⟨r, hr, by cases r <;> exact hq⟩
  | Timestamp v e =>
    obtain ⟨r, hr, hq⟩ := ok_of_spec (ts_case v e bytes)
    unfold tcp.TcpOption.emitter at hr
    refine ⟨r, hr, ?_⟩
    cases r with
    | Ok en => exact hq
    | Err _ => exact hq.elim
  | Other k d =>
    obtain ⟨r, hr, hq⟩ := ok_of_spec (other_case k d bytes)
    unfold tcp.TcpOption.emitter parse.Span.of at hr
    exact ⟨r, hr, by cases r <;> exact hq⟩

theorem option_emitter_rfc (o : tcp.TcpOption) (bytes : Slice U8) :
    ∃ r, tcp.TcpOption.emitter o bytes = ok r ∧
      match r with
      | .Ok e => ∃ W : List U8, (∀ room : Slice U8, W.length ≤ room.length →
          ∃ (n : Usize) (e' : tcp.OptionEncoder) (room' : Slice U8),
            tcp.OptionEncoder.Insts.Fictionet_codecEmitEmit.emit e room = ok ((n, true), e', room') ∧
            room'.val = W ++ room.val.drop W.length) ∧
          (match o with
          | .End => ⟪W⟫ = [TcpProtoSpec.kindEol] ∧ TcpProtoSpec.parseOptions (⟪W⟫) = .ok []
          | .Nop => ⟪W⟫ = [TcpProtoSpec.kindNop] ∧ TcpProtoSpec.parseOptions (⟪W⟫) = .ok []
          | .MaximumSegmentSize v =>
              ⟪W⟫ = TcpProtoSpec.WireRoundTrip.encodeOption (.mss (UInt16.ofNat v.val)) ∧
              TcpProtoSpec.parseOptions (⟪W⟫) = .ok [.mss (UInt16.ofNat v.val)]
          | .WindowScale c =>
              c.val ≤ TcpProtoSpec.maxShift ∧
              ⟪W⟫ = TcpProtoSpec.WireRoundTrip.encodeOption (.windowScale (UInt8.ofNat c.val)) ∧
              TcpProtoSpec.parseOptions (⟪W⟫) = .ok [.windowScale (UInt8.ofNat c.val)]
          | .Timestamp v e =>
              ⟪W⟫ = TcpProtoSpec.WireRoundTrip.encodeOption
                (.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)) ∧
              TcpProtoSpec.parseOptions (⟪W⟫) = .ok [.timestamps (UInt32.ofNat v.val) (UInt32.ofNat e.val)]
          | .Other k d =>
              d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length ∧
              ⟪W⟫ = UInt8.ofNat k.val :: UInt8.ofNat (2 + (d.end.val - d.start.val)) ::
                ⟪((bytes.val.drop d.start.val).take (d.end.val - d.start.val))⟫ ∧
              TcpProtoSpec.parseOptions (⟪W⟫) =
                .ok [TcpProtoSpec.decodeOption (UInt8.ofNat k.val)
                  (⟪((bytes.val.drop d.start.val).take (d.end.val - d.start.val))⟫)])
      | .Err _ =>
          match o with
          | .WindowScale c => TcpProtoSpec.maxShift < c.val
          | .Other k d =>
              k.val ≤ 3 ∨ k.val = 8 ∨ ¬ (d.start.val ≤ d.end.val ∧ d.end.val ≤ bytes.length) ∨
              40 < 2 + (d.end.val - d.start.val) ∨
              TcpProtoSpec.wrongLength (UInt8.ofNat k.val) (2 + (d.end.val - d.start.val)) = true
          | _ => False := by
  exact emitter_rfc_internal o bytes

end TcpOptionRfc
