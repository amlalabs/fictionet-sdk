import QuicProofs.Lemmas.CodecRfc
import FictionetProtoQuicPz

/-! # Reading QUIC frames: the steps

What each translated frame-body reader of `src/quic.rs` passes over: the
octets `c` it takes from a reader's part (`Took r r' c`), and what the
QUIC RFC spec says those octets encode. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts

namespace QuicFrameFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- `r'` is `r` after taking the octets `c` from the front of its part. -/
def Took (r r' : quic.wire.Reader) (c : List U8) : Prop :=
  r'.bytes = r.bytes ∧ r'.end = r.end ∧ r'.at.val = r.at.val + c.length ∧
    r'.at.val ≤ r.end.val ∧ window r = c ++ window r'

theorem took_ok {r r' : quic.wire.Reader} {c : List U8} (h : Ok' r) (t : Took r r' c) :
    Ok' r' := by
  obtain ⟨hb, he, ha, hle, -⟩ := t
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [he]; exact hle, by rw [he, hb]; exact h2⟩

theorem took_trans {r r1 r2 : quic.wire.Reader} {c1 c2 : List U8} (t1 : Took r r1 c1)
    (t2 : Took r1 r2 c2) : Took r r2 (c1 ++ c2) := by
  obtain ⟨hb1, he1, ha1, hle1, hw1⟩ := t1
  obtain ⟨hb2, he2, ha2, hle2, hw2⟩ := t2
  refine ⟨hb2.trans hb1, he2.trans he1, ?_, ?_, ?_⟩
  · rw [ha2, ha1, List.length_append]; omega
  · rw [← he1]; exact hle2
  · rw [hw1, hw2, List.append_assoc]

theorem took_nil (r : quic.wire.Reader) (h : Ok' r) : Took r r [] :=
  ⟨rfl, rfl, by simp, h.1, by simp⟩

theorem took_of_adv {r r' : quic.wire.Reader} {k : Nat} (h : Ok' r) (a : Adv r r' k) :
    Took r r' ((window r).take k) := by
  have hw := window_adv a
  have hl := window_length r h
  obtain ⟨hb, he, ha, hle⟩ := a
  refine ⟨hb, he, ?_, hle, ?_⟩
  · rw [List.length_take, hl]; omega
  · rw [hw, List.take_append_drop]

/-- The octets taken are the octets of `r.bytes` from `r.at` on. -/
theorem took_bytes {r r' : quic.wire.Reader} {c : List U8} (h : Ok' r) (t : Took r r' c) :
    c = (r.bytes.val.drop r.at.val).take c.length := by
  obtain ⟨-, -, -, -, hw⟩ := t
  have hlen : c.length ≤ r.end.val - r.at.val := by
    have := congrArg List.length hw
    rw [List.length_append, window_length r h] at this
    omega
  have : (window r).take c.length = c := by rw [hw, List.take_left']; rfl
  calc c = (window r).take c.length := this.symm
    _ = _ := by simp only [window, List.take_take]; rw [Nat.min_eq_left hlen]

theorem encodes_octs (v : Nat) (l : List U8) :
    Wire.Varint.Encodes v (octs l) ↔ Wire.Varint.Encodes v l := by
  unfold Wire.Varint.Encodes
  simp only [List.length_map, value_octs]

/-- What `Reader::varint` takes is an encoding of the integer it gives. -/
theorem varint_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.varint r ⦃ res r' =>
      match res with
      | .Ok v => ∃ c, Took r r' c ∧ QuicSpec.VarintEnc v.value.val (octs c) ∧
          c.length = v.width.val
      | .Err _ => r' = r ⦄ := by
  apply spec_mono (varint_spec r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => exact hres.2.2
  | Ok v =>
    obtain ⟨a, hd⟩ := hres
    have t := took_of_adv h a
    refine ⟨_, t, ?_, ?_⟩
    · obtain ⟨c, hc, henc⟩ := Wire.Varint.decode_encodes hd
      obtain ⟨-, -, -, -, hw⟩ := t
      rw [hw] at hc
      rw [← List.append_cancel_right hc] at henc
      exact (encodes_octs _ _).2 henc
    · have hl := window_length r h
      obtain ⟨hb, he, ha, hle⟩ := a
      rw [List.length_take, hl]; omega


/-- Closes the branch of a refused read: the error passes through. -/
macro "err_case" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from])

theorem varints_cons {v : Nat} {vs : List Nat} {c d : List U8}
    (h1 : QuicSpec.VarintEnc v (octs c)) (h2 : QuicSpec.VarintsEnc vs (octs d)) :
    QuicSpec.VarintsEnc (v :: vs) (octs (c ++ d)) := by
  rw [List.map_append]; exact .cons h1 h2

theorem varints_one {v : Nat} {c : List U8} (h1 : QuicSpec.VarintEnc v (octs c)) :
    QuicSpec.VarintsEnc [v] (octs c) := by
  have := varints_cons h1 (d := []) .nil
  simpa using this

theorem cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  have hb : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h' | h' <;> omega
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits :=
    Nat.pow_le_pow_right (by decide) (by simpa using hb)
  omega

theorem cast_usize_val (x : U64) (y : Usize) (h : x.val ≤ y.val) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := y.hBounds
  omega

/-- What `Reader::octets` takes is a length, then that many octets: the
octets of the span it gives. -/
theorem octets_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.octets r ⦃ res r' =>
      match res with
      | .Ok o => ∃ hd d, Took r r' (hd ++ d) ∧ QuicSpec.VarintEnc d.length (octs hd) ∧
          d = (r.bytes.val.drop o.data.start.val).take (o.data.end.val - o.data.start.val) ∧
          hd.length = o.width.val ∧ o.data.start.val ≤ o.data.end.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.octets
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v =>
    obtain ⟨c, t1, henc, hcl⟩ := hres
    have h1 := took_ok h t1
    have hs := sat_sub_val r1.end r1.at
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, left_val, lift]
    have hc := cast_u64_val (core.num.Usize.saturating_sub r1.end r1.at)
    by_cases hgt : r1.end.val - r1.at.val < v.value.val
    · have : v.value > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        scalar_tac
      simp [this]
    · have : ¬ v.value > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        scalar_tac
      simp only [this, ↓reduceIte, bind_ok]
      have hcu := cast_usize_val v.value (core.num.Usize.saturating_sub r1.end r1.at) (by omega)
      step with span_spec r1 (UScalar.cast .Usize v.value) h1 as ⟨res2, r2, hres2⟩
      cases res2 with
      | Err e => err_case
      | Ok sp =>
        obtain ⟨hle, hb, he, ha, hae, hst, hend⟩ := hres2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        have t2 := took_of_adv h1 ⟨hb, he, ha, hae⟩
        have hl1 := window_length r1 h1
        refine ⟨c, _, took_trans t1 t2, ?_, ?_, hcl, ?_⟩
        · rw [List.length_take, hl1, hcu, Nat.min_eq_left (by omega)]
          exact henc
        · obtain ⟨hb1, -, -, -, -⟩ := t1
          simp only [window, hst, hend, ha, List.take_take, hb1]
          rw [Nat.min_eq_left (by omega)]
          congr 1
          omega
        · rw [hst, hend, ha]; omega

theorem resetStream_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.ResetStream.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧ QuicSpec.VarintsEnc
          [x.stream.value.val, x.error_code.value.val, x.final_size.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.ResetStream.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_took r2 (took_ok (took_ok h t1) t2) as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok v3 =>
        obtain ⟨c3, t3, e3, -⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨c1 ++ (c2 ++ c3), took_trans t1 (took_trans t2 t3), ?_⟩
        exact varints_cons e1 (varints_cons e2 (varints_one e3))


theorem varints_append {vs ws : List Nat} {b b' : QuicSpec.Bytes}
    (h1 : QuicSpec.VarintsEnc vs b) (h2 : QuicSpec.VarintsEnc ws b') :
    QuicSpec.VarintsEnc (vs ++ ws) (b ++ b') := by
  induction h1 with
  | nil => simpa using h2
  | cons e _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons e ih

/-- The octets of `bytes` a span covers. -/
def spanBytes (bytes : Slice U8) (sp : fictionet_codec.parse.Span) : List U8 :=
  (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)

/-- Two integers. -/
theorem two_took (r : quic.wire.Reader) (h : Ok' r) {α : Type}
    (mk : quic.varint.VarInt → quic.varint.VarInt → α) :
    (do
      let (r0, reader1) ← quic.wire.Reader.varint r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, reader2) ← quic.wire.Reader.varint reader1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok (mk val val1), reader2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              α (core.convert.FromSame quic.Error) residual
          ok (r2, reader2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            α (core.convert.FromSame quic.Error) residual
        ok (r1, reader1)) ⦃ res r' =>
      match res with
      | .Ok x => ∃ v1 v2 c, x = mk v1 v2 ∧ Took r r' c ∧
          QuicSpec.VarintsEnc [v1.value.val, v2.value.val] (octs c)
      | .Err _ => True ⦄ := by
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨v1, v2, c1 ++ c2, rfl, took_trans t1 t2, varints_cons e1 (varints_one e2)⟩

theorem stopSending_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.error_code.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h (fun a b => ({ stream := a, error_code := b } : quic.StopSending)))
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, rfl, t, e⟩ := hres
    exact ⟨c, t, e⟩

theorem streamLimit_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.value.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h (fun a b => ({ stream := a, value := b } : quic.StreamLimit)))
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, rfl, t, e⟩ := hres
    exact ⟨c, t, e⟩

theorem ackRange_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.AckRange.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.gap.value.val, x.len.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.AckRange.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h (fun a b => ({ gap := a, len := b } : quic.AckRange)))
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, rfl, t, e⟩ := hres
    exact ⟨c, t, e⟩

theorem limit_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Limit.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧ QuicSpec.VarintsEnc [x.value.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.Limit.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
    exact ⟨c1, t1, varints_one e1⟩

theorem streamCount_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamCount.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧ QuicSpec.VarintsEnc [x.value.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.StreamCount.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, quic.MAX_STREAM_COUNT]
    step as ⟨m, hm, _⟩
    split
    · simp
    · simp only [spec_ok]
      exact ⟨c1, t1, varints_one e1⟩


theorem ecnCounts_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.EcnCounts.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧ QuicSpec.VarintsEnc
          [x.ect0.value.val, x.ect1.value.val, x.ce.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.EcnCounts.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with varint_took r2 (took_ok (took_ok h t1) t2) as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok v3 =>
        obtain ⟨c3, t3, e3, -⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        exact ⟨c1 ++ (c2 ++ c3), took_trans t1 (took_trans t2 t3),
          varints_cons e1 (varints_cons e2 (varints_one e3))⟩

/-- Integers, then a length and that many octets. -/
theorem varints_octets {vs : List Nat} {a hd d : List U8}
    (h1 : QuicSpec.VarintsEnc vs (octs a)) (h2 : QuicSpec.VarintEnc d.length (octs hd)) :
    QuicSpec.VarintsEnc (vs ++ [(octs d).length]) (octs (a ++ hd)) := by
  rw [List.length_map, List.map_append]
  exact varints_append h1 (varints_one h2)

theorem connectionClose_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.ConnectionClose.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧ QuicSpec.VarintsEnc
          [x.error_code.value.val, x.frame_type.value.val, (octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.reason.data
      | .Err _ => True ⦄ := by
  unfold quic.ConnectionClose.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_took r2 (took_ok (took_ok h t1) t2) as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok o =>
        obtain ⟨hd, d, t3, e3, hdd, -, -⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨c1 ++ c2 ++ hd, d, ?_, ?_, ?_⟩
        · have := took_trans t1 (took_trans t2 t3)
          simpa [List.append_assoc] using this
        · exact varints_octets (vs := [_, _]) (varints_cons e1 (varints_one e2)) e3
        · obtain ⟨hb1, -⟩ := t1
          obtain ⟨hb2, -⟩ := t2
          rw [hdd, spanBytes, hb2, hb1]

theorem applicationClose_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.ApplicationClose.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧ QuicSpec.VarintsEnc
          [x.error_code.value.val, (octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.reason.data
      | .Err _ => True ⦄ := by
  unfold quic.ApplicationClose.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with octets_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok o =>
      obtain ⟨hd, d, t2, e2, hdd, -, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨c1 ++ hd, d, ?_, ?_, ?_⟩
      · have := took_trans t1 t2
        simpa [List.append_assoc] using this
      · exact varints_octets (vs := [_]) (varints_one e1) e2
      · obtain ⟨hb1, -⟩ := t1
        rw [hdd, spanBytes, hb1]

theorem end_fits_ok (o : U64) (l : Usize) : quic.end_fits o l ⦃ _ => True ⦄ := by
  unfold quic.end_fits quic.MAX_VARINT
  simp only [lift, bind_ok]
  split
  · simp
  · step as ⟨m, hm, _⟩
    have : (1 : Nat) ≤ m.val := by
      rw [hm]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
    step as ⟨m1, hm1⟩

theorem crypto_check_ok (x : quic.Crypto) : quic.Crypto.check x ⦃ _ => True ⦄ := by
  unfold quic.Crypto.check
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  step with end_fits_ok as ⟨b⟩
  split <;> simp

theorem crypto_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Crypto.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧ QuicSpec.VarintsEnc
          [x.offset.value.val, (octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.data.data
      | .Err _ => True ⦄ := by
  unfold quic.Crypto.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with octets_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok o =>
      obtain ⟨hd, d, t2, e2, hdd, -, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with crypto_check_ok as ⟨res3⟩
      cases res3 with
      | Err e => err_case
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨c1 ++ hd, d, ?_, ?_, ?_⟩
        · have := took_trans t1 t2
          simpa [List.append_assoc] using this
        · exact varints_octets (vs := [_]) (varints_one e1) e2
        · obtain ⟨hb1, -⟩ := t1
          rw [hdd, spanBytes, hb1]

theorem newToken_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧ QuicSpec.VarintsEnc [(octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.token.data
      | .Err _ => True ⦄ := by
  unfold quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with octets_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok o =>
    obtain ⟨hd, d, t1, e1, hdd, -, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      fictionet_codec.parse.Span.is_empty]
    split
    · simp
    · simp only [spec_ok]
      refine ⟨hd, d, t1, ?_, hdd⟩
      rw [List.length_map]
      exact varints_one e1


theorem ackHead_low (x : quic.AckHead) :
    quic.AckHead.low x ⦃ res =>
      match res with
      | .Ok l => x.first_range.value.val ≤ x.largest.value.val ∧
          l.val = x.largest.value.val - x.first_range.value.val
      | .Err _ => x.largest.value.val < x.first_range.value.val ⦄ := by
  unfold quic.AckHead.low
  have hc := U64.checked_sub_bv_spec x.largest.value x.first_range.value
  simp only [lift, bind_ok]
  split
  · rename_i hn
    rw [hn] at hc
    simpa using hc
  · rename_i l hl
    rw [hl] at hc
    simp only [spec_ok]
    exact ⟨hc.1, hc.2.1⟩

theorem ackHead_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.AckHead.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧ QuicSpec.VarintsEnc
          [x.largest.value.val, x.delay.value.val, x.count.value.val, x.first_range.value.val]
          (octs c) ∧ x.first_range.value.val ≤ x.largest.value.val
      | .Err _ => True ⦄ := by
  unfold quic.AckHead.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have h2 := took_ok (took_ok h t1) t2
      step with varint_took r2 h2 as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok v3 =>
        obtain ⟨c3, t3, e3, -⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with varint_took r3 (took_ok h2 t3) as ⟨res, r4, hres⟩
        cases res with
        | Err e => err_case
        | Ok v4 =>
          obtain ⟨c4, t4, e4, -⟩ := hres
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with ackHead_low as ⟨res5, h5⟩
          cases res5 with
          | Err e => err_case
          | Ok l =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
            refine ⟨c1 ++ (c2 ++ (c3 ++ c4)),
              took_trans t1 (took_trans t2 (took_trans t3 t4)), ?_, h5.1⟩
            exact varints_cons e1 (varints_cons e2 (varints_cons e3 (varints_one e4)))

theorem range_low_spec (low : U64) (x : quic.AckRange) :
    quic.range_low low x ⦃ res =>
      match res with
      | .Ok l => x.gap.value.val + 2 + x.len.value.val ≤ low.val ∧
          l.val = low.val - x.gap.value.val - 2 - x.len.value.val
      | .Err _ => True ⦄ := by
  unfold quic.range_low
  have c1 := U64.checked_sub_bv_spec low x.gap.value
  simp only [lift, bind_ok]
  split
  · simp
  · rename_i b1 hb1
    rw [hb1] at c1
    have c2 := U64.checked_sub_bv_spec b1 2#u64
    split
    · simp
    · rename_i b2 hb2
      rw [hb2] at c2
      have c3 := U64.checked_sub_bv_spec b2 x.len.value
      split
      · simp
      · rename_i b3 hb3
        rw [hb3] at c3
        simp only [spec_ok]
        have : (2#u64).val = 2 := by simp
        omega

theorem ranges_loop_stop (reader : quic.wire.Reader) (low : U64) (failed : Option quic.Error) :
    quic.read_ranges_loop reader low 0#u64 failed =
      ok (reader.bytes, reader.at, reader.end, failed) := by
  rw [quic.read_ranges_loop]
  simp

/-- The range loop: `count` ranges, each below the one before, none below
packet number 0. -/
theorem ranges_loop_spec (n : Nat) : ∀ (reader : quic.wire.Reader) (low left : U64),
    left.val = n → Ok' reader →
    quic.read_ranges_loop reader low left none ⦃ s a e failed =>
      match failed with
      | none => ∃ (c : List U8) (rs : List QuicSpec.AckRange),
          Took reader ⟨s, a, e⟩ c ∧ rs.length = n ∧
          QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs c) ∧
          ∀ iv ∈ QuicSpec.ackFollowing (low.val : Int) rs, 0 ≤ iv.1
      | some _ => True ⦄ := by
  induction n with
  | zero =>
    intro reader low left hl h
    have : left = 0#u64 := by scalar_tac
    subst this
    rw [ranges_loop_stop, spec_ok]
    exact ⟨[], [], took_nil reader h, rfl, .nil, by simp [QuicSpec.ackFollowing]⟩
  | succ n ih =>
    intro reader low left hl h
    rw [quic.read_ranges_loop]
    have hne : (left != 0#u64) = true := by
      simp only [bne_iff_ne, ne_eq]; scalar_tac
    simp only [hne, ↓reduceIte]
    step with ackRange_took reader h as ⟨res, r1, hres⟩
    cases res with
    | Err e =>
      simp only [ranges_loop_stop, spec_ok]
      exact trivial
    | Ok x =>
      obtain ⟨c1, t1, e1⟩ := hres
      simp only
      step with range_low_spec low x as ⟨res2, h2⟩
      cases res2 with
      | Err e =>
        simp only [ranges_loop_stop, spec_ok]
        exact trivial
      | Ok next =>
        simp only
        obtain ⟨hle, hnext⟩ := h2
        step as ⟨left1, hleft1⟩
        step with ih r1 next left1 (by omega) (took_ok h t1) as ⟨s, a, e, failed, hf⟩
        cases failed with
        | some _ => trivial
        | none =>
          obtain ⟨c, rs, t, hlen, enc, hneg⟩ := hf
          refine ⟨c1 ++ c, ⟨x.gap.value.val, x.len.value.val⟩ :: rs, took_trans t1 t, ?_, ?_, ?_⟩
          · simp [hlen]
          · rw [List.flatMap_cons, List.map_append]
            exact varints_append e1 enc
          · intro iv hiv
            simp only [QuicSpec.ackFollowing, List.mem_cons] at hiv
            rcases hiv with rfl | hiv
            · simp only
              omega
            · have hcast : ((low.val : Int) - (x.gap.value.val : Int) - 2 -
                  (x.len.value.val : Int)) = (next.val : Int) := by omega
              rw [hcast] at hiv
              exact hneg iv hiv

theorem read_ranges_spec (reader : quic.wire.Reader) (count low : U64) (h : Ok' reader) :
    quic.read_ranges reader count low ⦃ res r' =>
      match res with
      | .Ok _ => ∃ (c : List U8) (rs : List QuicSpec.AckRange),
          Took reader r' c ∧ rs.length = count.val ∧
          QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs c) ∧
          ∀ iv ∈ QuicSpec.ackFollowing (low.val : Int) rs, 0 ≤ iv.1
      | .Err _ => True ⦄ := by
  unfold quic.read_ranges
  step with ranges_loop_spec count.val reader low count rfl h as ⟨s, a, e, failed, hf⟩
  cases failed with
  | none => simpa using hf
  | some _ => simp

theorem ack_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ (c0 c : List U8) (rs : List QuicSpec.AckRange), Took r r' (c0 ++ c) ∧
          QuicSpec.VarintsEnc [x.head.largest.value.val, x.head.delay.value.val,
            x.head.count.value.val, x.head.first_range.value.val] (octs c0) ∧
          rs.length = x.head.count.value.val ∧
          QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs c) ∧
          c = spanBytes r.bytes x.ranges.span ∧
          ¬ QuicSpec.AckNegative x.head.largest.value.val x.head.first_range.value.val rs
      | .Err _ => True ⦄ := by
  unfold quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with ackHead_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok hd =>
    obtain ⟨c0, t0, e0, hfirst⟩ := hres
    have h1 := took_ok h t0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, quic.wire.Reader.impl.at]
    step with ackHead_low hd as ⟨res2, h2⟩
    cases res2 with
    | Err e => err_case
    | Ok low =>
      obtain ⟨-, hlow⟩ := h2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with read_ranges_spec r1 hd.count.value low h1 as ⟨res3, r2, h3⟩
      cases res3 with
      | Err e => err_case
      | Ok u =>
        obtain ⟨c, rs, t, hlen, enc, hneg⟩ := h3
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
          quic.wire.List.new, spec_ok]
        refine ⟨c0, c, rs, took_trans t0 t, e0, hlen, enc, ?_, ?_⟩
        · have hb := took_bytes h1 t
          obtain ⟨hb1, -, -, -, -⟩ := t0
          obtain ⟨-, -, ha2, -, -⟩ := t
          simp only [spanBytes]
          conv_lhs => rw [hb]
          rw [hb1, ha2]
          congr 1
          omega
        · rintro ⟨iv, hiv, hlt⟩
          simp only [QuicSpec.ackIntervals, List.mem_cons] at hiv
          rcases hiv with rfl | hiv
          · simp only at hlt
            omega
          · have hcast : ((hd.largest.value.val : Int) - (hd.first_range.value.val : Int)) =
                (low.val : Int) := by omega
            rw [hcast] at hiv
            have := hneg iv hiv
            omega

theorem ackEcn_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ (c0 c c2 : List U8) (rs : List QuicSpec.AckRange), Took r r' (c0 ++ c ++ c2) ∧
          QuicSpec.VarintsEnc [x.ack.head.largest.value.val, x.ack.head.delay.value.val,
            x.ack.head.count.value.val, x.ack.head.first_range.value.val] (octs c0) ∧
          rs.length = x.ack.head.count.value.val ∧
          QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs c) ∧
          c = spanBytes r.bytes x.ack.ranges.span ∧
          ¬ QuicSpec.AckNegative x.ack.head.largest.value.val x.ack.head.first_range.value.val rs ∧
          QuicSpec.VarintsEnc [x.counts.ect0.value.val, x.counts.ect1.value.val,
            x.counts.ce.value.val] (octs c2)
      | .Err _ => True ⦄ := by
  unfold quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with ack_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok a =>
    obtain ⟨c0, c, rs, t1, e0, hlen, enc, hc, hneg⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ecnCounts_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok ec =>
      obtain ⟨c2, t2, e2⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨c0, c, c2, rs, took_trans t1 t2, e0, hlen, enc, hc, hneg, e2⟩


theorem rest_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.rest r ⦃ sp r' =>
      Took r r' (spanBytes r.bytes sp) ∧ r'.at = r.end ∧ sp.start = r.at ∧ sp.end = r.end ⦄ := by
  unfold quic.wire.Reader.rest
  simp only [spec_ok]
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨rfl, rfl, ?_, le_refl _, ?_⟩, rfl, rfl, rfl⟩
  · simp only [spanBytes, List.length_take, List.length_drop]
    simp only [Slice.length] at h2
    omega
  · simp only [window, spanBytes, Nat.sub_self, List.take_zero, List.append_nil]

theorem stream_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧ QuicSpec.VarintsEnc [x.id.value.val] (octs a) ∧
          d = spanBytes r.bytes x.data ∧ r'.at = r.end
      | .Err _ => True ⦄ := by
  unfold quic.Stream.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with rest_took r1 (took_ok h t1) as ⟨sp, r2, t2, ha2, _, _⟩
    simp only [fictionet_codec.parse.Span.len, bind_ok]
    step with end_fits_ok as ⟨b⟩
    split
    · simp only [spec_ok]
      have hb1 := t1.1
      have he1 := t1.2.1
      refine ⟨c1, _, took_trans t1 t2, varints_one e1, by rw [spanBytes, spanBytes, hb1], ?_⟩
      rw [ha2, he1]
    · simp

theorem streamOffset_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧
          QuicSpec.VarintsEnc [x.id.value.val, x.offset.value.val] (octs a) ∧
          d = spanBytes r.bytes x.data ∧ r'.at = r.end
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffset.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with rest_took r2 (took_ok (took_ok h t1) t2) as ⟨sp, r3, t3, ha3, _, _⟩
      simp only [fictionet_codec.parse.Span.len, bind_ok]
      step with end_fits_ok as ⟨b⟩
      split
      · simp only [spec_ok]
        have hb1 := t1.1
        have he1 := t1.2.1
        have hb2 := t2.1
        have he2 := t2.2.1
        refine ⟨c1 ++ c2, spanBytes r2.bytes sp, ?_, varints_cons e1 (varints_one e2), ?_, ?_⟩
        · have := took_trans t1 (took_trans t2 t3)
          simpa [List.append_assoc] using this
        · rw [spanBytes, spanBytes, hb2, hb1]
        · rw [ha3, he2, he1]
      · simp

theorem streamLength_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧
          QuicSpec.VarintsEnc [x.id.value.val, (octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.data.data
      | .Err _ => True ⦄ := by
  unfold quic.StreamLength.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with octets_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok o =>
      obtain ⟨hd, d, t2, e2, hdd, -, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        fictionet_codec.parse.Span.len]
      step with end_fits_ok as ⟨b⟩
      split
      · simp only [spec_ok]
        refine ⟨c1 ++ hd, d, ?_, varints_octets (vs := [_]) (varints_one e1) e2, ?_⟩
        · have := took_trans t1 t2
          simpa [List.append_assoc] using this
        · obtain ⟨hb1, -⟩ := t1
          rw [hdd, spanBytes, hb1]
      · simp

theorem streamOffsetLength_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, Took r r' (a ++ d) ∧
          QuicSpec.VarintsEnc [x.id.value.val, x.offset.value.val, (octs d).length] (octs a) ∧
          d = spanBytes r.bytes x.data.data
      | .Err _ => True ⦄ := by
  unfold quic.StreamOffsetLength.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with varint_took r1 (took_ok h t1) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with octets_took r2 (took_ok (took_ok h t1) t2) as ⟨res, r3, hres⟩
      cases res with
      | Err e => err_case
      | Ok o =>
        obtain ⟨hd, d, t3, e3, hdd, -, -⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          fictionet_codec.parse.Span.len]
        step with end_fits_ok as ⟨b⟩
        split
        · simp only [spec_ok]
          refine ⟨c1 ++ c2 ++ hd, d, ?_,
            varints_octets (vs := [_, _]) (varints_cons e1 (varints_one e2)) e3, ?_⟩
          · have := took_trans t1 (took_trans t2 t3)
            simpa [List.append_assoc] using this
          · obtain ⟨hb1, -⟩ := t1
            obtain ⟨hb2, -⟩ := t2
            rw [hdd, spanBytes, hb2, hb1]
        · simp


theorem take_window (r : quic.wire.Reader) (k : Nat) (hk : k ≤ r.end.val - r.at.val) :
    (window r).take k = (r.bytes.val.drop r.at.val).take k := by
  simp only [window, List.take_take]
  rw [Nat.min_eq_left hk]

theorem array_took (r : quic.wire.Reader) (h : Ok' r) (N : Usize) :
    quic.wire.Reader.array N r ⦃ res r' =>
      match res with
      | .Ok a => Took r r' a.val
      | .Err _ => True ⦄ := by
  unfold quic.wire.Reader.array
  step with span_spec r N h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have t := took_of_adv h ⟨hb, he, ha, hae⟩
    step as ⟨s, back, hs1, hback⟩
    step as ⟨s1, hs1v, hs1l⟩
    have hsl : s.length = s1.length := by
      rw [hs1l, hend, hs]
      simp only [Slice.length, hs1, Array.repeat_val, List.length_replicate]
      omega
    step as ⟨s2, hs2⟩
    have : (back s2).val = (window r).take N.val := by
      have hl2 : s2.val.length = N.val := by
        rw [hs2]; simp only [Slice.length] at hs1l; rw [hs1l, hend, hs]; omega
      rw [hback, Array.from_slice_val _ _ hl2, hs2, hs1v, hs, hend, hb, take_window r _ hle]
      simp only [List.slice, ha]
      congr 1
      omega
    rw [this]
    exact t

theorem pathData_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => Took r r' x.data.val
      | .Err _ => True ⦄ := by
  unfold quic.PathData.Insts.Fictionet_proto_quicQuicWireWire.read_from quic.wire.Reader.read
  simp only [quic.PathData.Insts.Fictionet_pzFromBytes, bind_ok]
  have h8 : quic.PathData.Insts.Fictionet_pzFromBytes.SIZE = 8#usize := by
    simp [quic.PathData.Insts.Fictionet_pzFromBytes.SIZE]
  rw [h8]
  step with span_spec r 8#usize h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok sp =>
    obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have t := took_of_adv h ⟨hb, he, ha, hae⟩
    step as ⟨s1, hs1v, hs1l⟩
    rw [quic.PathData.read_from_prefix_eq, bind_ok]
    have hlen : ¬ s1.length < (8#usize).val := by
      rw [hs1l, hend, hs, ha]; simp
    simp only [Pz.readOf, hlen, ↓reduceDIte]
    have h8v : (8#usize).val = 8 := by simp
    have : (quic.PathData.ofBytes (Pz.headOf 8#usize s1 hlen)).data.val =
        (window r).take 8 := by
      have := quic.PathData.read_write (Pz.headOf 8#usize s1 hlen)
      simp only [quic.PathData.bytes] at this
      rw [this, Pz.headOf_val, hs1v, hs, hend, hb, h8v, take_window r _ hle]
      simp only [List.slice, ha, List.take_take]
      congr 1
      omega
    have key : Took r r1 (quic.PathData.ofBytes (Pz.headOf 8#usize s1 hlen)).data.val := by
      rw [this]; exact t
    simp only [Std.uncurry, spec_ok]
    exact key

theorem ncid_check_spec (x : quic.NewConnectionId) :
    quic.NewConnectionId.check x ⦃ res =>
      match res with
      | .Ok _ => x.retire_prior_to.value.val ≤ x.sequence.value.val ∧
          x.id.start.val < x.id.end.val ∧ x.id.end.val - x.id.start.val ≤ 20
      | .Err _ => True ⦄ := by
  unfold quic.NewConnectionId.check
  split
  · simp
  · rename_i h1
    simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
    split
    · simp
    · rename_i h2
      simp only [fictionet_codec.parse.Span.len, bind_ok]
      have hs := sat_sub_val x.id.end x.id.start
      split
      · simp
      · rename_i h3
        simp only [spec_ok]
        simp only [quic.MAX_CID_LEN] at h3
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem byte_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.wire.Reader.byte r ⦃ res r' =>
      match res with
      | .Ok b => Took r r' [b]
      | .Err _ => True ⦄ := by
  apply spec_mono (byte_spec r h)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok b =>
    obtain ⟨hw, hb, he, ha, hae⟩ := hres
    exact ⟨hb, he, by simpa using ha, hae, by simpa using hw⟩

theorem ncid_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a lb d, Took r r' (a ++ [lb] ++ d ++ x.reset_token.val) ∧
          QuicSpec.VarintsEnc [x.sequence.value.val, x.retire_prior_to.value.val] (octs a) ∧
          lb.val = d.length ∧ d = spanBytes r.bytes x.id ∧
          1 ≤ d.length ∧ d.length ≤ 20 ∧
          x.retire_prior_to.value.val ≤ x.sequence.value.val
      | .Err _ => True ⦄ := by
  unfold quic.NewConnectionId.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with varint_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok v1 =>
    obtain ⟨c1, t1, e1, -⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have h1 := took_ok h t1
    step with varint_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok v2 =>
      obtain ⟨c2, t2, e2, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have h2 := took_ok h1 t2
      split
      · simp
      · step with byte_took r2 h2 as ⟨res, r3, hres⟩
        cases res with
        | Err e => err_case
        | Ok lb =>
          have t3 := hres
          have h3 := took_ok h2 t3
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
          step with span_spec r3 (core.convert.num.FromUsizeU8.from lb) h3 as ⟨res, r4, hres⟩
          cases res with
          | Err e => err_case
          | Ok sp =>
            obtain ⟨hle, hb, he, ha, hae, hs, hend⟩ := hres
            have t4 := took_of_adv h3 ⟨hb, he, ha, hae⟩
            have h4 := took_ok h3 t4
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with array_took r4 h4 16#usize as ⟨res, r5, hres⟩
            cases res with
            | Err e => err_case
            | Ok tk =>
              have t5 := hres
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
              step with ncid_check_spec as ⟨res6, h6⟩
              cases res6 with
              | Err e => err_case
              | Ok u =>
                obtain ⟨hrpt, hne, h20⟩ := h6
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
                have hlb : (core.convert.num.FromUsizeU8.from lb).val = lb.val :=
                  core.convert.num.FromUsizeU8.from_val_eq lb
                have hd : (window r3).take (core.convert.num.FromUsizeU8.from lb).val =
                    spanBytes r.bytes sp := by
                  have hl3 := window_length r3 h3
                  obtain ⟨hb1, -⟩ := t1
                  obtain ⟨hb2, -⟩ := t2
                  obtain ⟨hb3, -⟩ := t3
                  simp only [window, spanBytes, hs, hend, ha, List.take_take, hb3, hb2, hb1]
                  rw [Nat.min_eq_left hle]
                  congr 1
                  omega
                have hdl : ((window r3).take (core.convert.num.FromUsizeU8.from lb).val).length =
                    lb.val := by
                  rw [List.length_take, window_length r3 h3, hlb]; omega
                refine ⟨c1 ++ c2, lb, (window r3).take (core.convert.num.FromUsizeU8.from lb).val,
                  ?_, varints_cons e1 (varints_one e2), hdl.symm, hd, ?_, ?_, ?_⟩
                · have := took_trans t1 (took_trans t2 (took_trans t3 (took_trans t4 t5)))
                  simpa [List.append_assoc] using this
                · have hspan : sp.end.val - sp.start.val = lb.val := by
                    rw [hend, hs, ha, hlb]; omega
                  rw [hdl]
                  omega
                · have hspan : sp.end.val - sp.start.val = lb.val := by
                    rw [hend, hs, ha, hlb]; omega
                  rw [hdl]
                  omega
                · exact hrpt


/-- A one-octet Frame Type below 64, then a body the spec's `BodyEnc` gives:
a frame on the wire with its type in the shortest encoding (RFC 9000
section 12.4). -/
theorem frameWire_of {atEnd : Prop} {F : QuicSpec.Frame} (tag : U8) (body : List U8)
    (ht : tag.val < 64) (hb : QuicSpec.BodyEnc atEnd F tag.val (octs body)) :
    QuicSpec.FrameWire atEnd F true (octs (tag :: body)) := by
  refine ⟨tag.val, [⟨tag.bv⟩], octs body, rfl, ?_, ?_, hb⟩
  · refine ⟨0, rfl, by simpa using ht, ?_⟩
    simp [Wire.Varint.value, Wire.beNat]
    rfl
  · simp [QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, ht]


/-- The spec's frame for a translated one, read from the octets `bs`. -/
def Meaning (bs : Slice U8) : quic.Frame → QuicSpec.Frame → Prop
  | .Padding, F => F = .padding
  | .Ping, F => F = .ping
  | .Ack a, F => ∃ rs : List QuicSpec.AckRange,
      F = .ack a.head.largest.value.val a.head.delay.value.val a.head.first_range.value.val rs none ∧
      rs.length = a.head.count.value.val ∧
      QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs (spanBytes bs a.ranges.span)) ∧
      ¬ QuicSpec.AckNegative a.head.largest.value.val a.head.first_range.value.val rs
  | .AckEcn a, F => ∃ rs : List QuicSpec.AckRange,
      F = .ack a.ack.head.largest.value.val a.ack.head.delay.value.val
        a.ack.head.first_range.value.val rs
        (some ⟨a.counts.ect0.value.val, a.counts.ect1.value.val, a.counts.ce.value.val⟩) ∧
      rs.length = a.ack.head.count.value.val ∧
      QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs (spanBytes bs a.ack.ranges.span)) ∧
      ¬ QuicSpec.AckNegative a.ack.head.largest.value.val a.ack.head.first_range.value.val rs
  | .ResetStream x, F =>
      F = .resetStream x.stream.value.val x.error_code.value.val x.final_size.value.val
  | .StopSending x, F => F = .stopSending x.stream.value.val x.error_code.value.val
  | .Crypto x, F => F = .crypto x.offset.value.val (octs (spanBytes bs x.data.data))
  | .NewToken x, F => F = .newToken (octs (spanBytes bs x.token.data))
  | .Stream x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data)) false
  | .StreamFin x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data)) true
  | .StreamLength x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data.data)) false
  | .StreamLengthFin x, F => F = .stream x.id.value.val 0 (octs (spanBytes bs x.data.data)) true
  | .StreamOffset x, F => F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data)) false
  | .StreamOffsetFin x, F => F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data)) true
  | .StreamOffsetLength x, F =>
      F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data.data)) false
  | .StreamOffsetLengthFin x, F =>
      F = .stream x.id.value.val x.offset.value.val (octs (spanBytes bs x.data.data)) true
  | .MaxData x, F => F = .maxData x.value.value.val
  | .MaxStreamData x, F => F = .maxStreamData x.stream.value.val x.value.value.val
  | .MaxStreamsBidi x, F => F = .maxStreams .bidi x.value.value.val
  | .MaxStreamsUni x, F => F = .maxStreams .uni x.value.value.val
  | .DataBlocked x, F => F = .dataBlocked x.value.value.val
  | .StreamDataBlocked x, F => F = .streamDataBlocked x.stream.value.val x.value.value.val
  | .StreamsBlockedBidi x, F => F = .streamsBlocked .bidi x.value.value.val
  | .StreamsBlockedUni x, F => F = .streamsBlocked .uni x.value.value.val
  | .NewConnectionId x, F => F = .newConnectionId x.sequence.value.val
      x.retire_prior_to.value.val (octs (spanBytes bs x.id)) (octs x.reset_token.val)
  | .RetireConnectionId x, F => F = .retireConnectionId x.value.value.val
  | .PathChallenge x, F => F = .pathChallenge (octs x.data.val)
  | .PathResponse x, F => F = .pathResponse (octs x.data.val)
  | .ConnectionClose x, F => F = .connectionCloseQuic x.error_code.value.val
      x.frame_type.value.val (octs (spanBytes bs x.reason.data))
  | .ApplicationClose x, F => F = .connectionCloseApp x.error_code.value.val (octs (spanBytes bs x.reason.data))
  | .HandshakeDone, F => F = .handshakeDone

/-- What a frame read from `r0` with its type octet already taken (`r1`)
must meet. -/
abbrev FramePost (r0 : quic.wire.Reader) :
    core.result.Result quic.Frame quic.Error × quic.wire.Reader → Prop
  | (.Ok f, r') => ∃ c F, Took r0 r' c ∧
      QuicSpec.FrameWire (r'.at.val = r0.end.val) F true (octs c) ∧ Meaning r0.bytes f F
  | (.Err _, _) => True



theorem oct_ofNat (b : U8) : (⟨b.bv⟩ : UInt8) = UInt8.ofNat b.val := by
  apply UInt8.toNat_inj.mp
  have : b.val < 256 := by have := b.hBounds; simpa using this
  show b.val = (UInt8.ofNat b.val).toNat
  rw [UInt8.toNat_ofNat']
  omega

theorem took_cons {r0 r1 r2 : quic.wire.Reader} {tag : U8} {c : List U8}
    (t0 : Took r0 r1 [tag]) (t2 : Took r1 r2 c) : Took r0 r2 (tag :: c) := by
  simpa using took_trans t0 t2

theorem took_bytes_eq {r0 r1 : quic.wire.Reader} {c : List U8} (t : Took r0 r1 c) :
    r1.bytes = r0.bytes := t.1

theorem took_end_eq {r0 r1 : quic.wire.Reader} {c : List U8} (t : Took r0 r1 c) :
    r1.end = r0.end := t.2.1

/-- Frames from the limit tags on. -/
theorem read_control_spec (r0 r1 : quic.wire.Reader) (tag : U8) (h0 : Ok' r0)
    (t0 : Took r0 r1 [tag]) :
    quic.Frame.read_control tag r1 ⦃ res r' => FramePost r0 (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  unfold quic.Frame.read_control
  split
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.maxData x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamLimit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.maxStreamData x.stream.value.val x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.maxStreams .bidi x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.maxStreams .uni x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.dataBlocked x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamLimit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.streamDataBlocked x.stream.value.val x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.streamsBlocked .bidi x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with streamCount_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.streamsBlocked .uni x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · -- NEW_CONNECTION_ID
    step with ncid_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨a, lb, d, t2, enc, hlb, hd, h1d, h20, -⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.newConnectionId x.sequence.value.val x.retire_prior_to.value.val
        (octs (spanBytes r0.bytes x.id)) (octs x.reset_token.val) : QuicSpec.Frame),
        took_cons t0 t2, frameWire_of _ _ (by decide) ?_, rfl⟩
      have htk : (octs x.reset_token.val).length = 16 := by simp
      refine ⟨by decide, by simpa [hd, hb1] using h1d, by simpa [hd, hb1] using h20, htk,
        octs a, enc, ?_⟩
      simp only [List.map_append, List.map_cons, List.map_nil, oct_ofNat, hlb, hd, hb1,
        List.length_map]
  · step with limit_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨c, t2, enc⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.retireConnectionId x.value.value.val : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
  · step with pathData_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.pathChallenge (octs x.data.val) : QuicSpec.Frame), took_cons t0 hres,
        frameWire_of _ _ (by decide) ⟨by decide, by simp, rfl⟩, rfl⟩
  · step with pathData_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨_, (.pathResponse (octs x.data.val) : QuicSpec.Frame), took_cons t0 hres,
        frameWire_of _ _ (by decide) ⟨by decide, by simp, rfl⟩, rfl⟩
  · step with connectionClose_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.connectionCloseQuic x.error_code.value.val x.frame_type.value.val
        (octs (spanBytes r0.bytes x.reason.data)) : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩, rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · step with applicationClose_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, FramePost]
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.connectionCloseApp x.error_code.value.val
        (octs (spanBytes r0.bytes x.reason.data)) : QuicSpec.Frame), took_cons t0 t2,
        frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩, rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · simp only [spec_ok]
    exact ⟨_, (.handshakeDone : QuicSpec.Frame), took_cons t0 (took_nil r1 h1),
      frameWire_of _ _ (by decide) ⟨by decide, rfl⟩, rfl⟩
  · simp [FramePost]


/-- Closes the branch of a refused frame read. -/
macro "ferr" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, FramePost])

/-- Frames from the stream-data tags on. -/
theorem read_stream_spec (r0 r1 : quic.wire.Reader) (tag : U8) (h0 : Ok' r0)
    (t0 : Took r0 r1 [tag]) :
    quic.Frame.read_stream tag r1 ⦃ res r' => FramePost r0 (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  have he1 := took_end_eq t0
  unfold quic.Frame.read_stream
  split
  · step with stream_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd, hend⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data)) false : QuicSpec.Frame),
        took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨false, false, by decide, fun _ => rfl, fun _ => ?_, octs a, by simpa using enc, ?_⟩, rfl⟩
      · rw [hend, he1]
      · simp [hd, hb1]
  · step with stream_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd, hend⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data)) true : QuicSpec.Frame),
        took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨false, false, by decide, fun _ => rfl, fun _ => ?_, octs a, by simpa using enc, ?_⟩, rfl⟩
      · rw [hend, he1]
      · simp [hd, hb1]
  · step with streamLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data.data)) false :
          QuicSpec.Frame), took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨false, true, by decide, fun _ => rfl, fun h => absurd h (by decide), octs a, ?_, ?_⟩,
          rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · step with streamLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val 0 (octs (spanBytes r0.bytes x.data.data)) true :
          QuicSpec.Frame), took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨false, true, by decide, fun _ => rfl, fun h => absurd h (by decide), octs a, ?_, ?_⟩,
          rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · step with streamOffset_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd, hend⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val x.offset.value.val (octs (spanBytes r0.bytes x.data))
          false : QuicSpec.Frame), took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨true, false, by decide, fun h => absurd h (by decide), fun _ => ?_, octs a,
            by simpa using enc, ?_⟩, rfl⟩
      · rw [hend, he1]
      · simp [hd, hb1]
  · step with streamOffset_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd, hend⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val x.offset.value.val (octs (spanBytes r0.bytes x.data))
          true : QuicSpec.Frame), took_cons t0 t2, frameWire_of _ _ (by decide)
          ⟨true, false, by decide, fun h => absurd h (by decide), fun _ => ?_, octs a,
            by simpa using enc, ?_⟩, rfl⟩
      · rw [hend, he1]
      · simp [hd, hb1]
  · step with streamOffsetLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val x.offset.value.val
          (octs (spanBytes r0.bytes x.data.data)) false : QuicSpec.Frame), took_cons t0 t2,
          frameWire_of _ _ (by decide)
          ⟨true, true, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
            octs a, ?_, ?_⟩, rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · step with streamOffsetLength_took r1 h1 as ⟨res, r2, hres⟩
    cases res with
    | Err e => ferr
    | Ok x =>
      obtain ⟨a, d, t2, enc, hd⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨_, (.stream x.id.value.val x.offset.value.val
          (octs (spanBytes r0.bytes x.data.data)) true : QuicSpec.Frame), took_cons t0 t2,
          frameWire_of _ _ (by decide)
          ⟨true, true, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
            octs a, ?_, ?_⟩, rfl⟩
      · simpa [hd, hb1] using enc
      · simp [hd, hb1]
  · exact read_control_spec r0 r1 tag h0 t0

/-- `Frame::read_from`: a frame read is a frame on the wire, in the
shortest type encoding, whose meaning is the translated frame. -/
theorem frame_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      FramePost r (res, r') ⦄ := by
  unfold quic.Frame.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with byte_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => ferr
  | Ok tag =>
    have t0 := hres
    have h1 := took_ok h t0
    have hb1 := took_bytes_eq t0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · simp only [spec_ok]
      exact ⟨_, (.padding : QuicSpec.Frame), took_cons t0 (took_nil r1 h1),
        frameWire_of _ _ (by decide) ⟨by decide, rfl⟩, rfl⟩
    · simp only [spec_ok]
      exact ⟨_, (.ping : QuicSpec.Frame), took_cons t0 (took_nil r1 h1),
        frameWire_of _ _ (by decide) ⟨by decide, rfl⟩, rfl⟩
    · step with ack_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c0, c, rs, t2, e0, hlen, enc, hc, hneg⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨_, (.ack x.head.largest.value.val x.head.delay.value.val
            x.head.first_range.value.val rs none : QuicSpec.Frame), took_cons t0 t2,
            frameWire_of _ _ (by decide) ⟨by decide, ?_⟩, rs, rfl, hlen, ?_, hneg⟩
        · rw [hlen]
          have := varints_append e0 enc
          simpa [List.map_append] using this
        · rw [← hb1, ← hc]
          exact enc
    · step with ackEcn_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c0, c, c2, rs, t2, e0, hlen, enc, hc, hneg, e2⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨_, (.ack x.ack.head.largest.value.val x.ack.head.delay.value.val
            x.ack.head.first_range.value.val rs
            (some ⟨x.counts.ect0.value.val, x.counts.ect1.value.val, x.counts.ce.value.val⟩) :
            QuicSpec.Frame), took_cons t0 t2,
            frameWire_of _ _ (by decide) ⟨by simp; decide, ?_⟩, rs, rfl, hlen, ?_, hneg⟩
        · rw [hlen]
          have := varints_append (varints_append e0 enc) e2
          simpa [List.map_append, List.append_assoc] using this
        · rw [← hb1, ← hc]
          exact enc
    · step with resetStream_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c, t2, enc⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        exact ⟨_, (.resetStream x.stream.value.val x.error_code.value.val
          x.final_size.value.val : QuicSpec.Frame), took_cons t0 t2,
          frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
    · step with stopSending_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨c, t2, enc⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        exact ⟨_, (.stopSending x.stream.value.val x.error_code.value.val : QuicSpec.Frame),
          took_cons t0 t2, frameWire_of _ _ (by decide) ⟨by decide, enc⟩, rfl⟩
    · step with crypto_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨a, d, t2, enc, hd⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨_, (.crypto x.offset.value.val (octs (spanBytes r.bytes x.data.data)) :
          QuicSpec.Frame), took_cons t0 t2,
          frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩, rfl⟩
        · simpa [hd, hb1] using enc
        · simp [hd, hb1]
    · step with newToken_took r1 h1 as ⟨res, r2, hres⟩
      cases res with
      | Err e => ferr
      | Ok x =>
        obtain ⟨a, d, t2, enc, hd⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨_, (.newToken (octs (spanBytes r.bytes x.token.data)) : QuicSpec.Frame),
          took_cons t0 t2, frameWire_of _ _ (by decide) ⟨by decide, octs a, ?_, ?_⟩, rfl⟩
        · simpa [hd, hb1] using enc
        · simp [hd, hb1]
    · exact read_stream_spec r r1 _ h t0

end QuicFrameFacts
