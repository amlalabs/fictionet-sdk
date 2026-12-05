import QuicProofs.Lemmas.CodecRfc
import FictionetProtoQuicPz

/-! # Reading QUIC frames: body effect lemmas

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
structure Took (r r' : quic.wire.Reader) (c : List U8) : Prop where
  bytes : r'.bytes = r.bytes
  end_eq : r'.end = r.end
  at_eq : r'.at.val = r.at.val + c.length
  at_le : r'.at.val ≤ r.end.val
  window_eq : window r = c ++ window r'

/-- The octets of `bytes` a span covers. -/
def spanBytes (bytes : Slice U8) (sp : fictionet_codec.parse.Span) : List U8 :=
  (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)

/-- Output facts of `Reader::octets`. -/
structure OctetsTook (r r' : quic.wire.Reader) (o : quic.wire.Octets) (hd d : List U8) : Prop where
  took : Took r r' (hd ++ d)
  enc : QuicSpec.VarintEnc d.length (octs hd)
  data_eq : d = (r.bytes.val.drop o.data.start.val).take (o.data.end.val - o.data.start.val)
  width_eq : hd.length = o.width.val
  span_le : o.data.start.val ≤ o.data.end.val

/-- Output facts of reading two varints into a pair structure. -/
structure TwoTook (r r' : quic.wire.Reader) {α : Type}
    (mk : quic.varint.VarInt → quic.varint.VarInt → α) (x : α)
    (v1 v2 : quic.varint.VarInt) (c : List U8) : Prop where
  eq : x = mk v1 v2
  took : Took r r' c
  enc : QuicSpec.VarintsEnc [v1.value.val, v2.value.val] (octs c)

/-- Output facts of reading integer fields followed by a length-prefixed span. -/
structure BytesBodyTook (r r' : quic.wire.Reader) (vs : List Nat)
    (sp : fictionet_codec.parse.Span) (a d : List U8) : Prop where
  took : Took r r' (a ++ d)
  enc : QuicSpec.VarintsEnc (vs ++ [(octs d).length]) (octs a)
  data_eq : d = spanBytes r.bytes sp

/-- Output facts of `read_ranges_loop` and `read_ranges`. -/
structure RangesTook (reader r' : quic.wire.Reader) (low : U64) (n : Nat)
    (c : List U8) (rs : List QuicSpec.AckRange) : Prop where
  took : Took reader r' c
  len_eq : rs.length = n
  enc : QuicSpec.VarintsEnc (rs.flatMap fun x => [x.gap, x.len]) (octs c)
  nonneg : ∀ iv ∈ QuicSpec.ackFollowing (low.val : Int) rs, 0 ≤ iv.1

/-- Output facts of `Ack::read_from`. -/
structure AckTook (r r' : quic.wire.Reader) (x : quic.Ack)
    (c0 c : List U8) (rs : List QuicSpec.AckRange) : Prop where
  took : Took r r' (c0 ++ c)
  head_enc : QuicSpec.VarintsEnc [x.head.largest.value.val, x.head.delay.value.val,
    x.head.count.value.val, x.head.first_range.value.val] (octs c0)
  len_eq : rs.length = x.head.count.value.val
  ranges_enc : QuicSpec.VarintsEnc (rs.flatMap fun y => [y.gap, y.len]) (octs c)
  span_eq : c = spanBytes r.bytes x.ranges.span
  not_neg : ¬ QuicSpec.AckNegative x.head.largest.value.val x.head.first_range.value.val rs

/-- Octet slices of an ACK-ECN frame body. -/
structure AckEcnSlices where
  c0 : List U8
  c : List U8
  c2 : List U8

/-- Output facts of `AckEcn::read_from`. -/
structure AckEcnTook (r r' : quic.wire.Reader) (x : quic.AckEcn)
    (s : AckEcnSlices) (rs : List QuicSpec.AckRange) : Prop where
  took : Took r r' (s.c0 ++ s.c ++ s.c2)
  head_enc : QuicSpec.VarintsEnc [x.ack.head.largest.value.val, x.ack.head.delay.value.val,
    x.ack.head.count.value.val, x.ack.head.first_range.value.val] (octs s.c0)
  len_eq : rs.length = x.ack.head.count.value.val
  ranges_enc : QuicSpec.VarintsEnc (rs.flatMap fun y => [y.gap, y.len]) (octs s.c)
  span_eq : s.c = spanBytes r.bytes x.ack.ranges.span
  not_neg : ¬ QuicSpec.AckNegative x.ack.head.largest.value.val x.ack.head.first_range.value.val rs
  ecn_enc : QuicSpec.VarintsEnc [x.counts.ect0.value.val, x.counts.ect1.value.val,
    x.counts.ce.value.val] (octs s.c2)

theorem max_stream_count_eq : quic.MAX_STREAM_COUNT = (1#u64 <<< 60#i32) := by
  unfold quic.MAX_STREAM_COUNT; rfl

theorem took_ok {r r' : quic.wire.Reader} {c : List U8} (h : Ok' r) (t : Took r r' c) :
    Ok' r' := by
  obtain ⟨_, h2⟩ := h
  exact ⟨by rw [t.end_eq]; exact t.at_le, by rw [t.end_eq, t.bytes]; exact h2⟩

theorem took_trans {r r1 r2 : quic.wire.Reader} {c1 c2 : List U8} (t1 : Took r r1 c1)
    (t2 : Took r1 r2 c2) : Took r r2 (c1 ++ c2) :=
  Took.mk (t2.bytes.trans t1.bytes) (t2.end_eq.trans t1.end_eq)
    (by rw [t2.at_eq, t1.at_eq, List.length_append]; omega)
    (by rw [← t1.end_eq]; exact t2.at_le)
    (by rw [t1.window_eq, t2.window_eq, List.append_assoc])

theorem took_nil (r : quic.wire.Reader) (h : Ok' r) : Took r r [] :=
  Took.mk rfl rfl (by simp) h.1 (by simp)

theorem took_of_adv {r r' : quic.wire.Reader} {k : Nat} (h : Ok' r) (a : Adv r r' k) :
    Took r r' ((window r).take k) := by
  have hw := window_adv a
  have hl := window_length r h
  have ha := a.at_eq
  have hle := a.at_le
  exact Took.mk a.bytes a.end_eq
    (by rw [List.length_take, hl]; omega)
    hle
    (by rw [hw, List.take_append_drop])

/-- The octets taken are the octets of `r.bytes` from `r.at` on. -/
theorem took_bytes {r r' : quic.wire.Reader} {c : List U8} (h : Ok' r) (t : Took r r' c) :
    c = (r.bytes.val.drop r.at.val).take c.length := by
  have hw := t.window_eq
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
      rw [t.window_eq] at hc
      rw [← List.append_cancel_right hc] at henc
      exact (encodes_octs _ _).2 henc
    · have hl := window_length r h
      have ha := a.at_eq
      have hle := a.at_le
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
      | .Ok o => ∃ hd d, OctetsTook r r' o hd d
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
        obtain ⟨hle, hadv, hst, hend⟩ := hres2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        have t2 := took_of_adv h1 hadv
        have hl1 := window_length r1 h1
        refine ⟨c, (window r1).take (UScalar.cast .Usize v.value).val,
          OctetsTook.mk (took_trans t1 t2) ?_ ?_ hcl ?_⟩
        · rw [List.length_take, hl1, hcu, Nat.min_eq_left (by omega)]
          exact henc
        · simp only [window, hst, hend, hadv.at_eq, List.take_take, t1.bytes]
          rw [Nat.min_eq_left (by omega)]
          congr 1
          omega
        · rw [hst, hend, hadv.at_eq]; omega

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
      | .Ok x => ∃ v1 v2 c, TwoTook r r' mk x v1 v2 c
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
      exact ⟨v1, v2, c1 ++ c2, TwoTook.mk rfl (took_trans t1 t2) (varints_cons e1 (varints_one e2))⟩

theorem stopSending_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.error_code.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.StopSending.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h quic.StopSending.mk)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, htt⟩ := hres
    have heq := htt.eq
    subst heq
    exact ⟨c, htt.took, htt.enc⟩

theorem streamLimit_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.stream.value.val, x.value.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.StreamLimit.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h quic.StreamLimit.mk)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, htt⟩ := hres
    have heq := htt.eq
    subst heq
    exact ⟨c, htt.took, htt.enc⟩

theorem ackRange_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.AckRange.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ c, Took r r' c ∧
          QuicSpec.VarintsEnc [x.gap.value.val, x.len.value.val] (octs c)
      | .Err _ => True ⦄ := by
  unfold quic.AckRange.Insts.Fictionet_proto_quicQuicWireWire.read_from
  apply spec_mono (two_took r h quic.AckRange.mk)
  rintro ⟨res, r'⟩ hres
  cases res with
  | Err e => trivial
  | Ok x =>
    obtain ⟨v1, v2, c, htt⟩ := hres
    have heq := htt.eq
    subst heq
    exact ⟨c, htt.took, htt.enc⟩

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
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, max_stream_count_eq]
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
      | .Ok x => ∃ a d, BytesBodyTook r r' [x.error_code.value.val, x.frame_type.value.val]
          x.reason.data a d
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
        obtain ⟨hd, d, ho⟩ := hres
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨c1 ++ c2 ++ hd, d, BytesBodyTook.mk ?_ ?_ ?_⟩
        · have := took_trans t1 (took_trans t2 ho.took)
          simpa [List.append_assoc] using this
        · exact varints_octets (vs := [_, _]) (varints_cons e1 (varints_one e2)) ho.enc
        · rw [ho.data_eq, spanBytes, t2.bytes, t1.bytes]

theorem applicationClose_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.ApplicationClose.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, BytesBodyTook r r' [x.error_code.value.val] x.reason.data a d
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
      obtain ⟨hd, d, ho⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      refine ⟨c1 ++ hd, d, BytesBodyTook.mk ?_ ?_ ?_⟩
      · have := took_trans t1 ho.took
        simpa [List.append_assoc] using this
      · exact varints_octets (vs := [_]) (varints_one e1) ho.enc
      · rw [ho.data_eq, spanBytes, t1.bytes]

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
      | .Ok x => ∃ a d, BytesBodyTook r r' [x.offset.value.val] x.data.data a d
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
      obtain ⟨hd, d, ho⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with crypto_check_ok as ⟨res3⟩
      cases res3 with
      | Err e => err_case
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        refine ⟨c1 ++ hd, d, BytesBodyTook.mk ?_ ?_ ?_⟩
        · have := took_trans t1 ho.took
          simpa [List.append_assoc] using this
        · exact varints_octets (vs := [_]) (varints_one e1) ho.enc
        · rw [ho.data_eq, spanBytes, t1.bytes]

theorem newToken_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ a d, BytesBodyTook r r' [] x.token.data a d
      | .Err _ => True ⦄ := by
  unfold quic.NewToken.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with octets_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok o =>
    obtain ⟨hd, d, ho⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      fictionet_codec.parse.Span.is_empty]
    split
    · simp
    · simp only [spec_ok]
      refine ⟨hd, d, BytesBodyTook.mk ho.took ?_ ho.data_eq⟩
      simp only [List.nil_append, List.length_map]
      exact varints_one ho.enc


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
    quic.read_ranges_loop reader low left none ⦃ res =>
      let (s, a, e, failed) := res
      match failed with
      | none => ∃ (c : List U8) (rs : List QuicSpec.AckRange),
          RangesTook reader (quic.wire.Reader.mk s a e) low n c rs
      | some _ => True ⦄ := by
  induction n with
  | zero =>
    intro reader low left hl h
    have : left = 0#u64 := by scalar_tac
    subst this
    rw [ranges_loop_stop, spec_ok]
    exact ⟨[], [], RangesTook.mk (took_nil reader h) rfl .nil (by simp [QuicSpec.ackFollowing])⟩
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
    | Ok x =>
      obtain ⟨c1, t1, e1⟩ := hres
      simp only
      step with range_low_spec low x as ⟨res2, h2⟩
      cases res2 with
      | Err e =>
        simp only [ranges_loop_stop, spec_ok]
      | Ok next =>
        simp only
        obtain ⟨hle, hnext⟩ := h2
        step as ⟨left1, hleft1⟩
        apply spec_mono (ih r1 next left1 (by omega) (took_ok h t1))
        rintro ⟨s, a, e, failed⟩ hf
        dsimp only at hf ⊢
        cases failed with
        | some _ => trivial
        | none =>
          obtain ⟨c, rs, hrt⟩ := hf
          refine ⟨c1 ++ c, ⟨x.gap.value.val, x.len.value.val⟩ :: rs,
            RangesTook.mk (took_trans t1 hrt.took) (by simp [hrt.len_eq]) ?_ ?_⟩
          · rw [List.flatMap_cons, List.map_append]
            exact varints_append e1 hrt.enc
          · intro iv hiv
            simp only [QuicSpec.ackFollowing, List.mem_cons] at hiv
            rcases hiv with rfl | hiv
            · simp only
              omega
            · have hcast : ((low.val : Int) - (x.gap.value.val : Int) - 2 -
                  (x.len.value.val : Int)) = (next.val : Int) := by omega
              rw [hcast] at hiv
              exact hrt.nonneg iv hiv

theorem read_ranges_spec (reader : quic.wire.Reader) (count low : U64) (h : Ok' reader) :
    quic.read_ranges reader count low ⦃ res r' =>
      match res with
      | .Ok _ => ∃ (c : List U8) (rs : List QuicSpec.AckRange),
          RangesTook reader r' low count.val c rs
      | .Err _ => True ⦄ := by
  unfold quic.read_ranges
  apply spec_bind (ranges_loop_spec count.val reader low count rfl h)
  rintro ⟨s, a, e, failed⟩ hf
  dsimp only at hf
  cases failed with
  | none =>
    change WP.spec (ok (core.result.Result.Ok (), quic.wire.Reader.mk s a e)) _
    rw [spec_ok]
    simpa using hf
  | some err =>
    change WP.spec (ok (core.result.Result.Err err, quic.wire.Reader.mk s a e)) _
    rw [spec_ok]
    exact trivial

theorem ack_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ (c0 c : List U8) (rs : List QuicSpec.AckRange), AckTook r r' x c0 c rs
      | .Err _ => True ⦄ := by
  unfold quic.Ack.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with ackHead_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok hd =>
    obtain ⟨c0, t0, e0, hfirst⟩ := hres
    have h1 := took_ok h t0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, reader_at_eq]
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
        obtain ⟨c, rs, hrt⟩ := h3
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
          list_new_eq, spec_ok]
        refine ⟨c0, c, rs, AckTook.mk (took_trans t0 hrt.took) e0 hrt.len_eq hrt.enc ?_ ?_⟩
        · have hb := took_bytes h1 hrt.took
          simp only [spanBytes]
          conv_lhs => rw [hb]
          rw [t0.bytes, hrt.took.at_eq]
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
            have := hrt.nonneg iv hiv
            omega

theorem ackEcn_took (r : quic.wire.Reader) (h : Ok' r) :
    quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.read_from r ⦃ res r' =>
      match res with
      | .Ok x => ∃ (s : AckEcnSlices) (rs : List QuicSpec.AckRange),
          AckEcnTook r r' x s rs
      | .Err _ => True ⦄ := by
  unfold quic.AckEcn.Insts.Fictionet_proto_quicQuicWireWire.read_from
  step with ack_took r h as ⟨res, r1, hres⟩
  cases res with
  | Err e => err_case
  | Ok a =>
    obtain ⟨c0, c, rs, ha⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with ecnCounts_took r1 (took_ok h ha.took) as ⟨res, r2, hres⟩
    cases res with
    | Err e => err_case
    | Ok ec =>
      obtain ⟨c2, t2, e2⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      exact ⟨AckEcnSlices.mk c0 c c2, rs, AckEcnTook.mk (took_trans ha.took t2) ha.head_enc
        ha.len_eq ha.ranges_enc ha.span_eq ha.not_neg e2⟩

end QuicFrameFacts
