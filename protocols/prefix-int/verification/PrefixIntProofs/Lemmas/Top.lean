module

public import PrefixIntProofs.Lemmas.Reader
public import PrefixIntProofs.Lemmas.Writer
public import PrefixIntProofs.Lemmas.Qpack
public import PrefixIntProofs.Lemmas.Interface

@[expose] public section

/-! # The top theorems, stated against the RFC spec alone

Each statement names only translated functions and the definitions of
`PrefixIntProtoSpec` (RFC 7541 Section 5.1, RFC 9204 Section 4.1.1). The
octets the translation handles are `U8`; the spec's are `UInt8`; the map
between them, `fun b => UInt8.ofNat b.val`, is written in each statement.
The proofs use the lemmas of the other `Refines` modules. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open CodecInputProofs
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-- `run` over a slice is `feed` over all of it. -/
theorem run_feed (s : prefix_int.Integer) (r : Slice U8) :
    ∃ n s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run s r = ok (n, s1) ∧
      n.val ≤ r.val.length ∧ feed fullF byteF s r.val = (s1, r.val.drop n.val) := by
  obtain ⟨n, s1, hrec⟩ := run_loop_feed r _ s 0#usize (by simp) rfl
  exists n, s1
  refine ⟨hrec.call, hrec.leLen, ?_⟩
  have hsplit : r.val = r.val.take n.val ++ r.val.drop n.val := (List.take_append_drop _ _).symm
  have hf : feed fullF byteF s (r.val.take n.val) = (s1, []) := by simpa using hrec.fed
  conv => lhs; rw [hsplit]
  rw [feed_append fullF byteF s s1 _ _ hf]
  rcases hrec.stopped with he | hfull
  · have : r.val.drop n.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]; rfl
  · exact feed_full fullF byteF s1 _ hfull

/-- RFC requirement on `DecodeRun`'s output, with explicit constructors (no wildcard). -/
def DecodeMustOut (N : PrefixSize) (mv : U64) (mo : Usize) (input : Slice U8) (taken : Usize)
    (out : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error)) : Prop :=
  match out with
  | none => DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) .needMore
  | some (.Ok (.Last v)) =>
      DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) (.value v.val taken.val)
  | some (.Ok (.More _)) => False
  | some (.Err .Overflow) =>
      DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) .decodingError
  | some (.Err .Cut) => False
  | some (.Err .Flags) => False

/-- Named trace of decoding an input slice via `with_limits`, `run`, and `next`. -/
structure DecodeRun (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (input : Slice U8) where
  s0 : prefix_int.Integer
  taken : Usize
  s1 : prefix_int.Integer
  out : Option (core.result.Result (fictionet_codec.parse.Fed U64) prefix_int.Error)
  s2 : prefix_int.Integer
  init : prefix_int.Integer.with_limits p mv mo = ok s0
  run : prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run s0 input = ok (taken, s1)
  next : prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1 = ok (out, s2)
  must : DecodeMustOut N mv mo input taken out

theorem decode_rfc_run (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (input : Slice U8) : Nonempty (DecodeRun N p mv mo input) := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  have hrf := run_feed s0 input
  cases hrf with | intro n hrf =>
  cases hrf with | intro s1 hrf =>
  obtain ⟨hrun, hn, hfeed⟩ := hrf
  obtain ⟨o, s2, out, hdec⟩ := decode_from_effect N p hp mv mo s0 hinv input.val
  have hnext := hdec.next
  have hout := hdec.outcomeEq
  have hmust := hdec.must
  rw [hfeed] at hnext hout
  have hused : input.val.length - (input.val.drop n.val).length = n.val := by
    simp only [List.length_drop]; omega
  rw [hused] at hout
  change DecoderMust N (lim mv mo) (input.val.map oct) out at hmust
  refine ⟨{
    s0 := s0
    taken := n
    s1 := s1
    out := o
    s2 := s2
    init := h0
    run := hrun
    next := hnext
    must := ?_
  }⟩
  rcases o with _ | (f | e)
  · simp only [outcome, Option.some.injEq] at hout
    subst hout; exact hmust
  · rcases f with v | v
    · simp [outcome] at hout
    · simp only [outcome, Option.some.injEq] at hout
      subst hout; exact hmust
  · rcases e with _ | _ | _
    · simp only [outcome, Option.some.injEq] at hout
      subst hout; exact hmust
    · simp [outcome] at hout
    · simp [outcome] at hout

/-- RFC 7541 Section 5.1 and Section 7.4, decoding. For every prefix size,
limits and input slice, a reader made by `with_limits` and given the slice
with `run` reports, through `next`, what `DecoderMust` requires: the value
and the length of its representation, a request for more octets, or the
decoding error. -/
theorem decode_rfc (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (input : Slice U8) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
    ∃ n s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run s0 input = ok (n, s1) ∧
    ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1 = ok (o, s2) ∧
      match o with
      | none => DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) .needMore
      | some (.Ok (.Last v)) =>
          DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) (.value v.val n.val)
      | some (.Err .Overflow) =>
          DecoderMust N ⟨mv.val, mo.val⟩ (input.val.map fun b => UInt8.ofNat b.val) .decodingError
      | _ => False := by
  obtain ⟨d⟩ := decode_rfc_run N p hp mv mo input
  exists d.s0
  refine ⟨d.init, ?_⟩
  exists d.taken, d.s1
  refine ⟨d.run, ?_⟩
  exists d.out, d.s2
  refine ⟨d.next, ?_⟩
  have hmatch := d.must
  rcases hdo : d.out with _ | (f | e)
  · rw [hdo] at hmatch; exact hmatch
  · rcases f with v | v
    · rw [hdo] at hmatch; exact hmatch
    · rw [hdo] at hmatch; exact hmatch
  · rcases e with _ | _ | _
    · rw [hdo] at hmatch; exact hmatch
    · rw [hdo] at hmatch; exact hmatch
    · rw [hdo] at hmatch; exact hmatch

/-- Named emit result of `encode_rfc` when the buffer holds the encoding. -/
structure EncodeEmitRun (N : PrefixSize) (flags : U8) (value : U64)
    (e : prefix_int.PutInteger) (out : Slice U8) where
  written : Usize
  enc : prefix_int.PutInteger
  out' : Slice U8
  call : prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out = ok ((written, true), enc, out')
  writtenLe : written.val ≤ out.val.length
  lenEq : out'.val.length = out.val.length
  allowed : EncoderMay N (flags.val / 2 ^ N.n) value.val
    ((out'.val.take written.val).map fun b => UInt8.ofNat b.val)
  minimal : IsMinimal ((out'.val.take written.val).map fun b => UInt8.ofNat b.val)
  bytesEq : (out'.val.take written.val).map (fun b => UInt8.ofNat b.val) =
    rfcEncode N (flags.val / 2 ^ N.n) value.val

/-- Named result of `PutInteger::new` and emission into any large-enough buffer. -/
structure EncodeRun (N : PrefixSize) (p flags : U8) (value : U64) where
  enc : prefix_int.PutInteger
  call : prefix_int.PutInteger.new p flags value = ok (.Ok enc)
  emit : ∀ out : Slice U8, (rfcEncode N (flags.val / 2 ^ N.n) value.val).length ≤ out.val.length →
    Nonempty (EncodeEmitRun N flags value enc out)

theorem encode_rfc_run (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8) (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 → prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → Nonempty (EncodeRun N p flags value)) := by
  obtain ⟨hbad, hgood⟩ := encode_refines_effect N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨e, he⟩ := hgood h0
  refine ⟨{ enc := e, call := he.call, emit := fun out hroom => ?_ }⟩
  obtain ⟨n, e', out', ho⟩ := emit_whole_effect e out (by rw [he.bytesEq]; exact hroom)
  refine ⟨{
    written := n
    enc := e'
    out' := out'
    call := ho.call
    writtenLe := ho.writtenLe
    lenEq := ho.lenEq
    allowed := by change EncoderMay N _ _ ((out'.val.take n.val).map oct); rw [ho.written]; exact he.allowed
    minimal := by change IsMinimal ((out'.val.take n.val).map oct); rw [ho.written]; exact he.minimal
    bytesEq := by change (out'.val.take n.val).map oct = _; rw [ho.written, he.bytesEq]
  }⟩

/-- RFC 7541 Section 5.1, encoding. `PutInteger::new` refuses flag bits in
the prefix; otherwise, emitted into room for the encoding, it writes an
encoding `EncoderMay` allows for the value with those flag bits: the RFC's
own encoding, `rfcEncode`. -/
theorem encode_rfc (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8) (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 → prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e, prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      ∀ out : Slice U8, (rfcEncode N (flags.val / 2 ^ N.n) value.val).length ≤ out.val.length →
        ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
            ok ((n, true), e', out') ∧
          EncoderMay N (flags.val / 2 ^ N.n) value.val
            ((out'.val.take n.val).map fun b => UInt8.ofNat b.val) ∧
          IsMinimal ((out'.val.take n.val).map fun b => UInt8.ofNat b.val) ∧
          (out'.val.take n.val).map (fun b => UInt8.ofNat b.val) =
            rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
  obtain ⟨hbad, hgood⟩ := encode_rfc_run N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨er⟩ := hgood h0
  refine ⟨er.enc, er.call, fun out hroom => ?_⟩
  obtain ⟨em⟩ := er.emit out hroom
  exists em.written, em.enc, em.out'
  exact ⟨em.call, em.allowed, em.minimal, em.bytesEq⟩

/-- `PutInteger::size` is the length of the RFC's encoding of the value. -/
theorem size_rfc (N : PrefixSize) (p : U8) (hp : p.val = N.n) (value : U64) :
    ∃ n, prefix_int.PutInteger.size p value = ok n ∧ n.val = (rfcEncode N 0 value.val).length :=
  size_spec N p hp value

/-- RFC 9204 Section 4.1.1: `Integer::new` is `with_limits` at limits that
meet `QpackLimits`. -/
theorem qpack_rfc (N : PrefixSize) (p : U8) :
    prefix_int.Integer.new p = prefix_int.Integer.with_limits p core.num.U64.MAX prefix_int.MAX_BYTES ∧
    QpackLimits N ⟨core.num.U64.MAX.val, prefix_int.MAX_BYTES.val⟩ :=
  new_qpack N p

theorem rfcEncode_u64_length (N : PrefixSize) (v : Nat) (hv : v ≤ 2 ^ 64 - 1) :
    (rfcEncode N 0 v).length ≤ 11 := by
  have h : (rfcEncode N 0 (2 ^ 64 - 1)).length ≤ 11 := by
    clear hv
    obtain ⟨n, h1, h8⟩ := N
    have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert h1 h8; decide)
  have hm := rfcEncode_length_mono' N 0 hv
  omega

/-- The round trip. What the writer emits for any value, with any flag bits
outside the prefix, read back by a QPACK reader (`Integer::new`) gives the
value and takes exactly the octets written, whatever follows them in the
slice. -/
theorem roundtrip_rfc (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (hf : flags.val % 2 ^ N.n = 0) (value : U64) (out : Slice U8)
    (hroom : (rfcEncode N 0 value.val).length ≤ out.val.length) :
    ∃ e, prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
    ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, true), e', out') ∧
    ∃ s0, prefix_int.Integer.new p = ok s0 ∧
    ∃ m s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run s0 out' = ok (m, s1) ∧
    ∃ s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1 =
        ok (some (.Ok (.Last value)), s2) ∧ m = n := by
  have hflen : (rfcEncode N (flags.val / 2 ^ N.n) value.val).length =
      (rfcEncode N 0 value.val).length := rfcEncode_length_flags' N _ _ _
  obtain ⟨er⟩ := (encode_rfc_run N p hp flags value).2 hf
  obtain ⟨em⟩ := er.emit out (by rw [hflen]; exact hroom)
  obtain ⟨hnew, -⟩ := qpack_rfc N p
  obtain ⟨d⟩ := decode_rfc_run N p hp core.num.U64.MAX prefix_int.MAX_BYTES em.out'
  have hsplit : em.out'.val.map (fun b => UInt8.ofNat b.val) =
      (em.out'.val.take em.written.val).map (fun b => UInt8.ofNat b.val) ++
        (em.out'.val.drop em.written.val).map (fun b => UInt8.ofNat b.val) := by
    rw [← List.map_append, List.take_append_drop]
  have hmax : (core.num.U64.MAX).val = 2 ^ 64 - 1 := u64_max_val
  have hwithin : Within ⟨core.num.U64.MAX.val, prefix_int.MAX_BYTES.val⟩
      ((em.out'.val.take em.written.val).map fun b => UInt8.ofNat b.val) value.val := by
    refine ⟨by rw [hmax]; have := value.hmax; scalar_tac, ?_⟩
    rw [em.bytesEq, hflen]
    have := rfcEncode_u64_length N value.val (by have := value.hmax; scalar_tac)
    show _ ≤ prefix_int.MAX_BYTES.val
    rw [max_bytes_val]; simpa using this
  have hlen : ((em.out'.val.take em.written.val).map fun b => UInt8.ofNat b.val).length = em.written.val := by
    simp only [List.length_map, List.length_take]
    have := em.writtenLe
    have := em.lenEq
    omega
  have hvalue : ∀ {x : Outcome}, DecoderMust N ⟨core.num.U64.MAX.val, prefix_int.MAX_BYTES.val⟩
      (em.out'.val.map fun b => UInt8.ofNat b.val) x → x = .value value.val em.written.val := by
    intro x hx
    rw [hsplit] at hx
    have := (hx.1 _ value.val _ rfl em.allowed.1).1 hwithin
    rw [hlen] at this; exact this
  exists er.enc
  refine ⟨er.call, ?_⟩
  exists em.written, em.enc, em.out'
  refine ⟨em.call, ?_⟩
  exists d.s0
  refine ⟨hnew.trans d.init, ?_⟩
  exists d.taken, d.s1
  refine ⟨d.run, ?_⟩
  have hmatch := d.must
  have hnext := d.next
  rcases hdo : d.out with _ | (f | err)
  · rw [hdo] at hmatch; cases hvalue hmatch
  · rcases f with v | v
    · rw [hdo] at hmatch; exact hmatch.elim
    · rw [hdo] at hmatch hnext
      have h := hvalue hmatch
      simp only [Outcome.value.injEq] at h
      obtain ⟨hv, hm⟩ := h
      have : v = value := UScalar.val_eq_imp _ _ hv
      subst this
      exact ⟨d.s2, hnext, UScalar.val_eq_imp _ _ hm⟩
  · rcases err with _ | _ | _
    · rw [hdo] at hmatch; cases hvalue hmatch
    · rw [hdo] at hmatch; exact hmatch.elim
    · rw [hdo] at hmatch; exact hmatch.elim

end PrefixIntRefines
