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
  obtain ⟨n, s1, h, _, hn, hf0, hstop⟩ := run_loop_feed r _ s 0#usize (by simp) rfl
  refine ⟨n, s1, h, hn, ?_⟩
  have hsplit : r.val = r.val.take n.val ++ r.val.drop n.val := (List.take_append_drop _ _).symm
  have hf : feed fullF byteF s (r.val.take n.val) = (s1, []) := by simpa using hf0
  conv => lhs; rw [hsplit]
  rw [feed_append fullF byteF s s1 _ _ hf]
  rcases hstop with he | hfull
  · have : r.val.drop n.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]; rfl
  · exact feed_full fullF byteF s1 _ hfull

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
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp mv mo
  obtain ⟨n, s1, hrun, hn, hfeed⟩ := run_feed s0 input
  refine ⟨s0, h0, n, s1, hrun, ?_⟩
  obtain ⟨hsuf, o, s2, hnext, out, hout, hmust⟩ := decode_from N p hp mv mo s0 hinv input.val
  rw [hfeed] at hnext hout
  refine ⟨o, s2, hnext, ?_⟩
  have hused : input.val.length - (input.val.drop n.val).length = n.val := by
    simp only [List.length_drop]; omega
  rw [hused] at hout
  change DecoderMust N (lim mv mo) (input.val.map oct) out at hmust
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
  obtain ⟨hbad, hgood⟩ := encode_refines N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨e, he, hmay, hmin, hb⟩ := hgood h0
  refine ⟨e, he, fun out hroom => ?_⟩
  obtain ⟨n, e', out', hem, hw⟩ := emit_whole e out (by rw [hb]; exact hroom)
  refine ⟨n, e', out', hem, ?_, ?_, ?_⟩
  · change EncoderMay N _ _ ((out'.val.take n.val).map oct)
    rw [hw]; exact hmay
  · change IsMinimal ((out'.val.take n.val).map oct)
    rw [hw]; exact hmin
  · change (out'.val.take n.val).map oct = _
    rw [hw, hb]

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
  obtain ⟨-, hgood⟩ := encode_rfc N p hp flags value
  obtain ⟨e, he, hall⟩ := hgood hf
  obtain ⟨n, e', out', hem, hmay, -, hb⟩ := hall out (by rw [hflen]; exact hroom)
  refine ⟨e, he, n, e', out', hem, ?_⟩
  obtain ⟨hnew, -⟩ := qpack_rfc N p
  obtain ⟨s0, h0, n', s1, hrun, o, s2, hnext, hmatch⟩ :=
    decode_rfc N p hp core.num.U64.MAX prefix_int.MAX_BYTES out'
  refine ⟨s0, hnew.trans h0, n', s1, hrun, ?_⟩
  have hsplit : out'.val.map (fun b => UInt8.ofNat b.val) =
      (out'.val.take n.val).map (fun b => UInt8.ofNat b.val) ++
        (out'.val.drop n.val).map (fun b => UInt8.ofNat b.val) := by
    rw [← List.map_append, List.take_append_drop]
  have hmax : (core.num.U64.MAX).val = 2 ^ 64 - 1 := u64_max_val
  have hwithin : Within ⟨core.num.U64.MAX.val, prefix_int.MAX_BYTES.val⟩
      ((out'.val.take n.val).map fun b => UInt8.ofNat b.val) value.val := by
    refine ⟨by rw [hmax]; have := value.hmax; scalar_tac, ?_⟩
    rw [hb, hflen]
    have := rfcEncode_u64_length N value.val (by have := value.hmax; scalar_tac)
    show _ ≤ prefix_int.MAX_BYTES.val
    rw [prefix_int.MAX_BYTES]; simpa using this
  have hlen : ((out'.val.take n.val).map fun b => UInt8.ofNat b.val).length = n.val := by
    have := emit_spec e out
    obtain ⟨n2, d2, e2, o2, h2, hn2, hl2, _⟩ := this
    rw [hem] at h2
    simp only [ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨⟨rfl, -⟩, -, rfl⟩ := h2
    simp only [List.length_map, List.length_take]; omega
  have hvalue : ∀ {x : Outcome}, DecoderMust N ⟨core.num.U64.MAX.val, prefix_int.MAX_BYTES.val⟩
      (out'.val.map fun b => UInt8.ofNat b.val) x → x = .value value.val n.val := by
    intro x hx
    rw [hsplit] at hx
    have := (hx.1 _ value.val _ rfl hmay.1).1 hwithin
    rw [hlen] at this; exact this
  rcases o with _ | (f | err)
  · cases hvalue hmatch
  · rcases f with v | v
    · exact hmatch.elim
    · have h := hvalue hmatch
      simp only [Outcome.value.injEq] at h
      obtain ⟨hv, hm⟩ := h
      have : v = value := UScalar.val_eq_imp _ _ hv
      subst this
      exact ⟨s2, hnext, UScalar.val_eq_imp _ _ hm⟩
  · rcases err with _ | _ | _
    · cases hvalue hmatch
    · exact hmatch.elim
    · exact hmatch.elim

end PrefixIntRefines
