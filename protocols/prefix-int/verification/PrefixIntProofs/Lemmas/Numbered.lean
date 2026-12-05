module

public import PrefixIntProofs.Lemmas.Top

@[expose] public section

/-! # The flag bits, and the prefix size as a number

More top theorems against `PrefixIntProtoSpec` alone. HPACK and QPACK name
the prefix size of each integer as a number and hand the encoder the
enclosing representation's flag bits. These theorems state the translated
reader and writer in those terms:

* `encode_flags_rfc`: every flag value `FlagsFit` allows, placed above the
  prefix, is accepted by `PutInteger::new`, and the writer emits an encoding
  `EncoderMay` allows with exactly those flags: the RFC's own encoding.
* `encode_at_rfc`: for every number `PrefixSize.Valid` allows, the writer's
  output meets `EncoderMayAt` at that number.
* `decode_at_rfc`: for every number `PrefixSize.Valid` allows, a value the
  reader reports comes from exactly the octets it took, which meet
  `RepresentsAt` at that number and `RepresentsShape` (Section 5.1, Figures 2
  and 3, case by case), within the reader's limits. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt

namespace PrefixIntRefines

/-- A decoder that reports a value read it from a representation at the
start of its input, within its limits. -/
theorem value_has_rep {N : PrefixSize} {L : Limits} {input : List UInt8} {v u : Nat}
    (h : DecoderMust N L input (.value v u)) :
    ∃ rep rest, input = rep ++ rest ∧ Represents N rep v ∧ Within L rep v ∧ rep.length = u := by
  by_cases hr : HasRep N input
  · obtain ⟨rep, v', rest, he, hrep⟩ := hr
    have hc := h.1 rep v' rest he hrep
    by_cases hw : Within L rep v'
    · have := hc.1 hw
      simp only [Outcome.value.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rep, rest, he, hrep, hw, rfl⟩
    · cases hc.2 hw
  · have hn := h.2 hr
    by_cases hx : ∃ ext v, Represents N (input ++ ext) v ∧ Within L (input ++ ext) v
    · cases hn.1 hx
    · have hall : ∀ ext v, Represents N (input ++ ext) v → ¬ Within L (input ++ ext) v :=
        fun ext v hrep hw => hx ⟨ext, v, hrep, hw⟩
      cases hn.2 hall

/-- RFC 7541 Section 5.1, the encoder's flag bits. For every flag value
`FlagsFit` allows, the octet holding it above the prefix exists, and
`PutInteger::new` accepts it; emitted into room for the encoding, the writer
writes an encoding `EncoderMay` allows for the value with exactly those
flags, the RFC's own encoding `rfcEncode`. -/
theorem encode_flags_rfc (N : PrefixSize) (p : U8) (hp : p.val = N.n) (value : U64) (f : Nat)
    (hf : FlagsFit N f) :
    ∃ flags : U8, flags.val = f * 2 ^ N.n ∧
    ∃ e, prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      ∀ out : Slice U8, (rfcEncode N f value.val).length ≤ out.val.length →
        ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
            ok ((n, true), e', out') ∧
          EncoderMay N f value.val ((out'.val.take n.val).map fun b => UInt8.ofNat b.val) ∧
          (out'.val.take n.val).map (fun b => UInt8.ofNat b.val) = rfcEncode N f value.val := by
  have hpos : 0 < 2 ^ N.n := Nat.two_pow_pos _
  have hfit : f * 2 ^ N.n < 2 ^ 8 := by
    have h8 : 2 ^ 8 = 2 ^ (8 - N.n) * 2 ^ N.n := by
      rw [← Nat.pow_add]; congr 1; have := N.le_eight; omega
    rw [h8]
    exact Nat.mul_lt_mul_of_pos_right hf hpos
  let flags : U8 := ⟨BitVec.ofNat 8 (f * 2 ^ N.n)⟩
  have hval : flags.val = f * 2 ^ N.n := by
    show (BitVec.ofNat 8 (f * 2 ^ N.n)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hfit
  have hmod : flags.val % 2 ^ N.n = 0 := by rw [hval]; exact Nat.mul_mod_left _ _
  have hdiv : flags.val / 2 ^ N.n = f := by rw [hval]; exact Nat.mul_div_cancel _ hpos
  obtain ⟨-, hgood⟩ := encode_rfc N p hp flags value
  obtain ⟨e, he, hall⟩ := hgood hmod
  refine ⟨flags, hval, e, he, fun out hroom => ?_⟩
  rw [← hdiv] at hroom
  obtain ⟨n, e', out', hem, hmay, -, hb⟩ := hall out hroom
  rw [hdiv] at hmay hb
  exact ⟨n, e', out', hem, hmay, hb⟩

/-- RFC 7541 Section 5.1 with the prefix size given as a number. For every
number `PrefixSize.Valid` allows and every flag bits clear of the prefix,
`PutInteger::new` accepts them, and the writer, emitted into room for the
encoding, writes an encoding `EncoderMayAt` allows at that number. -/
theorem encode_at_rfc (p : U8) (hv : PrefixSize.Valid p.val) (flags : U8)
    (hf : flags.val % 2 ^ p.val = 0) (value : U64) :
    ∃ e, prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      ∀ out : Slice U8,
        (rfcEncode (PrefixSize.ofValid hv) (flags.val / 2 ^ p.val) value.val).length ≤
          out.val.length →
        ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
            ok ((n, true), e', out') ∧
          EncoderMayAt p.val (flags.val / 2 ^ p.val) value.val
            ((out'.val.take n.val).map fun b => UInt8.ofNat b.val) := by
  obtain ⟨-, hgood⟩ := encode_rfc (PrefixSize.ofValid hv) p rfl flags value
  obtain ⟨e, he, hall⟩ := hgood hf
  refine ⟨e, he, fun out hroom => ?_⟩
  obtain ⟨n, e', out', hem, hmay, -, -⟩ := hall out hroom
  exact ⟨n, e', out', hem, hv, hmay⟩

/-- RFC 7541 Section 5.1 with the prefix size given as a number, decoding.
For every number `PrefixSize.Valid` allows, limits and input slice, a reader
made by `with_limits` and given the slice with `run` that reports a value
through `next` took exactly a representation of that value: the octets it
took meet `RepresentsAt` at that number and `RepresentsShape`, and are
within the limits. -/
theorem decode_at_rfc (p : U8) (hv : PrefixSize.Valid p.val) (mv : U64) (mo : Usize)
    (input : Slice U8) :
    ∃ s0, prefix_int.Integer.with_limits p mv mo = ok s0 ∧
    ∃ n s1, prefix_int.Integer.Insts.Fictionet_codecParseBytewise.run s0 input = ok (n, s1) ∧
    ∃ o s2, prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1 = ok (o, s2) ∧
      ∀ v : U64, o = some (.Ok (.Last v)) →
        RepresentsAt p.val ((input.val.take n.val).map fun b => UInt8.ofNat b.val) v.val ∧
        RepresentsShape (PrefixSize.ofValid hv)
          ((input.val.take n.val).map fun b => UInt8.ofNat b.val) v.val ∧
        Within ⟨mv.val, mo.val⟩ ((input.val.take n.val).map fun b => UInt8.ofNat b.val) v.val := by
  obtain ⟨s0, h0, n, s1, hrun, o, s2, hnext, hm⟩ :=
    decode_rfc (PrefixSize.ofValid hv) p rfl mv mo input
  refine ⟨s0, h0, n, s1, hrun, o, s2, hnext, fun v hv' => ?_⟩
  subst hv'
  obtain ⟨rep, rest, he, hrep, hw, hl⟩ := value_has_rep hm
  have htake : (input.val.take n.val).map (fun b => UInt8.ofNat b.val) = rep := by
    rw [List.map_take, he, ← hl, List.take_left]
  rw [htake]
  exact ⟨⟨hv, hrep⟩, (represents_iff_shape _ rep v.val).1 hrep, hw⟩

end PrefixIntRefines
