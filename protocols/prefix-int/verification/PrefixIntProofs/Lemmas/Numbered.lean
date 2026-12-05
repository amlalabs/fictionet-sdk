module

public import PrefixIntProofs.Lemmas.Top

@[expose] public section

/-! # The flag bits, and the prefix size as a number

More top theorems against `PrefixIntProtoSpec` alone. HPACK and QPACK name
the prefix size of each integer as a number and hand the encoder the
enclosing representation's flag bits. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-- Named witness that a decoded value comes from a prefix representation within limits. -/
structure ValueRepWitness (N : PrefixSize) (L : Limits) (input : List UInt8) (v u : Nat) where
  rep : List UInt8
  rest : List UInt8
  eq : input = rep ++ rest
  represents : Represents N rep v
  within : Within L rep v
  lenEq : rep.length = u

/-- A decoder that reports a value read it from a representation at the
start of its input, within its limits. -/
theorem value_has_rep_witness {N : PrefixSize} {L : Limits} {input : List UInt8} {v u : Nat}
    (h : DecoderMust N L input (.value v u)) :
    Nonempty (ValueRepWitness N L input v u) := by
  by_cases hr : HasRep N input
  · rcases hr with ⟨rep, v', rest, hr'⟩
    have hc := h.1 rep v' rest hr'.1 hr'.2
    by_cases hw : Within L rep v'
    · have := hc.1 hw
      simp only [Outcome.value.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨{ rep := rep, rest := rest, eq := hr'.1, represents := hr'.2, within := hw, lenEq := rfl }⟩
    · cases hc.2 hw
  · have hn := h.2 hr
    by_cases hx : ∃ ext v, Represents N (input ++ ext) v ∧ Within L (input ++ ext) v
    · cases hn.1 hx
    · have hall : ∀ ext v, Represents N (input ++ ext) v → ¬ Within L (input ++ ext) v :=
        fun ext v hrep hw => hx ⟨ext, v, hrep, hw⟩
      cases hn.2 hall

/-- RFC 7541 Section 5.1, the encoder's flag bits. -/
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
  obtain ⟨er⟩ := (encode_rfc_run N p hp flags value).2 hmod
  exists flags
  refine ⟨hval, er.enc, er.call, fun out hroom => ?_⟩
  rw [← hdiv] at hroom
  obtain ⟨em⟩ := er.emit out hroom
  have hmay := em.allowed
  have hb := em.bytesEq
  rw [hdiv] at hmay hb
  exists em.written, em.enc, em.out'
  exact ⟨em.call, hmay, hb⟩

/-- RFC 7541 Section 5.1 with the prefix size given as a number. -/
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
  obtain ⟨er⟩ := (encode_rfc_run (PrefixSize.ofValid hv) p rfl flags value).2 hf
  refine ⟨er.enc, er.call, fun out hroom => ?_⟩
  obtain ⟨em⟩ := er.emit out hroom
  exists em.written, em.enc, em.out'
  exact ⟨em.call, ⟨hv, em.allowed⟩⟩

/-- RFC 7541 Section 5.1 with the prefix size given as a number, decoding. -/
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
  obtain ⟨d⟩ := decode_rfc_run (PrefixSize.ofValid hv) p rfl mv mo input
  exists d.s0
  refine ⟨d.init, ?_⟩
  exists d.taken, d.s1
  refine ⟨d.run, ?_⟩
  refine ⟨d.out, d.s2, d.next, fun v hv' => ?_⟩
  have hm := d.must
  rw [hv'] at hm
  obtain ⟨w⟩ := value_has_rep_witness hm
  have htake : (input.val.take d.taken.val).map (fun b => UInt8.ofNat b.val) = w.rep := by
    have h1 := w.eq
    have h2 := w.lenEq
    have htake' : ∀ n, w.rep.length = n → (w.rep ++ w.rest).take n = w.rep := by
      rintro _ rfl; exact List.take_left
    rw [List.map_take]
    exact (congrArg (List.take d.taken.val) h1).trans (htake' d.taken.val h2)
  rw [htake]
  exact ⟨⟨hv, w.represents⟩, (represents_iff_shape _ w.rep v.val).1 w.represents, w.within⟩

end PrefixIntRefines
