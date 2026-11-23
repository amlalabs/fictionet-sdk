import FictionetLayerIp
import IpProtoSpec
import Ipv4WriteFrag

/-! # IPv4 TX fragmentation against RFC 791 section 3.2

Proves that `fictionet_layer_ip::tx_frag::write_fragment_at` refines RFC 791
section 3.2 (`FictionetSpec.Ip.Ipv4Fragmentation` and `Ipv4MustNotFragment`):

* `tx_frag_rfc`: for any valid IPv4 header with `dont_fragment = false`, link
  `mtu ≥ 68`, payload of length `≤ 65515`, original encoded datagram `orig`,
  and scratch buffer `out` of length `≥ min mtu 65535`:
  there exist `n > 0` and `frags : List Ipv4Datagram` of length `n` such that
  calling `tx_frag.write_fragment_at` for every `i < n` succeeds with wire
  fragment `total` encoding `frags[i]` AND `Ipv4Fragmentation mtu.val orig frags`
  holds (concatenation equals `orig.payload`, every non-final fragment has
  `MF = true` and payload length a multiple of 8, final fragment has `MF = false`,
  each fragment fits `mtu`, offsets match cumulative 8-octet units, and all
  fields match `orig`).
* `tx_frag_df_refuses`: when `header.dont_fragment = true`,
  `tx_frag.write_fragment_at` returns `ok (none, out)` (RFC 791 section 3.2:
  DF forbids fragmentation).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerTxFrag

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem k_min_mtu : tx_frag.MIN_MTU = 68#usize := by unfold tx_frag.MIN_MTU; rfl

private theorem k_max_payload : tx_frag.MAX_PAYLOAD = ok 65515#usize := by
  unfold tx_frag.MAX_PAYLOAD ipv4.TOTAL_MAX ipv4.HEADER_MIN
  have h : (65535#usize : Usize) - 20#usize ⦃ x => x = 65515#usize ⦄ := by
    step as ⟨x, hx⟩; exact UScalar.eq_of_val_eq (by rw [hx]; rfl)
  obtain ⟨x, hx, rfl⟩ := ok_of_spec h
  exact hx

private theorem k_hdr_min : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl

private theorem k_total_max : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl

/-- Pure arithmetic chunk size for link MTU `mtu` (`≥ 68`). -/
def chunkOf (mtu : Nat) : Nat := ((min mtu 65535 - 20) / 8) * 8

/-- Pure arithmetic fragment count for `plen ≤ 65515` over `mtu ≥ 68`. -/
def countOf (plen mtu : Nat) : Nat :=
  if plen = 0 then 1
  else
    let c := chunkOf mtu
    if plen % c = 0 then plen / c else plen / c + 1

private theorem chunkOf_pos (mtu : Nat) (h : 68 ≤ mtu) : 48 ≤ chunkOf mtu ∧ chunkOf mtu ≤ 65512 ∧
    chunkOf mtu % 8 = 0 ∧ 20 + chunkOf mtu ≤ min mtu 65535 := by
  unfold chunkOf
  have : 68 ≤ min mtu 65535 ∧ min mtu 65535 ≤ 65535 := by omega
  omega

private theorem max_fragment_payload_spec (mtu : Usize) (h : 68 ≤ mtu.val) :
    tx_frag.max_fragment_payload mtu ⦃ c => c.val = chunkOf mtu.val ⦄ := by
  unfold tx_frag.max_fragment_payload
  rw [k_min_mtu, k_total_max, k_hdr_min]
  have hnlt : ¬ mtu < 68#usize := by scalar_tac
  simp only [hnlt, ↓reduceIte]
  obtain ⟨capped, hcap_eq, hcap_v⟩ : ∃ capped : Usize,
      (if mtu > 65535#usize then ok 65535#usize else ok mtu) = ok capped ∧
        capped.val = min mtu.val 65535 := by
    by_cases hgt : mtu > 65535#usize
    · refine ⟨65535#usize, by simp [hgt], ?_⟩
      have h1 : (65535#usize).val = 65535 := rfl
      have h2 : mtu.val > 65535 := by scalar_tac
      omega
    · refine ⟨mtu, by simp [hgt], ?_⟩
      have h1 : (65535#usize).val = 65535 := rfl
      have h2 : mtu.val ≤ 65535 := by scalar_tac
      omega
  rw [hcap_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  unfold chunkOf
  omega

private theorem fragment_count_spec (plen mtu : Usize) (hmtu : 68 ≤ mtu.val) (hpl : plen.val ≤ 65515) :
    tx_frag.fragment_count plen mtu ⦃ n => n.val = countOf plen.val mtu.val ⦄ := by
  unfold tx_frag.fragment_count
  rw [k_max_payload, bind_ok, k_min_mtu]
  have h1 : ¬ mtu < 68#usize := by scalar_tac
  have h2 : ¬ plen > 65515#usize := by scalar_tac
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hp0 : plen = 0#usize
  · simp only [hp0, ↓reduceIte, WP.spec_ok, countOf]
    rfl
  · simp only [hp0, ↓reduceIte]
    have hp0v : plen.val ≠ 0 := fun h => hp0 (UScalar.eq_of_val_eq h)
    step with max_fragment_payload_spec mtu hmtu as ⟨chunk, hchunk⟩
    have hcpos := chunkOf_pos mtu.val hmtu
    step as ⟨q, hq⟩
    step as ⟨r, hr⟩
    by_cases hr0 : r = 0#usize
    · simp only [hr0, ↓reduceIte, WP.spec_ok, countOf, hp0v]
      have hr0v : plen.val % chunkOf mtu.val = 0 := by
        rw [← hchunk, ← hr, hr0]; rfl
      simp [hr0v, hq, hchunk]
    · simp only [hr0, ↓reduceIte]
      have hq_lt : q.val < Usize.max := by
        have hle : q.val ≤ plen.val := by rw [hq]; exact Nat.div_le_self _ _
        have h32 : 4294967295 ≤ Usize.max := by scalar_tac
        omega
      step as ⟨q1, hq1⟩
      have hr0v : plen.val % chunkOf mtu.val ≠ 0 := by
        intro h; apply hr0; exact UScalar.eq_of_val_eq (by rw [hr, hchunk, h]; rfl)
      simp [countOf, hp0v, hr0v, hq1, hq, hchunk]

private theorem countOf_pos (plen mtu : Nat) (hmtu : 68 ≤ mtu) (hpl : plen ≤ 65515) :
    1 ≤ countOf plen mtu ∧ countOf plen mtu ≤ 1366 := by
  have hc := chunkOf_pos mtu hmtu
  unfold countOf
  dsimp only
  by_cases h0 : plen = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hdiv_le : plen / chunkOf mtu ≤ 1365 :=
      Nat.div_le_of_le_mul (by nlinarith)
    by_cases hmod : plen % chunkOf mtu = 0
    · simp only [hmod, ↓reduceIte]
      have hgec : chunkOf mtu ≤ plen := by
        by_contra hlt
        have : plen % chunkOf mtu = plen := Nat.mod_eq_of_lt (by omega)
        omega
      have hge1 : 1 ≤ plen / chunkOf mtu := Nat.div_pos hgec (by omega)
      omega
    · simp only [hmod, ↓reduceIte]
      exact ⟨Nat.le_add_left _ _, by omega⟩

private theorem countOf_bounds (plen mtu i : Nat) (hmtu : 68 ≤ mtu) (hpl : plen ≤ 65515)
    (hpos : 0 < plen) (hi : i < countOf plen mtu) :
    i * chunkOf mtu < plen ∧
    (i + 1 < countOf plen mtu ↔ plen - i * chunkOf mtu > chunkOf mtu) := by
  have hc := chunkOf_pos mtu hmtu
  have hmod_div : (plen / chunkOf mtu) * chunkOf mtu + plen % chunkOf mtu = plen := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod plen (chunkOf mtu)
  have hmod_lt := Nat.mod_lt plen (show 0 < chunkOf mtu by omega)
  have hsub_iff : plen - i * chunkOf mtu > chunkOf mtu ↔ plen > (i + 1) * chunkOf mtu := by
    have : (i + 1) * chunkOf mtu = i * chunkOf mtu + chunkOf mtu := by ring
    omega
  rw [hsub_iff]
  unfold countOf at hi ⊢
  simp only [show ¬ plen = 0 by omega, ↓reduceIte] at hi ⊢
  by_cases hmod : plen % chunkOf mtu = 0
  · simp only [hmod, ↓reduceIte] at hi ⊢
    constructor
    · have : (i + 1) * chunkOf mtu ≤ (plen / chunkOf mtu) * chunkOf mtu :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · constructor
      · intro hlt
        have : (i + 2) * chunkOf mtu ≤ (plen / chunkOf mtu) * chunkOf mtu :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · intro hgt
        by_contra hge
        have : (plen / chunkOf mtu) * chunkOf mtu ≤ (i + 1) * chunkOf mtu :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
  · simp only [hmod, ↓reduceIte] at hi ⊢
    have hmpos : 0 < plen % chunkOf mtu := by omega
    constructor
    · have : i * chunkOf mtu ≤ (plen / chunkOf mtu) * chunkOf mtu :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · constructor
      · intro hlt
        have : (i + 1) * chunkOf mtu ≤ (plen / chunkOf mtu) * chunkOf mtu :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · intro hgt
        by_contra hge
        have : (plen / chunkOf mtu + 1) * chunkOf mtu ≤ (i + 1) * chunkOf mtu :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith

/-- Specification of `tx_frag.plan_fragment` for valid `(plen, mtu, index)`. -/
theorem plan_fragment_spec (plen mtu index : Usize)
    (hmtu : 68 ≤ mtu.val) (hpl : plen.val ≤ 65515) (hi : index.val < countOf plen.val mtu.val) :
    tx_frag.plan_fragment plen mtu index ⦃ o =>
      ∃ plan, o = some plan ∧
        plan.data_start.val = index.val * chunkOf mtu.val ∧
        plan.offset_units.val * 8 = plan.data_start.val ∧
        plan.offset_units.val ≤ 8191 ∧
        plan.data_len.val =
          (if index.val + 1 < countOf plen.val mtu.val then chunkOf mtu.val
           else plen.val - index.val * chunkOf mtu.val) ∧
        plan.more_fragments = decide (index.val + 1 < countOf plen.val mtu.val) ∧
        plan.data_start.val + plan.data_len.val ≤ plen.val ∧
        (countOf plen.val mtu.val > 1 → 0 < plan.data_len.val) ∧
        (plan.more_fragments = true → plan.data_len.val % 8 = 0) ∧
        20 + plan.data_len.val ≤ min mtu.val 65535 ⦄ := by
  have hc := chunkOf_pos mtu.val hmtu
  unfold tx_frag.plan_fragment
  rw [k_max_payload, bind_ok, k_min_mtu]
  have h1 : ¬ mtu < 68#usize := by scalar_tac
  have h2 : ¬ plen > 65515#usize := by scalar_tac
  simp only [h1, h2, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hp0 : plen = 0#usize
  · have hp0v : plen.val = 0 := by rw [hp0]; rfl
    have hcnt0 : countOf 0 mtu.val = 1 := rfl
    have hcnt : countOf plen.val mtu.val = 1 := by rw [hp0v]; exact hcnt0
    have hi0v : index.val = 0 := by omega
    have hi0 : index = 0#usize := UScalar.eq_of_val_eq hi0v
    simp only [hp0, hi0, ↓reduceIte, WP.spec_ok]
    refine ⟨_, rfl, by simp, by simp, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hcnt0]
    · simp [hcnt0]
    · simp
    · rw [show (0#usize).val = 0 from rfl, hcnt0]; omega
    · simp
    · simp; omega
  · simp only [hp0, ↓reduceIte]
    have hp0v : 0 < plen.val := by
      have : plen.val ≠ 0 := fun h => hp0 (UScalar.eq_of_val_eq h); omega
    obtain ⟨hstart_lt, hmore_iff⟩ := countOf_bounds plen.val mtu.val index.val hmtu hpl hp0v hi
    step with max_fragment_payload_spec mtu hmtu as ⟨chunk, hchunk⟩
    step with fragment_count_spec plen mtu hmtu hpl as ⟨count, hcount⟩
    have hnge : ¬ index ≥ count := by scalar_tac
    simp only [hnge, ↓reduceIte]
    have hmul_le : index.val * chunk.val ≤ Usize.max := by
      rw [hchunk]
      have h32 : 4294967295 ≤ Usize.max := by scalar_tac
      omega
    step as ⟨start, hstart⟩
    step as ⟨rem, hrem⟩
    have hstartv : start.val = index.val * chunkOf mtu.val := by rw [hstart, hchunk]
    have hremv : rem.val = plen.val - index.val * chunkOf mtu.val := by rw [hrem, hstartv]
    obtain ⟨dlen, mf, hpair, hdlen_v, hmf_v⟩ : ∃ dlen mf,
        (if rem > chunk then ok (chunk, true) else ok (rem, false)) = ok (dlen, mf) ∧
        dlen.val = (if index.val + 1 < countOf plen.val mtu.val then chunkOf mtu.val
          else plen.val - index.val * chunkOf mtu.val) ∧
        mf = decide (index.val + 1 < countOf plen.val mtu.val) := by
      by_cases hgt : rem > chunk
      · have hgtv : rem.val > chunk.val := by scalar_tac
        rw [hremv, hchunk] at hgtv
        have hlt : index.val + 1 < countOf plen.val mtu.val := hmore_iff.mpr hgtv
        refine ⟨chunk, true, by simp [hgt], by simp [hlt, hchunk], by simp [hlt]⟩
      · have hlev : rem.val ≤ chunk.val := by scalar_tac
        rw [hremv, hchunk] at hlev
        have hnlt : ¬ index.val + 1 < countOf plen.val mtu.val := fun h => by
          have := hmore_iff.mp h; omega
        refine ⟨rem, false, by simp [hgt], by simp [hnlt, hremv], by simp [hnlt]⟩
    rw [hpair, bind_ok]
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok, WP.spec_ok]
    have hdiv8 : start.val % 8 = 0 := by
      rw [hstartv, Nat.mul_mod, hc.2.2.1]; simp
    have hi1_lt : i1.val ≤ 8191 := by rw [hi1]; omega
    have hcast_val : (UScalar.cast UScalarTy.U16 i1).val = i1.val := by
      rw [UScalar.cast_val_eq]; simp; omega
    refine ⟨_, rfl, hstartv, ?_, ?_, hdlen_v, hmf_v, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [hcast_val, hi1]; omega
    · dsimp only; omega
    · dsimp only
      split_ifs at hdlen_v with hlt
      · have := hmore_iff.mp hlt; omega
      · omega
    · dsimp only; intro _; split_ifs at hdlen_v with hlt <;> omega
    · dsimp only
      intro hm
      rw [hmf_v, decide_eq_true_eq] at hm
      rw [hdlen_v, ite_eq_left_iff.mpr (fun h => absurd hm h)]
      exact hc.2.2.1
    · dsimp only
      split_ifs at hdlen_v with hlt
      · omega
      · have : plen.val - index.val * chunkOf mtu.val ≤ chunkOf mtu.val := by
          by_contra hgt; exact hlt (hmore_iff.mpr (by omega))
        omega

/-- `tx_frag.write_fragment_at` writes an RFC-valid encoded IPv4 fragment for
every valid index `i < countOf payload.length mtu.val`. -/
theorem write_fragment_at_spec (out : Slice U8) (header : ipv4.Outgoing) (payload : Slice U8)
    (mtu index : Usize)
    (hdf : header.dont_fragment = false)
    (hmtu : 68 ≤ mtu.val) (hpl : payload.length ≤ 65515)
    (hi : index.val < countOf payload.length mtu.val)
    (hout : min mtu.val 65535 ≤ out.length) :
    tx_frag.write_fragment_at out header payload mtu index ⦃ res =>
      ∃ total out' d,
        res = (some total, out') ∧
        total.val ≤ out'.length ∧
        total.val = 20 +
          (if index.val + 1 < countOf payload.length mtu.val then chunkOf mtu.val
           else payload.length - index.val * chunkOf mtu.val) ∧
        Ipv4Encodes d (wire (out'.val.take total.val)) ∧
        d.header.ihl.toNat = 5 ∧
        d.header.totalLength.toNat = total.val ∧
        d.header.tos.toNat = header.tos.val ∧
        d.header.identification.toNat = header.identification.val ∧
        d.header.reservedFlag = false ∧
        d.header.df = false ∧
        d.header.mf = decide (index.val + 1 < countOf payload.length mtu.val) ∧
        d.header.fragmentOffset.toNat * 8 = index.val * chunkOf mtu.val ∧
        d.header.ttl.toNat = header.ttl.val ∧
        d.header.protocol.toNat = header.protocol.val ∧
        d.header.src.toNat = header.source.val ∧
        d.header.dst.toNat = header.destination.val ∧
        d.header.options = [] ∧
        d.payload = ((wire payload.val).drop (index.val * chunkOf mtu.val)).take
          (if index.val + 1 < countOf payload.length mtu.val then chunkOf mtu.val
           else payload.length - index.val * chunkOf mtu.val) ∧
        (countOf payload.length mtu.val > 1 → d.payload ≠ []) ∧
        total.val ≤ mtu.val ⦄ := by
  unfold tx_frag.write_fragment_at
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  have hplen_eq : (Slice.len payload).val = payload.length := by simp [Slice.len_val]
  step with plan_fragment_spec (Slice.len payload) mtu index hmtu (by rw [hplen_eq]; exact hpl)
      (by rw [hplen_eq]; exact hi) as ⟨o, plan, ho, hstart, hoff8, hoffle, hdlen, hmf, hendle, hnonempty, halign, hfit⟩
  rw [ho]; simp only [hplen_eq] at hstart hdlen hmf hendle hnonempty
  rw [k_hdr_min]
  step as ⟨total, htotal⟩
  have hnotshort : ¬ Slice.len out < total := by scalar_tac
  simp only [hnotshort, ↓reduceIte]
  step as ⟨end_, hend_⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s s1
      (by simp [hsl, hs1l, htotal, hend_]) as ⟨s2, hs2⟩
  set out1 := back s2
  have hav : out.val.length = out.length := rfl
  have hs1l' : s1.val.length = plan.data_len.val := by show s1.length = _; omega
  have hout1_val : out1.val = out.val.setSlice! 20 s1.val := by
    show (back s2).val = _
    rw [hback, hs2, Slice.setSlice!_val]
  have hout1_len : out1.length = out.length := by
    show out1.val.length = out.val.length
    rw [hout1_val, List.length_setSlice!]
  step as ⟨s3, back1, hs3, hs3l, hback1⟩
  have hs3_val : s3.val = out1.val.take total.val := by
    simpa [List.slice] using hs3
  have hs3_drop : s3.val.drop 20 = s1.val := by
    rw [hs3_val, hout1_val]
    have htake : (out.val.setSlice! 20 s1.val).take total.val =
        out.val.take 20 ++ s1.val := by
      rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1l']; omega)]
      unfold Ipv4Write.wr
      have h1 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
      rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1l']; omega)]
      apply List.take_of_length_le
      rw [List.length_append, h1, hs1l']; omega
    rw [htake, List.drop_left' (by rw [List.length_take, hav]; omega)]
  have hvalid : Ipv4WriteFrag.ValidFragArgs s3.length header.dont_fragment plan.more_fragments plan.offset_units.val := by
    refine ⟨by omega, by omega, hoffle, ?_, by simp [hdf]⟩
    intro hm
    have : s3.length - 20 = plan.data_len.val := by omega
    rw [this]; exact halign hm
  step with Ipv4WriteFrag.ipv4_fragment_write s3 header plan.more_fragments plan.offset_units as ⟨b, s4, hwf⟩
  cases b with
  | false => exact absurd hvalid hwf.2
  | true =>
    obtain ⟨_, _, _, _, _, hs4len, hs4drop, d, henc, dihl, dtl, dtos, did, drsv, ddf, dmf, dfo, dttl, dproto,
      dsrc, ddst, dopts, dpay⟩ := hwf
    simp only [↓reduceIte, WP.spec_ok]
    set out2 := back1 s4
    have hout2_val : out2.val = out1.val.setSlice! 0 s4.val := by
      show (back1 s4).val = _
      rw [hback1]
    have hout2_take : out2.val.take total.val = s4.val := by
      have hav1 : out1.val.length = out1.length := rfl
      have hs4v : s4.val.length = s4.length := rfl
      rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs4v]; omega),
        Ipv4Write.wr_zero, List.take_left' (by rw [hs4v]; omega)]
    have hs1_eq : s1.val = (payload.val.drop plan.data_start.val).take plan.data_len.val := by
      have hslice := hs1
      simp only [List.slice] at hslice
      have : end_.val - plan.data_start.val = plan.data_len.val := by omega
      rw [hslice, this]
    have hdpay_eq : d.payload = ((wire payload.val).drop (index.val * chunkOf mtu.val)).take
        (if index.val + 1 < countOf payload.length mtu.val then chunkOf mtu.val
         else payload.length - index.val * chunkOf mtu.val) := by
      rw [dpay, ← List.map_drop, hs3_drop, hs1_eq, List.map_take, List.map_drop, hstart, hdlen]
    refine ⟨total, out2, d, rfl, ?_, by omega, ?_, dihl, by omega, dtos, did, drsv, by rw [ddf, hdf],
      by rw [dmf, hmf], by rw [dfo, hoff8, hstart], dttl, dproto, dsrc, ddst, dopts, hdpay_eq, ?_, by omega⟩
    · show total.val ≤ out2.val.length
      rw [hout2_val, List.length_setSlice!]; show total.val ≤ out1.length; omega
    · rw [hout2_take]; exact henc
    · intro hgt
      have hlen_pos : 0 < d.payload.length := by
        rw [dpay, ← List.map_drop, hs3_drop, List.length_map]
        show 0 < s1.length
        rw [hs1l]
        have := hnonempty hgt
        omega
      intro heq; rw [heq] at hlen_pos; cases hlen_pos

/-- Helper: concatenation of slices covering `[0, plen)` in steps of `c` equals `l`. -/
private theorem concat_chunks_aux (l : Bytes) (c : Nat) (hc : 0 < c) :
    ∀ (k start : Nat), start + k * c ≥ l.length → start ≤ l.length →
      ((List.range k).map (fun j => (l.drop (start + j * c)).take c)).foldr (· ++ ·) [] =
        l.drop start := by
  intro k
  induction k with
  | zero =>
    intro start hge hle
    have : start = l.length := by omega
    subst this; simp
  | succ k ih =>
    intro start hge hle
    rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons]
    simp only [Nat.zero_mul, Nat.add_zero, List.map_map]
    by_cases hstep : start + c ≤ l.length
    · have heq : (List.range k).map ((fun j => (l.drop (start + j * c)).take c) ∘ Nat.succ) =
          (List.range k).map (fun j => (l.drop ((start + c) + j * c)).take c) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, show start + (j + 1) * c = (start + c) + j * c by ring]
      rw [heq, ih (start + c) (by nlinarith) hstep]
      have hdrop : (l.drop start).drop c = l.drop (start + c) := by
        rw [List.drop_drop]
      rw [← hdrop, List.take_append_drop]
    · have htail : ∀ j ∈ List.range k, (l.drop (start + (j + 1) * c)).take c = [] := by
        intro j _
        have : l.length ≤ start + (j + 1) * c := by nlinarith
        rw [List.drop_eq_nil_of_le this]; simp
      have hnil : ((List.range k).map ((fun j => (l.drop (start + j * c)).take c) ∘ Nat.succ)).foldr
          (· ++ ·) [] = [] := by
        have hmap : (List.range k).map ((fun j => (l.drop (start + j * c)).take c) ∘ Nat.succ) =
            List.replicate k ([] : Bytes) := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
              List.getElem_replicate]
            exact htail j (List.mem_range.mpr (by simpa using hj1))
        rw [hmap]
        clear hmap htail ih hge hle hstep
        induction k with
        | zero => rfl
        | succ m ihm => simpa using ihm
      rw [hnil, List.append_nil]
      apply List.take_of_length_le
      simp; omega

/-- Helper: cumulative payload length of the first `i` fragments equals `i * chunkOf mtu`. -/
private theorem prefix_len_sum (plen mtu : Nat) (hmtu : 68 ≤ mtu) (hpl : plen ≤ 65515)
    (i : Nat) (hi : i < countOf plen mtu) :
    ((List.range i).map (fun j =>
      if j + 1 < countOf plen mtu then chunkOf mtu else plen - j * chunkOf mtu)).foldl (· + ·) 0 =
      i * chunkOf mtu := by
  have hstep : ∀ (m : Nat), m ≤ i →
      ((List.range m).map (fun j =>
        if j + 1 < countOf plen mtu then chunkOf mtu else plen - j * chunkOf mtu)).foldl (· + ·) 0 =
        m * chunkOf mtu := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hle
      have hlt : m + 1 < countOf plen mtu := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih (by omega), ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      ring
  exact hstep i (le_refl _)

/-- **RFC 791 §3.2 TX Fragmentation Theorem (`#rfc_acceptance` target).**

For any outbound IPv4 header with `dont_fragment = false`, any link `mtu ≥ 68`,
any payload of length `≤ 65,515`, any encoded unfragmented original datagram
`orig` matching `(header, payload)`, and any scratch buffer `out` of length
`≥ min mtu 65535`:
`tx_frag.write_fragment_at` produces `n = countOf payload.length mtu.val`
encoded IPv4 fragments `frags` (one per index `0 ..< n`) such that
`FictionetSpec.Ip.Ipv4Fragmentation mtu.val orig frags` holds. -/
theorem tx_frag_rfc (out : Slice U8) (header : ipv4.Outgoing) (payload : Slice U8) (mtu : Usize)
    (orig : Ipv4Datagram)
    (hdf : header.dont_fragment = false)
    (hmtu : 68 ≤ mtu.val) (hpl : payload.length ≤ 65515)
    (hout : min mtu.val 65535 ≤ out.length)
    (henc_orig : ∃ b, Ipv4Encodes orig b)
    (horig_df : orig.header.df = false)
    (horig_mf : orig.header.mf = false)
    (horig_off : orig.header.fragmentOffset.toNat = 0)
    (horig_tos : orig.header.tos.toNat = header.tos.val)
    (horig_id : orig.header.identification.toNat = header.identification.val)
    (horig_ttl : orig.header.ttl.toNat = header.ttl.val)
    (horig_proto : orig.header.protocol.toNat = header.protocol.val)
    (horig_src : orig.header.src.toNat = header.source.val)
    (horig_dst : orig.header.dst.toNat = header.destination.val)
    (horig_opts : orig.header.options = [])
    (horig_pay : orig.payload = wire payload.val) :
    ∃ frags : List Ipv4Datagram,
      (∀ (i : Nat) (hi : i < frags.length),
        ∃ total out', ∃ (hfit : i ≤ UScalar.cMax .Usize),
          tx_frag.write_fragment_at out header payload mtu (UScalar.ofNat i hfit) =
            ok (some total, out') ∧
          total.val ≤ out'.length ∧
          Ipv4Encodes (frags[i]'hi) (wire (out'.val.take total.val))) ∧
      Ipv4Fragmentation mtu.val orig frags := by
  set n := countOf payload.length mtu.val with hn_def
  have hn_pos := countOf_pos payload.length mtu.val hmtu hpl
  have hc := chunkOf_pos mtu.val hmtu
  -- For each `i < n`, `write_fragment_at_spec` produces an encoded `Ipv4Datagram`.
  have hstep : ∀ i : Fin n, ∃ (total : Usize) (out' : Slice U8) (d : Ipv4Datagram)
      (hfit : i.val ≤ UScalar.cMax .Usize),
      tx_frag.write_fragment_at out header payload mtu (UScalar.ofNat i.val hfit) =
        ok (some total, out') ∧
      total.val ≤ out'.length ∧
      total.val = 20 +
        (if i.val + 1 < n then chunkOf mtu.val else payload.length - i.val * chunkOf mtu.val) ∧
      Ipv4Encodes d (wire (out'.val.take total.val)) ∧
      d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = total.val ∧
      d.header.tos.toNat = header.tos.val ∧
      d.header.identification.toNat = header.identification.val ∧
      d.header.reservedFlag = false ∧ d.header.df = false ∧
      d.header.mf = decide (i.val + 1 < n) ∧
      d.header.fragmentOffset.toNat * 8 = i.val * chunkOf mtu.val ∧
      d.header.ttl.toNat = header.ttl.val ∧ d.header.protocol.toNat = header.protocol.val ∧
      d.header.src.toNat = header.source.val ∧ d.header.dst.toNat = header.destination.val ∧
      d.header.options = [] ∧
      d.payload = ((wire payload.val).drop (i.val * chunkOf mtu.val)).take
        (if i.val + 1 < n then chunkOf mtu.val else payload.length - i.val * chunkOf mtu.val) ∧
      (n > 1 → d.payload ≠ []) ∧ total.val ≤ mtu.val := by
    intro i
    have hfit : i.val ≤ UScalar.cMax .Usize := by
      have : i.val < n := i.isLt
      have hcmax : UScalar.cMax .Usize = 4294967295 := by decide
      omega
    have hi_ofNat : (UScalar.ofNat i.val hfit : Usize).val < countOf payload.length mtu.val := by
      have hval : (UScalar.ofNat i.val hfit : Usize).val = i.val := by scalar_tac
      rw [hval]; exact i.isLt
    obtain ⟨res, hres, total, out', d, heq, hle, htot, henc, dihl, dtl, dtos, did, drsv, ddf,
      dmf, dfo, dttl, dproto, dsrc, ddst, dopts, dpay, hne, hmtu_le⟩ :=
      ok_of_spec (write_fragment_at_spec out header payload mtu (UScalar.ofNat i.val hfit)
        hdf hmtu hpl hi_ofNat hout)
    rw [heq] at hres
    exact ⟨total, out', d, hfit, hres, hle, by simpa using htot, henc, dihl, dtl, dtos, did,
      drsv, ddf, by simpa using dmf, by simpa using dfo, dttl, dproto, dsrc, ddst, dopts,
      by simpa using dpay, by simpa using hne, hmtu_le⟩
  choose totals outs ds hfits hcalls hles htots hencs dihls dtls dtoss dids drsvs ddfs dmfs dfos
    dttls dprotos dsrcs ddsts doptss dpays hnes hmtu_les using hstep
  let frags : List Ipv4Datagram := List.ofFn ds
  have hflen : frags.length = n := by simp [frags]
  refine ⟨frags, ?_, ?_⟩
  · intro i hi
    have hi' : i < n := by omega
    refine ⟨totals ⟨i, hi'⟩, outs ⟨i, hi'⟩, hfits ⟨i, hi'⟩, hcalls ⟨i, hi'⟩, hles ⟨i, hi'⟩, ?_⟩
    simpa [frags] using hencs ⟨i, hi'⟩
  · -- Prove `Ipv4Fragmentation mtu.val orig frags`
    refine ⟨horig_df, by intro h; rw [h] at hflen; simp at hflen; omega, hmtu, henc_orig, ?_, ?_⟩
    · -- Payload concatenation equals `orig.payload`
      rw [horig_pay]
      have hmap : frags.map Ipv4Datagram.payload =
          (List.range n).map (fun j => ((wire payload.val).drop (j * chunkOf mtu.val)).take (chunkOf mtu.val)) := by
        apply List.ext_getElem
        · simp [frags]
        · intro j hj1 hj2
          have hj' : j < n := by simpa [frags] using hj1
          simp only [frags, List.getElem_map, List.getElem_ofFn, List.getElem_range]
          rw [dpays ⟨j, hj'⟩]
          split_ifs with hlt
          · rfl
          · by_cases hp0 : payload.length = 0
            · have hnil_p : (wire payload.val) = [] := by
                cases hv : payload.val with
                | nil => rfl
                | cons _ _ =>
                  exfalso
                  have : payload.val.length = 0 := hp0
                  rw [hv] at this; simp at this
              rw [hnil_p]; simp
            · have hpos : 0 < payload.length := by omega
              obtain ⟨hst, hmiff⟩ := countOf_bounds payload.length mtu.val j hmtu hpl hpos hj'
              have hle_c : payload.length - j * chunkOf mtu.val ≤ chunkOf mtu.val := by
                by_contra hgt; exact hlt (hmiff.mpr (by omega))
              have hlen_drop : ((wire payload.val).drop (j * chunkOf mtu.val)).length =
                  payload.length - j * chunkOf mtu.val := by
                rw [List.length_drop, List.length_map]
              dsimp only
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [hmap]
      have hge : 0 + n * chunkOf mtu.val ≥ (wire payload.val).length := by
        simp only [List.length_map, Slice.length, Nat.zero_add]
        show payload.length ≤ countOf payload.length mtu.val * chunkOf mtu.val
        unfold countOf
        dsimp only
        by_cases h0 : payload.length = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          have hdm : (payload.length / chunkOf mtu.val) * chunkOf mtu.val +
              payload.length % chunkOf mtu.val = payload.length := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod payload.length (chunkOf mtu.val)
          have hml := Nat.mod_lt payload.length (show 0 < chunkOf mtu.val by omega)
          by_cases hmod : payload.length % chunkOf mtu.val = 0
          · simp only [hmod, ↓reduceIte]; nlinarith
          · simp only [hmod, ↓reduceIte]; nlinarith
      simpa using concat_chunks_aux (wire payload.val) (chunkOf mtu.val) (by omega) n 0 hge (Nat.zero_le _)
    · -- Per-fragment clauses
      intro i f hfi
      have hi_lt : i < n := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hfi; cases hfi
      rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hfi
      have hfeq : f = ds ⟨i, hi_lt⟩ := by simpa [frags] using hfi.symm
      subst hfeq
      have hlen_j : ∀ j (hj : j < n), (ds ⟨j, hj⟩).payload.length =
          (if j + 1 < n then chunkOf mtu.val else payload.length - j * chunkOf mtu.val) := by
        intro j hj
        rw [dpays ⟨j, hj⟩, List.length_take, List.length_drop, List.length_map]
        show min _ (payload.length - j * chunkOf mtu.val) = _
        dsimp only
        split_ifs with hlt
        · have hpos : 0 < payload.length := by
            by_contra h0
            have hpz : payload.length = 0 := by omega
            have hn1 : n = 1 := by simp [hn_def, countOf, hpz]
            omega
          have := (countOf_bounds payload.length mtu.val j hmtu hpl hpos hj).2.mp hlt
          omega
        · exact Nat.min_self _
      have hbefore : ((frags.take i).map (fun g => g.payload.length)).foldl (· + ·) 0 =
          i * chunkOf mtu.val := by
        have hmap_take : (frags.take i).map (fun g => g.payload.length) =
            (List.range i).map (fun j =>
              if j + 1 < n then chunkOf mtu.val else payload.length - j * chunkOf mtu.val) := by
          apply List.ext_getElem
          · simp [frags]; omega
          · intro j hj1 hj2
            have hj_lt : j < i := by simpa [List.length_range] using hj2
            simp only [List.getElem_map, List.getElem_take, List.getElem_range, frags,
              List.getElem_ofFn]
            exact hlen_j j (by omega)
        rw [hmap_take]
        exact prefix_len_sum payload.length mtu.val hmtu hpl i hi_lt
      refine ⟨⟨_, hencs ⟨i, hi_lt⟩⟩, fun hgt => hnes ⟨i, hi_lt⟩ (by omega), ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, drsvs ⟨i, hi_lt⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hbefore, Nat.mul_mod, hc.2.2.1]; simp
      · rw [hbefore, horig_off, Nat.zero_mul, Nat.zero_add]; exact dfos ⟨i, hi_lt⟩
      · intro hlt
        have hlt' : i + 1 < n := by omega
        refine ⟨by rw [dmfs ⟨i, hi_lt⟩, decide_eq_true hlt'], ?_⟩
        rw [hlen_j i hi_lt, ite_eq_left_iff.mpr (fun h => absurd hlt' h)]; exact hc.2.2.1
      · intro heq
        have hnlt : ¬ i + 1 < n := by omega
        rw [dmfs ⟨i, hi_lt⟩, decide_eq_false hnlt, horig_mf]
      · rw [dtls ⟨i, hi_lt⟩]; exact hmtu_les ⟨i, hi_lt⟩
      · rw [dtls ⟨i, hi_lt⟩, dihls ⟨i, hi_lt⟩, htots ⟨i, hi_lt⟩, hlen_j i hi_lt]
      · exact BitVec.eq_of_toNat_eq (by rw [dtoss ⟨i, hi_lt⟩, horig_tos])
      · exact BitVec.eq_of_toNat_eq (by rw [dids ⟨i, hi_lt⟩, horig_id])
      · rw [ddfs ⟨i, hi_lt⟩, horig_df]
      · exact BitVec.eq_of_toNat_eq (by rw [dttls ⟨i, hi_lt⟩, horig_ttl])
      · exact BitVec.eq_of_toNat_eq (by rw [dprotos ⟨i, hi_lt⟩, horig_proto])
      · exact BitVec.eq_of_toNat_eq (by rw [dsrcs ⟨i, hi_lt⟩, horig_src])
      · exact BitVec.eq_of_toNat_eq (by rw [ddsts ⟨i, hi_lt⟩, horig_dst])
      · intro _; rw [doptss ⟨i, hi_lt⟩, horig_opts]
      · intro _; rw [doptss ⟨i, hi_lt⟩, horig_opts]; rfl

/-- RFC 791 §3.2 (`Ipv4MustNotFragment`): when `header.dont_fragment = true`,
`tx_frag.write_fragment_at` always refuses and leaves `out` unchanged. -/
theorem tx_frag_df_refuses (out : Slice U8) (header : ipv4.Outgoing) (payload : Slice U8)
    (mtu index : Usize) (hdf : header.dont_fragment = true) :
    tx_frag.write_fragment_at out header payload mtu index = ok (none, out) := by
  unfold tx_frag.write_fragment_at
  simp [hdf]

#print axioms tx_frag_rfc
#print axioms tx_frag_df_refuses

end IpLayerTxFrag
