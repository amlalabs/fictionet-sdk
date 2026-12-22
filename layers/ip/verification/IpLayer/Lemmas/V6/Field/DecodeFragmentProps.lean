import IpLayer.Lemmas.V6.Field.StepFragNext
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `decode_fragment_props`, `walkOptions_unrec_action`, `walkChain_unrec_action`, `ipv6HasError_optionUnrec_action`, `chainUpperBy_of_walkChain_upper`, `chainUpperAt_of_walkChain_upper`, `not_carriesIcmp6ErrorOrRedirect_of_upper_ne58`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

/-- What a decoded IPv6 packet whose walk ends at a Fragment header at `at_f` shows. -/
structure DecodeFragmentProps (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (at_f : Usize) : Prop where
  at_ge_40 : 40 ≤ at_f.val
  header_fits : at_f.val + 8 ≤ h.end.val
  end_le : h.end.val ≤ p.length
  end_eq : h.end.val = limit6 (wire p.val)
  field_pos : (h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val))
  payload_le : v6PacketPayloadLength (wire p.val) ≤ 65535
  walk_eq : walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true =
      .fragment at_f.val h.field.val
  queueable : Queueable (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val
  first_fragment : (fragOffset (wire p.val) at_f.val = 0 →
      fragMore (wire p.val) at_f.val = true ∧
      v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val) ∧
      (∃ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) ((wire p.val).take (limit6 (wire p.val)))).exts,
        ∃ i, e.ext = .fragment 0 true i) ∧
      chainUpperBy true (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
        (chainUpperBy true (fragNext (wire p.val) at_f.val) 0 (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map
          (fun pr => (pr.1, pr.2 + at_f.val + 8)))

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Fragment at_f`,
establishes `walkFrom = .fragment at_f h.field`, `Queueable`, field/offset bounds,
and (when offset = 0) the exact `ipv6Walk` Fragment entry and `chainUpperAt` shift
needed by `v6.gather`, `v6.timed_out`, and `v6.reassembled`. -/
theorem decode_fragment_props (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (at_f : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Fragment at_f) :
    DecodeFragmentProps c e4 e6 g4 g6 p h at_f := by
  have hdw := decode_walk_ok p h hdec
  have h40w := hdw.length_ge_40
  have hfitw := hdw.length_ge_payload
  have hv6 := hdw.version
  have hno_mj := hdw.no_missing_jumbo
  obtain ⟨bd, hbd_end, hbd_le, hbd_40, hbd_pay, hbd_base, hwalk⟩ := hdw.bounds
  have hlim_eq : bd.end.val = limit6 (wire p.val) := by unfold limit6 payloadLength6; omega
  have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
  unfold ipv6.walk at hwalk
  obtain ⟨nx0, hnx0, hnx0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  change nx0.val = byteAt (wire p.val) 6 at hnx0v
  rw [hnx0, bind_ok, ProtoIp.ipv6_HEADER_eq] at hwalk
  obtain ⟨g0, hg0, hg0_rel, hg0_next, hg0_end⟩ :=
    ok_of_spec (step_frag_spec p bd nx0 40#usize 6#usize true hbd_le (by scalar_tac) (by show 40 ≤ bd.end.val; omega) hbd_40)
  rw [hg0, bind_ok] at hwalk
  obtain ⟨⟨fld1, g1⟩, hloop, hloop_post⟩ := ok_of_spec (walk_loop_frag_props p bd hbd_le hbd_40
    (bd.end.val - 40) g0 nx0 40#usize 6#usize true (by scalar_tac) (by scalar_tac) (by show 40 ≤ bd.end.val; omega)
    (Or.inl rfl) hg0_rel hg0_next hg0_end)
  rw [hloop, bind_ok] at hwalk
  change (match g1 with
    | ipv6.Step.Next _ _ _ => ok (core.result.Result.Err ipv6.Error.Truncated)
    | ipv6.Step.End tail => ok (core.result.Result.Ok (tail, fld1))
    | ipv6.Step.Refused error => ok (core.result.Result.Err error)) =
    ok (core.result.Result.Ok (h.tail, h.field)) at hwalk
  cases g1 with
  | Next _ _ _ => simp at hwalk
  | Refused _ => simp at hwalk
  | End t1 =>
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨ht1, hf1⟩ := hwalk; subst hf1
    obtain ⟨h40a, ha8, hfld_pos, hpl65, hna, hal, htot, hz0⟩ := hloop_post at_f (by rw [ht1, htail])
    have h40_u : (40#usize : Usize).val = 40 := rfl
    have h6_u : (6#usize : Usize).val = 6 := rfl
    -- Also get `walkFrom = .fragment at_f.val h.field.val` directly via `walk_eq_walkFrom`:
    -- Actually, wait: `walkChain_to_walkFrom` already gives `∃ pos' fld', walkFrom = .fragment pos' fld'`!
    -- To get `pos' = at_f.val ∧ fld' = h.field.val`, track `walk` alongside `walk_loop_frag_props` —
    -- Wait: since `step_frag_spec` already matched every `.Next` step to `walkChain`, we can get `walkFrom` cleanly from `walkChain_to_walkFrom`?
    -- Better: prove `walkFrom = .fragment at_f.val h.field.val` directly by noting `walk` is deterministic and matches `ipv6.walk`!
    -- Let's check: does `walkChain_eq_walk_aux` ALREADY give `pos' = at_ - 8`?
    -- Wait: `hspec` says `(ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.fragmentData (at_f.val + 8))`!
    -- And in `walkChain`, `.fragmentData (pos + 8)` happens ONLY at `pos = at_f.val` with `nhPos` = the field pointing to `at_f`!
    -- Let's prove `walkFrom = .fragment at_f.val h.field.val` using a tiny 10-line helper on `walk`!
    have hwf_frag : walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true =
        .fragment at_f.val h.field.val := by
      unfold walkFrom
      rw [← hnx0v]
      exact walk_match_frag c e4 e6 g4 g6 p bd at_f h.field hno_mj hbd_le hbd_40 hbd_pay hbd_base hlim_eq
        (bd.end.val - 40) g0 nx0 40#usize 6#usize true (limit6 (wire p.val) + 1)
        (by scalar_tac) (by scalar_tac) (by show 40 ≤ bd.end.val; omega) (by omega)
        (fun _ => ⟨hnx0v, rfl⟩) hg0 (by rw [hloop, ht1, htail])
    have hlim_fit : limit6 (wire p.val) ≤ (wire p.val).length := by rw [← hlim_eq, wire_length]; exact hbd_le
    have hq_frag : Queueable (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val := by
      unfold Queueable piece6 fragOffset fragMore
      have hlen_p : (slice (wire p.val) (at_f.val + 8) (limit6 (wire p.val) - (at_f.val + 8))).length = limit6 (wire p.val) - (at_f.val + 8) := by
        unfold slice; rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Aligned; dsimp only; intro hm; rw [hlen_p]
        have hm1 : be16 (wire p.val) (at_f.val + 2) % 2 = 1 := by simpa using hm
        have := hal hm1; omega
      · unfold Fragment.finish; dsimp only; rw [hlen_p]
        split_ifs <;> omega
      · intro ho0
        unfold headersIncluded
        rw [firstHeaderEnd_isSome_eq_chainComplete (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) hlim_fit
          (fun _ => rfl) (limit6 (wire p.val) + 1) (fragNext (wire p.val) at_f.val) (at_f.val + 8) (by omega) (by omega)]
        rw [← hlim_eq]
        exact (hz0 ho0).1
      · intro ⟨ho0, hmf⟩
        apply hna; exact ⟨ho0, fun h1 => by rw [h1] at hmf; simp at hmf⟩
    refine
      { at_ge_40 := h40a
        header_fits := by rw [← hbd_end]; exact ha8
        end_le := by rw [← hbd_end]; exact hbd_le
        end_eq := by rw [← hbd_end]; exact hlim_eq
        field_pos := hfld_pos
        payload_le := by rw [← hbd_pay]; exact hpl65
        walk_eq := hwf_frag
        queueable := hq_frag
        first_fragment := fun ho0 => ?_ }
    obtain ⟨hcc0, hex0, hcu0⟩ := hz0 ho0
    have hm1 : be16 (wire p.val) (at_f.val + 2) % 2 = 1 := by by_contra h1; exact hna ⟨ho0, h1⟩
    have hmore_t : fragMore (wire p.val) at_f.val = true := by unfold fragMore; simp [hm1]
    set inv := (wire p.val).take (limit6 (wire p.val))
    have hinv_len : inv.length = limit6 (wire p.val) := by rw [List.length_take, Nat.min_eq_left hlim_fit]
    have h40_lim : 40 ≤ limit6 (wire p.val) := by omega
    have hinv_b : ∀ i < limit6 (wire p.val), byteAt inv i = byteAt (wire p.val) i := fun i hi => by
      unfold inv byteAt; rw [List.getElem?_take_of_lt hi]
    have hinv_pl : v6PayloadLength inv = v6PayloadLength (wire p.val) := by
      unfold v6PayloadLength be16 beNat; simp [List.range_succ, hinv_b 4 (by omega), hinv_b 5 (by omega)]
    have hinv_nh : v6NextHeader inv = v6NextHeader (wire p.val) := hinv_b 6 (by omega)
    have hnot_00 : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop) := by
      intro ⟨hpl0, hnh0⟩
      cases hvj : v6ValidJumboField (wire p.val) with
      | none => exact hno_mj ⟨hpl0, hnh0, hvj⟩
      | some j =>
        have hj_gt : 65535 < j.2 := by
          unfold v6ValidJumboField at hvj
          cases h1 : v6JumboField (wire p.val) with
          | none => rw [h1] at hvj; simp at hvj
          | some j0 =>
            rw [h1] at hvj; simp only [Option.filter] at hvj
            split at hvj
            · rename_i hg; simp only [Option.some.injEq] at hvj; subst hvj; exact of_decide_eq_true hg
            · simp at hvj
        have hppl_gt : 65535 < v6PacketPayloadLength (wire p.val) := by
          unfold v6PacketPayloadLength; rw [hpl0, hvj]; simp; omega
        omega
    have hpl_eq_ppl : v6PayloadLength (wire p.val) = v6PacketPayloadLength (wire p.val) := by
      unfold v6PacketPayloadLength
      by_cases hpl0 : v6PayloadLength (wire p.val) = 0
      · have hnh_ne : v6NextHeader (wire p.val) ≠ nhHopByHop := fun h => hnot_00 ⟨hpl0, h⟩
        have hj_none : v6ValidJumboField (wire p.val) = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_ne h.1)]; rfl
        rw [hpl0, hj_none]; rfl
      · rw [v6_if_f hpl0]
    have hnot_00_inv : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop) := by
      rw [hinv_pl, hinv_nh]; exact hnot_00
    have hinv_ppl : v6PacketPayloadLength inv = v6PacketPayloadLength (wire p.val) := by
      conv_lhs => unfold v6PacketPayloadLength
      by_cases hpl0 : v6PayloadLength inv = 0
      · have hnh_ne : v6NextHeader inv ≠ nhHopByHop := fun h => hnot_00_inv ⟨hpl0, h⟩
        have hj_none : v6ValidJumboField inv = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_ne h.1)]; rfl
        rw [v6_if_t hpl0, hj_none]
        have hpl0_w : v6PayloadLength (wire p.val) = 0 := by rw [← hinv_pl, hpl0]
        rw [← hpl_eq_ppl, hpl0_w]; rfl
      · rw [v6_if_f hpl0, hinv_pl, hpl_eq_ppl]
    have hinv_insp : v6ErrorInspectLength inv = limit6 (wire p.val) := by
      unfold v6ErrorInspectLength
      have hnmj_i : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop ∧ (v6ValidJumboField inv).isNone = true) :=
        fun h => hnot_00_inv ⟨h.1, h.2.1⟩
      rw [v6_if_f hnmj_i, hinv_len, hinv_ppl]
      unfold limit6 payloadLength6; omega
    have hinv_pay : v6Payload inv = Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
      unfold v6Payload slice Ipv6Walk.seg
      rw [hinv_ppl, ← hbd_pay, show inv = (wire p.val).take bd.end.val by rw [hlim_eq],
        List.drop_take, List.take_take, show min bd.payload.val (bd.end.val - 40) = bd.end.val - 40 by omega]
    have hwalk_inv_exts : (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) inv).exts =
        (walkChain Ipv6Walk.C bd.payload.val nx0.val 6 true 40 (Ipv6Walk.seg (wire p.val) 40 bd.end.val) bd.base.val).exts := by
      have hexts_eq : ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
          (walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl).exts =
            (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts := by
        intro l
        refine v6_bytes_strong_rec (P := fun l => ∀ pl nh nhPos pos basePl fromHdr,
            (walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl).exts =
              (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts) (fun l ih => ?_) l
        intro pl nh nhPos pos basePl fromHdr
        conv_lhs => rw [walkChain.eq_def]
        conv_rhs => rw [walkChain.eq_def]
        by_cases c1 : nh = nhNoNext; · rw [v6_if_t c1, v6_if_t c1]
        rw [v6_if_f c1, v6_if_f c1]
        by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr; · rw [v6_if_t c2, v6_if_t c2]
        rw [v6_if_f c2, v6_if_f c2]
        by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
        · rw [v6_if_t c3, v6_if_t c3]
          by_cases hl2 : l.length < 2; · rw [v6_if_t hl2, v6_if_t hl2]
          rw [v6_if_f hl2, v6_if_f hl2]
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [v6_dif_t hfit, v6_dif_t hfit]
            by_cases h43 : nh = nhRouting
            · rw [v6_if_t h43, v6_if_t h43]
              by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
              · rw [v6_if_t hsl, v6_if_t hsl]
              · rw [v6_if_f hsl, v6_if_f hsl]; dsimp only; congr 1
                exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
            · rw [v6_if_f h43, v6_if_f h43]; dsimp only
              have hwo_eq := walkOptions_congr_opt (protocolConfig6 (hostOf c e4 e6 g4 g6)) Ipv6Walk.C (fun _ => rfl)
                (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))
              rw [hwo_eq]
              cases hst_w : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
              | some _ => rfl
              | none => dsimp only; congr 1; exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rw [v6_dif_f hfit, v6_dif_f hfit]
        rw [v6_if_f c3, v6_if_f c3]
        by_cases c4 : nh = nhFragment
        · rw [v6_if_t c4, v6_if_t c4]
          by_cases hpl : pl > 65535; · rw [v6_if_t hpl, v6_if_t hpl]
          rw [v6_if_f hpl, v6_if_f hpl]
          by_cases hl8 : l.length < 8; · rw [v6_dif_t hl8, v6_dif_t hl8]
          rw [v6_dif_f hl8, v6_dif_f hl8]
          by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [v6_if_t h00, v6_if_t h00]
          rw [v6_if_f h00, v6_if_f h00]
          by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
          · rw [v6_if_t hatom, v6_if_t hatom]; dsimp only; congr 1
            exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rw [v6_if_f hatom, v6_if_f hatom]; dsimp only; split_ifs <;> rfl
        rw [v6_if_f c4, v6_if_f c4]
        by_cases c5 : nh = nhAuth; · rw [v6_if_t c5, v6_if_t c5]
        rw [v6_if_f c5, v6_if_f c5]
        by_cases c6 : nh = 50; · rw [v6_if_t c6, v6_if_t c6]
        rw [v6_if_f c6, v6_if_f c6]; split_ifs <;> rfl
      unfold ipv6Walk
      have hnmj_i : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop ∧ v6ValidJumboField inv = none) :=
        fun h => hnot_00_inv ⟨h.1, h.2.1⟩
      rw [v6_if_f hnmj_i, hexts_eq, hinv_ppl, ← hbd_pay, hinv_nh, show v6NextHeader (wire p.val) = nx0.val from hnx0v.symm,
        hinv_pay, hinv_pl, ← hbd_base]
    refine ⟨hmore_t, hinv_insp, ?_, ?_⟩
    · rw [hwalk_inv_exts]; rw [h40_u, h6_u] at hex0; exact hex0
    · rw [hinv_nh, show v6NextHeader (wire p.val) = nx0.val from hnx0v.symm]
      have hsl_eq : slice inv 40 (limit6 (wire p.val) - 40) = Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
        unfold slice Ipv6Walk.seg
        rw [show inv = (wire p.val).take bd.end.val by rw [hlim_eq], List.drop_take, List.take_take, hlim_eq]
        congr 1; omega
      have hdrop_eq : inv.drop (at_f.val + 8) = Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val := by
        unfold Ipv6Walk.seg; rw [show inv = (wire p.val).take bd.end.val by rw [hlim_eq]]
      rw [hsl_eq, hdrop_eq]
      rw [h40_u] at hcu0
      rw [hcu0]
      have hsh := chainUpperBy_shift true (byteAt (wire p.val) at_f.val) 0 (at_f.val + 8)
        (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val)
      simp only [fragNext, Nat.zero_add, Nat.add_assoc] at hsh ⊢
      exact hsh

end

/-! ## Option-action and upper-header helpers for `v6.parameter` and `v6.refused` -/

theorem walkOptions_unrec_action (cfg : Ipv6Config) (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos : Nat),
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos,
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro pos
  cases l with
  | nil =>
    rw [walkOptions.eq_def]; simp
  | cons b0 rest =>
    rw [walkOptions.eq_def]; dsimp only
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0]
      obtain ⟨hsoft, hstop⟩ := ih rest (by simp) (pos + 1)
      refine ⟨hsoft, fun p a hs' => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hstop p a hs'
      refine ⟨by omega, by simp; omega, ?_⟩
      have hidx : byteAt (b0 :: rest) (p - pos) = byteAt rest (p - (pos + 1)) := by
        unfold byteAt
        have heq : p - pos = (p - (pos + 1)) + 1 := by omega
        rw [heq]; rfl
      rw [hidx]; exact hact
    · rw [v6_if_f h0]
      cases rest with
      | nil => simp
      | cons b1 tail =>
        dsimp only
        by_cases hlen : b1.toNat > tail.length
        · rw [v6_if_t hlen]; simp
        · rw [v6_if_f hlen]
          have hstep_pos : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by
            simp [List.length_drop]; omega
          obtain ⟨hsoft_n, hstop_n⟩ := ih (tail.drop b1.toNat) hstep_pos (pos + 2 + b1.toNat)
          by_cases h1 : b0.toNat = 1
          · rw [v6_if_t h1]
            refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
            · simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨_, _, rfl⟩ | h2
              · intro h; cases h
              · exact hsoft_n e h2 p a
            · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
              refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
              have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                unfold byteAt
                have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
              rw [hidx]; exact hact
          · rw [v6_if_f h1]
            by_cases h5 : b0.toNat = 5 ∧ hbh = true
            · rw [v6_if_t h5]
              by_cases hl2 : b1.toNat ≠ 2
              · rw [v6_if_t hl2]; refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
              · rw [v6_if_f hl2]
                refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                · simp only [List.mem_append] at he
                  rcases he with h1 | h2
                  · split_ifs at h1 <;> simp at h1; subst h1; intro h; cases h
                  · exact hsoft_n e h2 p a
                · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
            · rw [v6_if_f h5]
              by_cases h194 : b0.toNat = 194
              · rw [v6_if_t h194]
                by_cases hnhbh : ¬ hbh = true
                · rw [v6_if_t hnhbh]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [byteAt, h194, optionAction]
                · rw [v6_if_f hnhbh]
                  split_ifs
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at he
                      rcases he with rfl | h2
                      · intro h; cases h
                      · exact hsoft_n e h2 p a
                    · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                      refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                      have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                        unfold byteAt
                        have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                        rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                      rw [hidx]; exact hact
                  · refine ⟨fun e he p a => hsoft_n e (by simpa using he) p a, fun p a hs' => ?_⟩
                    obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                    refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                    have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                      unfold byteAt
                      have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                      rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                    rw [hidx]; exact hact
              · rw [v6_if_f h194]
                by_cases hro : cfg.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
                · rw [v6_if_t hro]
                  refine ⟨hsoft_n, fun p a hs' => ?_⟩
                  obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
                · rw [v6_if_f hro]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [byteAt]

theorem walkChain_unrec_action (cfg : Ipv6Config) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1]; refine ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  rw [v6_if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [v6_if_t c2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit]; dsimp only
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
        · rw [v6_if_f hsl]
          refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
          obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
          refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
          have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
            unfold byteAt
            have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
            unfold byteAt at hsum
            rw [List.getElem?_drop, hsum]
          rw [hidx]; exact hact
      · rw [v6_if_f h43]
        obtain ⟨hwo_soft, hwo_stop⟩ :=
          walkOptions_unrec_action cfg (decide (nh = nhHopByHop)) pos basePl (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2)
        cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some e =>
          refine ⟨fun p a hm => hwo_soft _ hm p a rfl, fun es p a hr hm => ?_⟩
          simp only [Except.error.injEq] at hr; subst hr
          simp only [List.mem_singleton] at hm; subst hm
          obtain ⟨hge, hlt, hact⟩ := hwo_stop p a hws
          have hclen : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
            unfold slice; simp [List.length_take, List.length_drop]; omega
          rw [hclen] at hlt
          refine ⟨by omega, by omega, ?_⟩
          have hidx : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) (p - (pos + 2)) = byteAt l (p - pos) := by
            have hlt2 : p - (pos + 2) < 8 + 8 * byteAt l 1 - 2 := hlt
            unfold slice byteAt at hlt2 ⊢
            rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 2 + (p - (pos + 2)) = p - pos by omega]
          rw [← hidx]; exact hact
        | none =>
          refine ⟨fun p a hm => ?_, fun es p a hr hm => ?_⟩
          · simp only [List.mem_append] at hm
            rcases hm with hm1 | hm2
            · exact hwo_soft _ hm1 p a rfl
            · exact hsoft_n p a hm2
          · obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
            refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
            have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
              unfold byteAt
              have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
              unfold byteAt at hsum
              rw [List.getElem?_drop, hsum]
            rw [hidx]; exact hact
    · rw [v6_dif_f hfit]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4]
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom]
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false
      refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
      refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
      have hidx : byteAt l (p - pos) = byteAt (l.drop 8) (p - (pos + 8)) := by
        unfold byteAt; rw [List.getElem?_drop, show 8 + (p - (pos + 8)) = p - pos by omega]
      rw [hidx]; exact hact
    · rw [v6_if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun _ _ _ hr => by cases hr⟩
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun es p a hr hm => ?_⟩
        simp only [Except.error.injEq] at hr; rw [← hr] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [v6_if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c5]
  by_cases c6 : nh = 50
  · rw [v6_if_t c6]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c6]
  split_ifs
  · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩

theorem ipv6HasError_optionUnrec_action (cfg : Ipv6Config) (pkt : Bytes) (pos a : Nat)
    (h : Ipv6HasError cfg pkt (.optionUnrecognized pos a)) :
    optionAction (byteAt pkt pos) = a := by
  obtain ⟨h40, hv6, hrest⟩ := h
  rcases hrest with he | ⟨hfit, hwalk⟩
  · unfold v6EarlyHbhError at he
    split_ifs at he with hc
    obtain ⟨_, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
    obtain ⟨hge, hlt, hact⟩ := hstop pos a he
    have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
      have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
        unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
      unfold slice byteAt at hlt2 ⊢
      rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
    rw [← hidx]; exact hact
  · unfold ipv6Walk at hwalk
    by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
    · rw [v6_if_t hmj] at hwalk
      by_cases h42 : pkt.length < 42
      · rw [v6_if_t h42] at hwalk
        rcases hwalk with hsm | ⟨es, heq, hm⟩
        · simp at hsm
        · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      rw [v6_if_f h42] at hwalk
      by_cases h48 : pkt.length < 48 + 8 * byteAt pkt 41
      · rw [v6_if_t h48] at hwalk
        rcases hwalk with hsm | ⟨es, heq, hm⟩
        · simp at hsm
        · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      · rw [v6_if_f h48] at hwalk; dsimp only at hwalk
        obtain ⟨hsoft, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
        cases hws : (walkOptions cfg true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
        | some e =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq
            simp only [List.mem_singleton] at hm; subst hm
            obtain ⟨hge, hlt, hact⟩ := hstop pos a hws
            have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
              have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
                unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
              unfold slice byteAt at hlt2 ⊢
              rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
            rw [← hidx]; exact hact
        | none =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm

    · rw [v6_if_f hmj] at hwalk
      obtain ⟨hsoft, hres⟩ := walkChain_unrec_action cfg (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
        (v6Payload pkt) (v6NextHeader pkt) 6 40 true
      rcases hwalk with hsm | ⟨es, heq, hm⟩
      · exact False.elim (hsoft pos a hsm)
      · obtain ⟨hge, hlt, hact⟩ := hres es pos a heq hm
        have hidx : byteAt (v6Payload pkt) (pos - 40) = byteAt pkt pos := by
          unfold v6Payload slice byteAt
          have hlt2 : pos - 40 < v6PacketPayloadLength pkt := by
            unfold v6Payload slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
          rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 40 + (pos - 40) = pos by omega]
        rw [← hidx]; exact hact

theorem chainUpperBy_of_walkChain_upper (past : Bool) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperBy past nh pos l = some (pr, at_) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperBy past nh pos l = some (pr, at_)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr pr at_ hres
  rw [walkChain.eq_def] at hres
  rw [chainUpperBy.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1] at hres; cases hres
  rw [v6_if_f c1] at hres
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t c2] at hres; cases hres
  rw [v6_if_f c2] at hres
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at hres
    have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by unfold nhHopByHop nhDestination nhRouting nhNoNext at *; omega
    have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by omega
    rw [v6_if_f hnc1, v6_if_t hc2]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hres; cases hres
    rw [v6_if_f hl2] at hres ⊢
    have hne44 : ¬ (nh = nhFragment ∧ be16 l 2 / 8 ≠ 0) := by
      unfold nhHopByHop nhDestination nhRouting nhFragment at *; intro h; omega
    rw [v6_if_f hne44]
    have hsz : extSize nh (byteAt l 1) = 8 + 8 * byteAt l 1 := by
      unfold extSize nhHopByHop nhDestination nhRouting nhFragment nhAuth at *
      rcases c3 with rfl | rfl | rfl <;> rfl
    have hne51 : ¬ (past = false ∧ nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)) := by
      unfold nhHopByHop nhDestination nhRouting nhAuth at *; intro h; have := h.2.1; omega
    rw [v6_if_f hne51, hsz]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hres
      rw [v6_dif_t hfit]
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hres
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hres; cases hres
        · rw [v6_if_f hsl] at hres
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            hres
      · rw [v6_if_f h43] at hres; dsimp only at hres
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            hres
    · rw [v6_dif_f hfit] at hres; cases hres
  rw [v6_if_f c3] at hres
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at hres
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl] at hres; cases hres
    rw [v6_if_f hpl] at hres
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8] at hres; cases hres
    rw [v6_dif_f hl8] at hres
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00] at hres; cases hres
    rw [v6_if_f h00] at hres
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at hres
      have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by rw [c4]; decide
      have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by rw [c4]; simp
      have hl2 : ¬ l.length < 2 := by omega
      have hne44 : ¬ (nh = nhFragment ∧ be16 l 2 / 8 ≠ 0) := fun h => h.2 hatom.1
      have hne51 : ¬ (past = false ∧ nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)) := by rw [c4]; intro h; cases h.2.1
      have hsz : extSize nh (byteAt l 1) = 8 := by rw [c4]; unfold extSize; simp
      have hfit : 8 ≤ l.length := by omega
      rw [v6_if_f hnc1, v6_if_t hc2, v6_if_f hl2, v6_if_f hne44, v6_if_f hne51, hsz, v6_dif_t hfit]
      exact ih (l.drop 8) (by simp [List.length_drop]; omega) (byteAt l 0) pos (pos + 8) false pr at_ hres
    · exfalso
      rw [v6_if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [v6_if_f c4] at hres
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [v6_if_f c5] at hres
  by_cases c6 : nh = 50
  · rw [v6_if_t c6] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [v6_if_f c6] at hres
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec] at hres
  injection hres with h1; injection h1 with hpr hat
  subst hpr; subst hat
  have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by omega
  have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by omega
  rw [v6_if_f hnc1, v6_if_f hnc2]

theorem chainUpperAt_of_walkChain_upper (pl basePl : Nat) (l : Bytes) (nh nhPos pos : Nat)
    (fromHdr : Bool) (pr at_ : Nat)
    (hres : (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_)) :
    chainUpperAt nh pos l = some (pr, at_) :=
  chainUpperBy_of_walkChain_upper false pl basePl l nh nhPos pos fromHdr pr at_ hres

theorem not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (p : Bytes) (group anyc : Bool)
    (hfit : 40 + v6PacketPayloadLength p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (pr at_ : Nat)
    (hres : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper pr at_)) (hne58 : pr ≠ 58) :
    ¬ carriesIcmp6ErrorOrRedirect ⟨p, group, anyc, false⟩ := by
  unfold carriesIcmp6ErrorOrRedirect; dsimp only
  have hlim : v6ErrorInspectLength p = 40 + v6PacketPayloadLength p := by
    unfold v6ErrorInspectLength
    have hneg : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ (v6ValidJumboField p).isNone = true) := by
      intro ⟨a, b, c⟩; exact hno_mj ⟨a, b, Option.isNone_iff_eq_none.mp c⟩
    rw [v6_if_f hneg]; omega
  rw [hlim, Nat.add_sub_cancel_left]
  unfold ipv6Walk at hres
  rw [v6_if_f hno_mj] at hres
  have hcu := chainUpperBy_of_walkChain_upper true (v6PacketPayloadLength p) (v6PayloadLength p)
    (v6Payload p) (v6NextHeader p) 6 40 true pr at_ hres
  rintro ⟨off, hcu', _⟩
  change chainUpperBy true (v6NextHeader p) 40 (v6Payload p) = some (nhIcmpv6, off) at hcu'
  rw [hcu] at hcu'
  simp only [Option.some.injEq, Prod.mk.injEq, nhIcmpv6] at hcu'
  exact hne58 hcu'.1

/-! ## Pointer and fragment-offset bounds from `walkOptions` / `walkChain` -/

theorem walkOptions_jumbo_pos (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos p : Nat), hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos p, hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length)) (fun l ih => ?_) l
  intro pos p hsp hstop
  cases l with
  | nil => rw [walkOptions.eq_def] at hstop; simp at hstop
  | cons b0 rest =>
    rw [walkOptions.eq_def] at hstop; dsimp only at hstop
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0] at hstop
      have := ih rest (by simp) (pos + 1) p (by omega) hstop
      simp only [List.length_cons] at *; omega
    rw [v6_if_f h0] at hstop
    cases rest with
    | nil => simp at hstop
    | cons b1 tail =>
      dsimp only at hstop
      by_cases hlt : b1.toNat > tail.length
      · rw [v6_if_t hlt] at hstop; simp at hstop
      rw [v6_if_f hlt] at hstop
      have hdrop_lt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      have hdrop_len : (pos + 2 + b1.toNat) + (tail.drop b1.toNat).length = pos + (b0 :: b1 :: tail).length := by
        simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [v6_if_t h1] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h1] at hstop
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at hstop
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at hstop; simp at hstop
        · rw [v6_if_f hl2] at hstop
          have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h5] at hstop
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at hstop
        by_cases hnhbh : ¬ hbh = true
        · rw [v6_if_t hnhbh] at hstop; simp at hstop
        rw [v6_if_f hnhbh] at hstop
        by_cases hl4 : b1.toNat ≠ 4
        · rw [v6_if_t hl4] at hstop; simp at hstop
        rw [v6_if_f hl4] at hstop
        by_cases hb0 : base ≠ 0
        · rw [v6_if_t hb0] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [v6_if_f hb0] at hstop
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535
        · rw [v6_if_t hle65] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [v6_if_f hle65] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h194] at hstop
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      · rw [v6_if_f hro] at hstop; simp at hstop

theorem walkOptions_stop_ne3 (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos' : Nat) (e : Ipv6Error),
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos' e,
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p))
    (fun l ih => ?_) l
  intro pos' e hs'
  cases l with
  | nil => rw [walkOptions.eq_def] at hs'; simp at hs'
  | cons b0 r0 =>
    rw [walkOptions.eq_def] at hs'; dsimp only at hs'
    by_cases h0 : b0.toNat = 0; · rw [v6_if_t h0] at hs'; exact ih r0 (by simp) _ _ hs'
    rw [v6_if_f h0] at hs'
    cases r0 with
    | nil => simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons b1 t0 =>
      dsimp only at hs'
      by_cases hl : b1.toNat > t0.length
      · rw [v6_if_t hl] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
      rw [v6_if_f hl] at hs'
      have hlt' : (t0.drop b1.toNat).length < (b0 :: b1 :: t0).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1; · rw [v6_if_t h1] at hs'; exact ih _ hlt' _ _ hs'
      rw [v6_if_f h1] at hs'
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at hs'
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        · rw [v6_if_f hl2] at hs'; exact ih _ hlt' _ _ hs'
      rw [v6_if_f h5] at hs'
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at hs'
        by_cases hnhbh : ¬ hbh = true
        · rw [v6_if_t hnhbh] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hnhbh] at hs'
        by_cases hl4 : b1.toNat ≠ 4
        · rw [v6_if_t hl4] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hl4] at hs'
        by_cases hb0 : base ≠ 0
        · rw [v6_if_t hb0] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hb0] at hs'
        by_cases hle65 : be32 (t0.take b1.toNat) 0 ≤ 65535
        · rw [v6_if_t hle65] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hle65] at hs'
        exact ih _ hlt' _ _ hs'
      rw [v6_if_f h194] at hs'
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at hs'; exact ih _ hlt' _ _ hs'
      · rw [v6_if_f hro] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem walkChain_pos_bounds (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool), nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr, nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr hnh_le
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1]; refine ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  rw [v6_if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [v6_if_t c2]
    refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
    simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
    omega
  rw [v6_if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [v6_if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit]; dsimp only
      obtain ⟨hf_n, he_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false (by omega)
      have hlen_n : (pos + (8 + 8 * byteAt l 1)) + (l.drop (8 + 8 * byteAt l 1)).length = pos + l.length := by
        simp [List.length_drop]; omega
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl]
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
        · rw [v6_if_f hsl]
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
      · rw [v6_if_f h43]
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some err =>
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
          cases e with
          | jumboMalformed p =>
            have hjb := walkOptions_jumbo_pos (decide (nh = nhHopByHop)) pos basePl
              (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2) p (by omega) hws
            have hcl : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
              unfold slice; simp [List.length_take, List.length_drop]; omega
            omega
          | hopByHopMisplaced _ | routingUnrecognized _ | fragmentTooLong _ =>
            exfalso
            obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ hws
            first | exact h1 _ rfl | exact h2 _ rfl | exact h3 _ rfl
          | _ => trivial
        | none =>
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [v6_dif_f hfit]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4]
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [v6_if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [v6_dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [v6_if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom]
      obtain ⟨hf_n, he_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false (by omega)
      have hlen_n : (pos + 8) + (l.drop 8).length = pos + l.length := by simp [List.length_drop]; omega
      exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
        have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [v6_if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun a h => ?_, fun _ _ h => (by cases h)⟩
        simp only [Except.ok.injEq, Ipv6Tail.fragmentData.injEq] at h; omega
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
        simp only [Except.error.injEq] at h; rw [← h] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · trivial
        · omega
  rw [v6_if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c5]
  by_cases c6 : nh = 50
  · rw [v6_if_t c6]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c6]
  split_ifs
  · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩

end IpLayerV6
