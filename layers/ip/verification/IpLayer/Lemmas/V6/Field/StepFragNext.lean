import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `step_frag_next_spec`, `step_frag_end_spec`, `step_frag_spec`, `walk_loop_frag_props`, `walk_match_frag_hbh`, `walk_match_frag_dest`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

private theorem step_frag_next_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (n' : U8) (a' f' : Usize)
    (hg : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' f'))
    (hrel : Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val (.Next n' a' f')) :
    f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
    (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
    (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
      e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
    chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  · obtain ⟨hlt, hle', _, _⟩ := hrel
    have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
    have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
      Ipv6Walk.seg_length _ _ _ hE'
    have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _]; simp [hk]
    unfold ipv6.step at hg
    rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
      ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq] at hg
    split at hg; · simp at hg
    split at hg; · simp at hg
    split at hg
    · rename_i hne59 hnh0f hcext
      have hcext_v : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcext
        rcases hcext with (rfl | rfl) | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
        rintro ⟨h0, hnf⟩; apply hnh0f
        have hnx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0
        have hfstf : fst = false := Bool.eq_false_iff.mpr hnf
        simp [hnx0, hfstf]
      obtain ⟨hf'eq, _⟩ := ext_next_field p bd nx a f fst hE hle hcext_v h0f Ipv6Walk.C (fun _ => rfl) n' a' f' hg
      have hf'_u : f' = a := UScalar.eq_of_val_eq hf'eq
      subst f'
      -- Unfold `ipv6.extension` to get `a'.val = a.val + extSize nx.val (byteAt p (a.val + 1))` and `n'.val = byteAt p a.val`:
      have hnext_vals : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val := by
        unfold ipv6.extension at hg
        obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
        rw [hrem, bind_ok] at hg
        by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg; simp at hg
        rw [v6_if_f hlt2] at hg
        have ha2 : a.val + 2 ≤ bd.end.val := by
          have : ¬ rem.val < 2 := by scalar_tac
          omega
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        have hi1_eq : i1.val = a.val + 1 := hi1v
        obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
        rw [hi1_eq] at hb1v
        obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
        obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
        rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg
        by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg; simp at hg
        rw [v6_if_f hgt_s] at hg
        have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
        have hsz_le : a.val + sz.val ≤ bd.end.val := by
          have : ¬ sz.val > rem.val := by scalar_tac
          omega
        obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
        obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
        by_cases h43 : nx = ipv6.ROUTING
        · rw [v6_if_t h43] at hg
          obtain ⟨i5, hi5, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
          obtain ⟨b3, hb3, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by scalar_tac))
          rw [hi5, bind_ok, hb3, bind_ok] at hg
          by_cases hs0 : b3 != 0#u8
          · rw [v6_if_t hs0] at hg; obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg; simp at hg
          · rw [v6_if_f hs0, hnx1, bind_ok, ha1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
            exact ⟨by rw [← hg.2.1, ha1v, hsz_val], by rw [← hg.1, hnx1v]; rfl⟩
        · rw [v6_if_f h43] at hg
          obtain ⟨i5, hi5, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
          rw [show (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
              ok (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) from by split_ifs <;> rfl,
              bind_ok, hi5, bind_ok, ha1, bind_ok] at hg
          cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) bd.base with
          | ret res =>
            rw [ho, bind_ok] at hg
            cases res with
            | Err _ => simp at hg
            | Ok _ =>
              rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
              exact ⟨by rw [← hg.2.1, ha1v, hsz_val], by rw [← hg.1, hnx1v]; rfl⟩
          | vis _ _ => rw [ho] at hg; simp at hg
          | div => rw [ho] at hg; simp at hg
      have hfit_s : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by
        rw [hseg_b 1 (by omega), hseglen]; omega
      have hdrop_s : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
          Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
        rw [Ipv6Walk.seg_drop, hseg_b 1 (by omega), ← hnext_vals.1]
      have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
        rw [hseg_b 0 (by omega), Nat.add_zero, hnext_vals.2]
      refine ⟨rfl, hlt, hle', by rcases hcext_v with h | h | h <;> simp [h], ?_, ?_⟩
      · -- `walkChain` `.exts`:
        have h1 : nx.val ≠ nhNoNext := by rcases hcext_v with h | h | h <;> rw [h] <;> decide
        have h2 : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
          intro ⟨h0, hnf⟩; apply hnh0f; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UScalar.eq_of_val_eq h0, by cases fst <;> simp_all⟩
        have ha'_eq : a.val + (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = a'.val := by
          rw [hseg_b 1 (by omega)]; exact hnext_vals.1.symm
        by_cases h43 : nx.val = nhRouting
        · have hsl : ¬ byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 ≠ 0 := by
            intro hsl
            unfold ipv6.extension at hg
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
            rw [hrem, bind_ok, v6_if_f (by show ¬ rem.val < 2; omega)] at hg
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
            have hi1_eq : i1.val = a.val + 1 := hi1v
            obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
            rw [hi1_eq] at hb1v
            obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
            rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok,
              v6_if_f (by show ¬ sz.val > rem.val; omega),
              v6_if_t (UScalar.eq_of_val_eq (by rw [h43, ProtoIp.ipv6_ROUTING_eq]; rfl))] at hg
            obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
            have hi5_eq : i5.val = a.val + 3 := hi5v
            obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
            rw [hi5, bind_ok, hb3, bind_ok] at hg
            by_cases hb3z : b3 != 0#u8
            · rw [v6_if_t hb3z] at hg
              obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg; simp at hg
            · have hb3_0 : b3.val = 0 := by simpa using hb3z
              have hsl0 : byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 = 0 := by
                unfold slice byteAt
                rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 2 + 1 = 3 from rfl]
                change byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 3 = 0
                rw [hseg_b 3 (by omega), ← hi5_eq]
                exact (show byteAt (wire p.val) i5.val = b3.val from hb3v.symm).trans hb3_0
              exact hsl hsl0
          rw [walkChain.eq_def, v6_if_f h1, v6_if_f h2, v6_if_t hcext_v,
            v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
            v6_dif_t hfit_s]; dsimp only
          rw [hdrop_s, hb0_s, ha'_eq, v6_if_t h43, v6_if_f hsl]
          exact ⟨_, rfl⟩
        · have hws_none : (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2)
              (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2))).stop = none := by
            unfold ipv6.extension at hg
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
            rw [hrem, bind_ok, v6_if_f (by show ¬ rem.val < 2; omega)] at hg
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
            have hi1_eq : i1.val = a.val + 1 := hi1v
            obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
            rw [hi1_eq] at hb1v
            obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
            rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok,
              v6_if_f (by show ¬ sz.val > rem.val; omega),
              v6_if_f (fun e => h43 (by rw [e, ProtoIp.ipv6_ROUTING_eq]; rfl))] at hg
            obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
            have hi5_eq : i5.val = a.val + 2 := hi5v
            obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
            rw [show (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
                ok (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) from by split_ifs <;> rfl,
                bind_ok, hi5, bind_ok, ha1, bind_ok] at hg
            obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base (decide (nx.val = nhHopByHop)) a.val
              (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
            have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) bd.base = ok ro := by
              unfold ipv6.options
              by_cases h0 : nx = ipv6.HOP_BY_HOP
              · have h0v : nx.val = nhHopByHop := by rw [h0, ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl
                have hdec : decide (nx.val = nhHopByHop) = true := decide_eq_true h0v
                rw [hdec] at hro
                simp only [h0, ↓reduceIte, bind_ok]
                exact hro
              · have h0v : nx.val ≠ nhHopByHop := fun e => h0 (UScalar.eq_of_val_eq (by rw [e, ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl))
                have hdec : decide (nx.val = nhHopByHop) = false := decide_eq_false h0v
                rw [hdec] at hro
                simp only [h0, ↓reduceIte, bind_ok]
                exact hro
            rw [hopt_eq, bind_ok] at hg
            cases ro with
            | Err _ => simp at hg
            | Ok _ =>
              simp only [Ipv6Walk.OptRel] at hro_spec
              have hle_sz : a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ≤ bd.end.val := by omega
              have hseg_sl : Ipv6Walk.seg (wire p.val) i5.val a1.val =
                  slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2) := by
                rw [hseg_b 1 (by omega), hi5_eq, ha1v, hsz_val]
                unfold Ipv6Walk.seg slice
                rw [List.drop_drop, List.take_drop, List.take_take]
                congr 2; omega
              change (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val i5.val
                (Ipv6Walk.seg (wire p.val) i5.val a1.val)).stop = none at hro_spec
              rw [hseg_sl, hi5_eq] at hro_spec; exact hro_spec
          rw [walkChain.eq_def, v6_if_f h1, v6_if_f h2, v6_if_t hcext_v,
            v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
            v6_dif_t hfit_s]; dsimp only
          rw [hdrop_s, hb0_s, ha'_eq, v6_if_f h43, hws_none]
          exact ⟨_, rfl⟩
      · -- `chainUpperAt`:
        rw [chainUpperBy.eq_def]
        have h1 : ¬ (nx.val = nhNoNext ∨ nx.val = 50) := by rcases hcext_v with h | h | h <;> rw [h] <;> decide
        have h2 : nx.val = nhHopByHop ∨ nx.val = nhRouting ∨ nx.val = nhDestination ∨ nx.val = nhFragment ∨ nx.val = nhAuth := by
          rcases hcext_v with h | h | h <;> simp [h]
        have hnf : ¬ (nx.val = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0) := by
          intro ⟨h, _⟩; rcases hcext_v with h0 | h0 | h0 <;> (rw [h0] at h; cases h)
        have hnah : ¬ (true = false ∧ nx.val = nhAuth ∧ (extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨
            extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0)) := by
          intro ⟨h, _⟩; cases h
        have hsz_e : extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
            8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 := by
          unfold extSize; rcases hcext_v with h | h | h <;> simp [h, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
        rw [v6_if_f h1, v6_if_t h2, v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
          v6_if_f hnf, v6_if_f hnah, hsz_e, v6_dif_t hfit_s, hb0_s, hdrop_s,
          show a.val + (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = a'.val by
            rw [hseg_b 1 (by omega)]; exact hnext_vals.1.symm]
    split at hg
    · rename_i hne59 hnh0f hnext_ext h44
      subst h44
      exact step_frag_next_atom_spec p bd a f fst hE h40 hle hend n' a' f' hlt hle' hg
    split at hg
    · exfalso; exact ah_never_next p bd.end a hE hle n' a' f' hg
    split at hg
    · exfalso; exact esp_never_next p bd.end a hle n' a' f' hg
    · simp at hg

private theorem step_frag_end_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (at_f : Usize)
    (hg : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.End (.Fragment at_f))) :
    nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
    ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
    (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
    (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
    (be16 (wire p.val) (a.val + 2) / 8 = 0 →
      byteAt (wire p.val) a.val ≠ nhHopByHop ∧
      chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
      (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
          (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
      chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
        chainUpperBy true (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val)) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _]; simp [hk]
  unfold ipv6.step at hg
  rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
    ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq, ProtoIp.ipv6_ESP_eq] at hg
  split at hg; · simp at hg
  split at hg; · simp at hg
  split at hg; · exact absurd hg (ext_never_end p bd nx a f _)
  split at hg
  · rename_i _ _ _ h44
    subst h44
    have hfe :=
      frag_end_fragment_props p bd a at_f hE h40 hle hend hg
    have hat_eq := hfe.at_eq
    have hpl65 := hfe.payload_le
    have ha8 := hfe.header_fits
    have hnatom := hfe.not_atomic
    have halign := hfe.more_aligned
    have htot := hfe.reassembled_le
    have hzero := hfe.first_chain
    subst at_f
    refine ⟨rfl, rfl, hpl65, ha8, hnatom, halign, htot, fun ho0 => ?_⟩
    obtain ⟨hnh0, hcc⟩ := hzero ho0
    have hm1 : be16 (wire p.val) (a.val + 2) % 2 = 1 := by by_contra h; exact hnatom ⟨ho0, h⟩
    have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
      rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
    have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
      rw [hseg_b 0 (by omega), Nat.add_zero]
    have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val :=
      Ipv6Walk.seg_drop (wire p.val) a.val bd.end.val 8
    refine ⟨hnh0, hcc, ?_, ?_⟩
    · rw [walkChain.eq_def]
      have herrs_nil :
          ((if be16 (wire p.val) (a.val + 2) % 2 = 1 ∧ ((Ipv6Walk.seg (wire p.val) a.val bd.end.val).length - 8) % 8 ≠ 0
            then [Ipv6Error.fragmentMisaligned] else []) ++
           (if (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + ((Ipv6Walk.seg (wire p.val) a.val bd.end.val).length - 8) > 65535
            then [Ipv6Error.fragmentTooLong (a.val + 2)] else [])) = [] := by
        have h1 := halign hm1
        simp [hseglen, show bd.end.val - a.val - 8 = bd.end.val - (a.val + 8) by omega, h1, show ¬ (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) > 65535 by omega]
      have h1 : (44#u8 : U8).val = nhFragment := rfl
      rw [h1, v6_if_f (by decide : ¬ nhFragment = nhNoNext),
        v6_if_f (fun h : nhFragment = nhHopByHop ∧ ¬ fst = true => by cases h.1),
        v6_if_f (by decide : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting)),
        v6_if_t rfl, v6_if_f (by omega : ¬ bd.payload.val > 65535),
        v6_dif_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8),
        hbe2_s, hb0_s,
        v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = nhHopByHop => hnh0 h.2),
        v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1 => h.2 hm1)]; dsimp only
      rw [herrs_nil]; simp only [↓reduceIte, ho0, hm1]
      exact ⟨_, List.mem_singleton_self _, _, rfl⟩
    · rw [chainUpperBy.eq_def]
      have h1 : (44#u8 : U8).val = nhFragment := rfl
      have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
      have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
      rw [h1, v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
        v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
        v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
        v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
        v6_if_f (fun h : true = false ∧ nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
        hsz8,
        v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
        hb0_s, hdrop8]
  split at hg
  · exfalso
    have hah := Ipv6Walk.ah_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
    rw [hg, WP.spec_ok] at hah
    simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hah
    rw [walkChain.eq_def] at hah
    simp [nhAuth, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment] at hah
    split at hah <;> simp at hah
  split at hg
  · exfalso
    have hesp := Ipv6Walk.esp_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
    rw [hg, WP.spec_ok] at hesp
    simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hesp
    rw [walkChain.eq_def] at hesp
    simp [nhAuth, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment] at hesp
    split at hesp <;> simp at hesp
  · simp at hg

theorem step_frag_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst ⦃ g =>
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val g ∧
      (∀ n' a' f', g = .Next n' a' f' →
        f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
        (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
        (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
          e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
            (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
        chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
          chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val)) ∧
      (∀ at_f, g = .End (.Fragment at_f) →
        nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
        ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
        (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
        (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
        (be16 (wire p.val) (a.val + 2) / 8 = 0 →
          byteAt (wire p.val) a.val ≠ nhHopByHop ∧
          chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
          (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
              (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
          chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
            chainUpperBy true (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val))) ⦄ := by
  obtain ⟨g, hg, hrel⟩ := ok_of_spec (Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd nx a f fst hE h40 hle hend)
  rw [hg, WP.spec_ok]
  exact ⟨hrel,
    fun n' a' f' h => step_frag_next_spec p bd nx a f fst hE h40 hle hend n' a' f' (h ▸ hg) (h ▸ hrel),
    fun at_f h => step_frag_end_spec p bd nx a f fst hE h40 hle hend at_f (h ▸ hg)⟩

theorem walk_loop_frag_props (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val →
      (f.val = 6 ∨ (40 ≤ f.val ∧ f.val < a.val)) →
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val going →
      (∀ n' a' f', going = .Next n' a' f' →
        f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
        (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
        (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
          e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
            (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
        chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
          chainUpperBy true n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val)) →
      (∀ at_f, going = .End (.Fragment at_f) →
        nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
        ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
        (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
        (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
        (be16 (wire p.val) (a.val + 2) / 8 = 0 →
          byteAt (wire p.val) a.val ≠ nhHopByHop ∧
          chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
          (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
              (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
          chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
            chainUpperBy true (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val))) →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst ⦃ r =>
        ∀ at_f, r.2 = .End (.Fragment at_f) →
          40 ≤ at_f.val ∧ at_f.val + 8 ≤ bd.end.val ∧
          (r.1.val = 6 ∨ (40 ≤ r.1.val ∧ r.1.val < at_f.val)) ∧
          bd.payload.val ≤ 65535 ∧
          ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at_f.val + 2) % 2 = 1) ∧
          (be16 (wire p.val) (at_f.val + 2) % 2 = 1 → (bd.end.val - (at_f.val + 8)) % 8 = 0) ∧
          (at_f.val - 40) + 8 * (be16 (wire p.val) (at_f.val + 2) / 8) + (bd.end.val - (at_f.val + 8)) ≤ 65535 ∧
          (be16 (wire p.val) (at_f.val + 2) / 8 = 0 →
            chainComplete Ipv6Walk.C (byteAt (wire p.val) at_f.val) (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val) = true ∧
            (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
                (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
            chainUpperBy true nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
              chainUpperBy true (byteAt (wire p.val) at_f.val) (at_f.val + 8) (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst hn h40 hle hf hrel _ hend_f
    cases going with
    | Next _ _ _ => simp only [Ipv6Walk.StepRel] at hrel; omega
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]; intro at_f ht; injection ht with ht; subst ht
      obtain ⟨_, rfl, hpl, ha8, hna, hal, htot, hz⟩ := hend_f at_f rfl
      exact ⟨h40, ha8, hf, hpl, hna, hal, htot, fun ho0 => let ⟨_, hcc, hex, hcu⟩ := hz ho0; ⟨hcc, hex, hcu⟩⟩
  | succ n ih =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_f
    cases going with
    | Next n' a' f' =>
      obtain ⟨hf'_eq, hlt, hle', _, ⟨ehd, hexts⟩, hcu_eq⟩ := hnext n' a' f' rfl
      subst f'
      rw [ipv6.walk_loop]
      obtain ⟨g, hg, hgrel, hgnext, hgend⟩ := ok_of_spec (step_frag_spec p bd n' a' a false hE (by omega) hle' hend)
      rw [hg, bind_ok]
      have hrec := ih g n' a' a false (by omega) (by omega) hle' (Or.inr ⟨h40, hlt⟩) hgrel hgnext hgend
      apply WP.spec_mono hrec
      intro r hr at_f hat
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr at_f hat
      refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ho0 => ?_⟩
      obtain ⟨hcc, ⟨e, he, hi⟩, hcu⟩ := h8 ho0
      exact ⟨hcc, ⟨e, by rw [hexts]; exact List.mem_cons_of_mem _ he, hi⟩, hcu_eq.trans hcu⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]; intro at_f ht; injection ht with ht; subst ht
      obtain ⟨_, rfl, hpl, ha8, hna, hal, htot, hz⟩ := hend_f at_f rfl
      exact ⟨h40, ha8, hf, hpl, hna, hal, htot, fun ho0 => let ⟨_, hcc, hex, hcu⟩ := hz ho0; ⟨hcc, hex, hcu⟩⟩

private theorem walk_match_frag_hbh (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h0' : nx.val = 0) (hfst_t : fst = true)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) true
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0'
  simp only [hx0, hfst_t, ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
    show ¬ (0#u8 : U8) = 59#u8 from (by decide), show ¬ (0#u8 : U8) = 43#u8 from (by decide),
    decide_true, Bool.true_or, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 2 := hi5v
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
  rw [bind_ok, hi5, bind_ok, ha1, bind_ok] at hg_is
  obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base true a.val
    (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
  have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 ipv6.Carrier.HopByHop bd.base = ok ro := by unfold ipv6.options; simp only [bind_ok]; exact hro
  rw [hopt_eq, bind_ok] at hg_is
  cases ro with
  | Err _ => simp at hg_is
  | Ok _ =>
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    simp only [Ipv6Walk.OptRel] at hro_spec
    have hstop_none : (walkOptions Ipv6Walk.C true a.val bd.base.val (a.val + 2)
        (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))))).stop = none := by
      rw [← hi5_eq, ← hsz_val, ← ha1v]; exact hro_spec
    refine ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl, ?_⟩
    exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
      true a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
      (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp hstop_none

private theorem walk_match_frag_dest (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h60' : nx.val = 60)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) false
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx60 : nx = 60#u8 := UScalar.eq_of_val_eq h60'
  simp only [hx60, ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
    show ¬ (60#u8 : U8) = 59#u8 from (by decide), show ¬ (60#u8 : U8) = 0#u8 from (by decide),
    show ¬ (60#u8 : U8) = 43#u8 from (by decide),
    decide_true, Bool.or_true, Bool.true_or, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 2 := hi5v
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
  rw [bind_ok, hi5, bind_ok, ha1, bind_ok] at hg_is
  obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base false a.val
    (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
  have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 ipv6.Carrier.Destination bd.base = ok ro := by unfold ipv6.options; simp only [bind_ok]; exact hro
  rw [hopt_eq, bind_ok] at hg_is
  cases ro with
  | Err _ => simp at hg_is
  | Ok _ =>
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    simp only [decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    simp only [Ipv6Walk.OptRel] at hro_spec
    have hstop_none : (walkOptions Ipv6Walk.C false a.val bd.base.val (a.val + 2)
        (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))))).stop = none := by
      rw [← hi5_eq, ← hsz_val, ← ha1v]; exact hro_spec
    refine ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl, ?_⟩
    exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
      false a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
      (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp hstop_none

private theorem walk_match_frag_rt (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h43' : nx.val = 43)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    byteAt (wire p.val) (a.val + 3) = 0 := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx43 : nx = 43#u8 := UScalar.eq_of_val_eq h43'
  simp only [hx43, ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq,
    show ¬ (43#u8 : U8) = 59#u8 from (by decide), show ¬ (43#u8 : U8) = 0#u8 from (by decide),
    decide_true, Bool.or_true, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 3 := hi5v
  obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
  rw [hi5, bind_ok, hb3, bind_ok] at hg_is
  by_cases hb3z : b3 != 0#u8
  · rw [v6_if_t hb3z] at hg_is; obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg_is; simp at hg_is
  · rw [v6_if_f hb3z] at hg_is
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
    simp only [decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ha1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    exact ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl,
      (show byteAt (wire p.val) (a.val + 3) = b3.val from by rw [← hi5_eq]; exact hb3v.symm).trans (by simpa using hb3z)⟩

/-- What `ipv6.step` moving past an atomic Fragment header at `a` to `a'` shows. -/
structure FragAtomProps (p : Slice U8) (bd : ipv6.Bounds) (n' : U8) (a a' : Usize) : Prop where
  payload_le : bd.payload.val ≤ 65535
  header_fits : a.val + 8 ≤ bd.end.val
  next_at : a'.val = a.val + 8
  next_eq : n'.val = byteAt (wire p.val) a.val
  offset_zero : be16 (wire p.val) (a.val + 2) / 8 = 0
  more_clear : be16 (wire p.val) (a.val + 2) % 2 = 0
  next_nonzero : byteAt (wire p.val) a.val ≠ 0

private theorem walk_match_frag_atom (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_40 : bd.end.val = 40 + bd.payload.val)
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (h40a' : 40 ≤ a.val) (hle' : a.val ≤ bd.end.val) (h44' : nx.val = 44)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    FragAtomProps p bd n' a a' := by
  have hx44 : nx = 44#u8 := UScalar.eq_of_val_eq h44'
  have hg_frag : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a = ok (.Next n' a' a) := by
    unfold ipv6.step at hg_is
    rw [hx44, ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_FRAGMENT_eq] at hg_is
    rw [v6_if_f (by decide : ¬ (44#u8 : U8) = 59#u8),
      v6_if_f (by simp : ¬ ((decide ((44#u8 : U8) = 0#u8) && decide (¬ fst = true)) = true)),
      v6_if_f (by decide : ¬ (((decide ((44#u8 : U8) = 0#u8) || decide ((44#u8 : U8) = 60#u8)) || decide ((44#u8 : U8) = 43#u8)) = true)),
      v6_if_t rfl] at hg_is
    exact hg_is
  unfold ipv6.fragment at hg_frag; rw [ProtoIp.ipv6_PAYLOAD_MAX_eq] at hg_frag
  by_cases hp : bd.payload > 65535#usize; · rw [v6_if_t hp] at hg_frag; simp at hg_frag
  rw [v6_if_f hp] at hg_frag
  have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_frag
  by_cases hlt8 : rem < 8#usize; · rw [v6_if_t hlt8] at hg_frag; simp at hg_frag
  rw [v6_if_f hlt8] at hg_frag
  have ha8 : a.val + 8 ≤ bd.end.val := by
    have : ¬ rem.val < 8 := by scalar_tac
    omega
  obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  rw [hi1v] at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx1, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg_frag
  set offU : Usize := UScalar.cast .Usize i2
  have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
  have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
    rw [hi3v, hwordv]; rfl
  by_cases h0hbh : ((offU = 0#usize) && (nx1 = ipv6.HOP_BY_HOP)) = true
  · rw [v6_if_t h0hbh] at hg_frag; simp at hg_frag
  rw [v6_if_f h0hbh] at hg_frag
  by_cases hat : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
  · rw [v6_if_t hat] at hg_frag
    obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    rw [ha8_ok, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_frag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
    have hne1 : be16 (wire p.val) (a.val + 2) % 2 ≠ 1 := fun h1 => hat.2 (UScalar.eq_of_val_eq (by rw [hm_v, h1]; rfl))
    have hnx1v' : nx1.val = byteAt (wire p.val) a.val := hnx1v
    refine
      { payload_le := hpl_le
        header_fits := ha8
        next_at := by rw [← hg_frag.2.1, ha8v]; rfl
        next_eq := by rw [← hg_frag.1, hnx1v']
        offset_zero := by rw [← hoff_v, hat.1]; rfl
        more_clear := by omega
        next_nonzero := fun h0 => h0hbh (by
          have hnx_hbh : nx1 = ipv6.HOP_BY_HOP := UScalar.eq_of_val_eq (by rw [hnx1v', h0, ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl)
          simp [hat.1, hnx_hbh]) }
  · rw [v6_if_f hat] at hg_frag
    exfalso
    obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
    obtain ⟨bm, hbm, _⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
    rw [hlenU, bind_ok, hbm, bind_ok] at hg_frag; split at hg_frag; · simp at hg_frag
    obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [ProtoIp.ipv6_HEADER_eq]; scalar_tac))
    have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, ProtoIp.ipv6_HEADER_eq]; rfl
    have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
    have hoff_lt : offU.val < 8192 := by rw [hoff_v]; have := IpLayerWire.beNat_lt (wire p.val) (a.val + 2) 2; unfold be16; omega
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hle' hbd_40 hpl_le hoff_lt hi4v; scalar_tac))
    obtain ⟨i6, hi6, _⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hle' hbd_40 hpl_le hoff_lt hi4v hi5v hlen_v; scalar_tac))
    rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg_frag; split at hg_frag; · simp at hg_frag
    obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    have ha8_eq : a8.val = a.val + 8 := ha8v
    obtain ⟨b1, hb1, _⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx1 a8 bd.end (by omega) hbd_le (by scalar_tac))
    have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx1 a8 bd.end = ok b1 := hb1
    rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg_frag; split at hg_frag <;> simp at hg_frag

theorem walk_match_frag (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (at_f fld : Usize)
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ v6ValidJumboField (wire p.val) = none))
    (hbd_le : bd.end.val ≤ p.length) (hbd_40 : bd.end.val = 40 + bd.payload.val)
    (hbd_pay : bd.payload.val = v6PacketPayloadLength (wire p.val))
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (hlim_eq : bd.end.val = limit6 (wire p.val)) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool) (fuel : Nat),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val → bd.end.val - a.val < fuel →
      (fst = true → nx.val = v6NextHeader (wire p.val) ∧ a.val = 40) →
      ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok going →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst = ok (fld, .End (.Fragment at_f)) →
      walk (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (multicast6 (destination6 (wire p.val)))
        fuel nx.val a.val f.val fst = .fragment at_f.val fld.val := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst fuel _ h40a' hle' _ _ hg_is hlp
    have hst := step_frag_spec p bd nx a f fst hbd_le h40a' hle' hbd_40
    rw [hg_is, WP.spec_ok] at hst
    cases going with
    | Next n' a' f' => have := (hst.2.1 n' a' f' rfl).2.1; have := (hst.2.1 n' a' f' rfl).2.2.1; omega
    | Refused _ => rw [ipv6.walk_loop] at hlp; simp at hlp
    | End t =>
      rw [ipv6.walk_loop, ok.injEq, Prod.mk.injEq, ipv6.Step.End.injEq] at hlp
      obtain ⟨rfl, rfl⟩ := hlp
      have := (hst.2.2 at_f rfl).2.2.2.1; omega
  | succ n ih =>
    intro going nx a f fst fuel hn' h40a' hle' hfl hfst hg_is hlp
    have hst := step_frag_spec p bd nx a f fst hbd_le h40a' hle' hbd_40
    rw [hg_is, WP.spec_ok] at hst
    cases fuel with
    | zero => omega
    | succ fl =>
      cases going with
      | Refused _ => rw [ipv6.walk_loop] at hlp; simp at hlp
      | End t =>
        rw [ipv6.walk_loop, ok.injEq, Prod.mk.injEq, ipv6.Step.End.injEq] at hlp
        obtain ⟨rfl, rfl⟩ := hlp
        obtain ⟨hnx44, rfl, hpl65', ha8', hna', _, _, hz0'⟩ := hst.2.2 at_f rfl
        rw [walk]
        have h44' : nx.val = 44 := hnx44
        have hpl_le' : ¬ payloadLength6 (wire p.val) > 65535 := by unfold payloadLength6; rw [← hbd_pay]; omega
        have hlim_ge' : ¬ limit6 (wire p.val) < at_f.val + 8 := by omega
        have hnot_0hbh : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at_f.val = 0) :=
          fun ⟨ho0, h0⟩ => (hz0' ho0).1 h0
        have hnot_at : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ be16 (wire p.val) (at_f.val + 2) % 2 = 0) :=
          fun ⟨ho0, hm0⟩ => hna' ⟨ho0, by omega⟩
        rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
          v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
          v6_if_t rfl, v6_if_f hpl_le', v6_if_f hlim_ge', v6_if_f hnot_0hbh, v6_if_f hnot_at]
      | Next n' a' f' =>
        obtain ⟨hf'_eq, hlt', hle'', hnx_ext, _, _⟩ := hst.2.1 n' a' f' rfl
        subst f'
        rw [ipv6.walk_loop] at hlp
        obtain ⟨g', hg', _⟩ := ok_of_spec (Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd n' a' a false hbd_le (by omega) hle'' hbd_40)
        rw [hg', bind_ok] at hlp
        have hrec := ih g' n' a' a false fl (by omega) (by omega) hle'' (by omega) (fun h => by cases h) hg' hlp
        rw [walk]
        rcases hnx_ext with h0 | h60 | h43 | h44
        · have h0' : nx.val = 0 := h0
          have hfst_t : fst = true := by
            cases hf_c : fst with
            | true => rfl
            | false =>
              exfalso; unfold ipv6.step at hg_is
              rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_HOP_BY_HOP_eq] at hg_is
              have hx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0'
              simp [hx0, hf_c] at hg_is
          have hmj_f : (true && (0 == 0) && (v6PayloadLength (wire p.val) == 0) && (validJumbo6 (wire p.val)).isNone) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases hpl0 : v6PayloadLength (wire p.val) = 0
            · right
              cases hvj : validJumbo6 (wire p.val) with
              | none => exfalso; exact hno_mj ⟨hpl0, by rw [← (hfst hfst_t).1, h0']; rfl, by simp [validJumbo6] at hvj; exact hvj⟩
              | some _ => rfl
            · left; right; exact hpl0
          have hext_step := walk_match_frag_hbh c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' f fst hle' h0' hfst_t hg_is
          rw [h0', hfst_t, v6_if_f (by decide : ¬ (0 : Nat) = 59),
            v6_if_f (by decide : ¬ ((0 : Nat) = 0 ∧ true = false)),
            v6_if_f (by decide : ¬ (0 : Nat) = 44),
            v6_if_t (Or.inl rfl : (0 : Nat) = 0 ∨ (0 : Nat) = 60 ∨ (0 : Nat) = 43)]; dsimp only
          rw [hmj_f, v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_f (by decide : ¬ (0 : Nat) = 43), show ((0 : Nat) == 0) = true from rfl,
            hext_step.2.2, v6_if_f (by decide : ¬ false = true), ← hext_step.1, ← hext_step.2.1]
          exact hrec
        · have h60' : nx.val = 60 := h60
          have hext_step := walk_match_frag_dest c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' f fst hle' h60' hg_is
          rw [h60', v6_if_f (by decide : ¬ (60 : Nat) = 59),
            v6_if_f (fun h : (60 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_f (by decide : ¬ (60 : Nat) = 44),
            v6_if_t (Or.inr (Or.inl rfl) : (60 : Nat) = 0 ∨ (60 : Nat) = 60 ∨ (60 : Nat) = 43)]; dsimp only
          rw [show ((60 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
            v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_f (by decide : ¬ (60 : Nat) = 43), hext_step.2.2, v6_if_f (by decide : ¬ false = true),
            ← hext_step.1, ← hext_step.2.1]
          exact hrec
        · have h43' : nx.val = 43 := h43
          have hrt_step := walk_match_frag_rt p bd hbd_le nx n' a a' f fst hle' h43' hg_is
          rw [h43', v6_if_f (by decide : ¬ (43 : Nat) = 59),
            v6_if_f (fun h : (43 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_f (by decide : ¬ (43 : Nat) = 44),
            v6_if_t (Or.inr (Or.inr rfl) : (43 : Nat) = 0 ∨ (43 : Nat) = 60 ∨ (43 : Nat) = 43)]; dsimp only
          rw [show ((43 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
            v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_t rfl, v6_if_t hrt_step.2.2, ← hrt_step.1, ← hrt_step.2.1]
          exact hrec
        · have h44' : nx.val = 44 := h44
          have hat_step := walk_match_frag_atom p bd hbd_le hbd_40 nx n' a a' f fst h40a' hle' h44' hg_is
          rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
            v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_t rfl,
            v6_if_f (by unfold payloadLength6; rw [← hbd_pay]; have := hat_step.payload_le; omega : ¬ payloadLength6 (wire p.val) > 65535),
            v6_if_f (by have := hat_step.header_fits; omega : ¬ limit6 (wire p.val) < a.val + 8),
            v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = 0 => hat_step.next_nonzero h.2),
            v6_if_t ⟨hat_step.offset_zero, hat_step.more_clear⟩,
            ← hat_step.next_at, ← hat_step.next_eq]
          exact hrec

end

end IpLayerV6
