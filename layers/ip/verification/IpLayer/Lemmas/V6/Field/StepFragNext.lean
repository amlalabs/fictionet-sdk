import IpLayer.Lemmas.V6.Base.WalkChainEqWalkAux
import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `step_frag_next_spec`, `step_frag_end_spec`, `step_frag_spec`, `walk_loop_frag_props`, `walk_match_frag`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

section
open fictionet_proto_ip

private theorem step_frag_next_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val)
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
    obtain ⟨here, ⟨named, ext⟩ | ⟨named, atom⟩⟩ :=
      Ipv6Walk.step_shows Ipv6Walk.receiver_represents p bd nx a f fst hE hle hg
    all_goals subst f'
    · have hcext_v : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := named.imp_left And.left
      have hnext_vals : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val :=
        ⟨ext.next_at, ext.next_eq⟩
      have hfit_s : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by
        rw [hseg_b 1 (by omega), hseglen]; omega
      have hdrop_s : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
          Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
        rw [Ipv6Walk.seg_drop, hseg_b 1 (by omega), ← hnext_vals.1]
      have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
        rw [hseg_b 0 (by omega), Nat.add_zero, hnext_vals.2]
      obtain ⟨e, _, exts⟩ := (Ipv6Walk.walk_past_extension hE named ext f.val).2
      refine ⟨rfl, hlt, hle', by rcases hcext_v with h | h | h <;> simp [h], ⟨e, exts⟩, ?_⟩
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
    · have past := step_frag_next_atom_spec p bd a f fst hE n' a' atom
      rw [named]
      exact ⟨rfl, hlt, hle', Or.inr (Or.inr (Or.inr rfl)), past⟩

private theorem step_frag_end_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val)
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
  obtain ⟨named, hfe⟩ := Ipv6Walk.step_shows Ipv6Walk.receiver_represents p bd nx a f fst hE hle hg
  · have ha8 := hfe.header_fits
    refine ⟨named, hfe.at_eq, hfe.payload_le, ha8, hfe.not_atomic, hfe.more_aligned, hfe.reassembled_le, fun ho0 => ?_⟩
    have hzero := hfe.first_chain
    have hnatom := hfe.not_atomic
    obtain ⟨hnh0, hcc⟩ := hzero ho0
    have hm1 : be16 (wire p.val) (a.val + 2) % 2 = 1 := by by_contra h; exact hnatom ⟨ho0, h⟩
    have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
      rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
    have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
      rw [hseg_b 0 (by omega), Nat.add_zero]
    have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val :=
      Ipv6Walk.seg_drop (wire p.val) a.val bd.end.val 8
    refine ⟨hnh0, hcc, ?_, ?_⟩
    · obtain ⟨e, _, ⟨i, kind⟩, exts⟩ := Ipv6Walk.walk_ends_at_fragment hE hfe f.val fst
      change e.ext = .fragment (be16 (wire p.val) (a.val + 2) / 8) (decide (be16 (wire p.val) (a.val + 2) % 2 = 1)) i at kind
      refine ⟨e, ?_, i, by simpa [ho0, hm1] using kind⟩
      rw [named]
      change e ∈ (Ipv6Walk.WC Ipv6Walk.C p bd nhFragment f.val fst a.val).exts
      rw [exts]
      exact List.mem_singleton_self e
    · rw [named, chainUpperBy.eq_def]
      have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
      have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
      rw [v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
        v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
        v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
        v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
        v6_if_f (fun h : true = false ∧ nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
        hsz8,
        v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
        hb0_s, hdrop8]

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
    fun n' a' f' h => step_frag_next_spec p bd nx a f fst hE hle hend n' a' f' (h ▸ hg) (h ▸ hrel),
    fun at_f h => step_frag_end_spec p bd nx a f fst hE hle hend at_f (h ▸ hg)⟩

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

/-- A step past an extension header, against the receiver's options walk. -/
private theorem walk_match_frag_options (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val)) (nx n' : U8) (a a' : Usize)
    (ext : Ipv6Walk.ExtensionProps Ipv6Walk.C p bd nx n' a a') (kind : nx.val ≠ nhRouting) :
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) (decide (nx.val = nhHopByHop))
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  have inside := ext.inside
  have pass := ext.options_pass kind
  have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
  rw [next] at inside pass
  exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
    _ a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
    (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp pass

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
        have shown := (Ipv6Walk.step_shows Ipv6Walk.receiver_represents p bd nx a f fst hbd_le hle' hg_is).2
        have ext (other : nx.val ≠ nhFragment) : Ipv6Walk.ExtensionProps Ipv6Walk.C p bd nx n' a a' :=
          shown.elim And.right fun atom => absurd atom.1 other
        rcases hnx_ext with h0 | h60 | h43 | h44
        · have h0' : nx.val = 0 := h0
          have hfst_t : fst = true := by
            rcases shown with ⟨⟨_, first⟩ | other | other, _⟩ | ⟨other, _⟩
            · exact first
            all_goals exact absurd (h0'.symm.trans other) (by decide)
          have hmj_f : (true && (0 == 0) && (v6PayloadLength (wire p.val) == 0) && (validJumbo6 (wire p.val)).isNone) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases hpl0 : v6PayloadLength (wire p.val) = 0
            · right
              cases hvj : validJumbo6 (wire p.val) with
              | none => exfalso; exact hno_mj ⟨hpl0, by rw [← (hfst hfst_t).1, h0']; rfl, by simp [validJumbo6] at hvj; exact hvj⟩
              | some _ => rfl
            · left; right; exact hpl0
          have ext := ext (by rw [h0']; decide)
          have pass := walk_match_frag_options c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' ext (by rw [h0']; decide)
          rw [h0', show decide ((0 : Nat) = nhHopByHop) = true from rfl] at pass
          have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
          have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
          have hext_step := And.intro next (And.intro named pass)
          have inside := ext.inside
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
          have ext := ext (by rw [h60']; decide)
          have pass := walk_match_frag_options c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' ext (by rw [h60']; decide)
          rw [h60', show decide ((60 : Nat) = nhHopByHop) = false from rfl] at pass
          have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
          have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
          have hext_step := And.intro next (And.intro named pass)
          have inside := ext.inside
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
          have ext := ext (by rw [h43']; decide)
          have next : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) := ext.next_at
          have named : n'.val = byteAt (wire p.val) a.val := ext.next_eq
          have unused : byteAt (wire p.val) (a.val + 3) = 0 := ext.no_segments h43'
          have hrt_step := And.intro next (And.intro named unused)
          have inside := ext.inside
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
          have hat_step : Ipv6Walk.FragAtomProps p bd n' a a' :=
            shown.elim (fun ext => by rcases ext.1 with h | h | h <;> simp [h44', nhHopByHop, nhDestination, nhRouting] at h) And.right
          have hnext : n'.val = byteAt (wire p.val) a.val := hat_step.next_eq
          rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
            v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_t rfl,
            v6_if_f (by unfold payloadLength6; rw [← hbd_pay]; have := hat_step.payload_le; omega : ¬ payloadLength6 (wire p.val) > 65535),
            v6_if_f (by have := hat_step.header_fits; omega : ¬ limit6 (wire p.val) < a.val + 8),
            v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = 0 => hat_step.next_nonzero h.2),
            v6_if_t ⟨hat_step.offset_zero, hat_step.more_clear⟩,
            ← hat_step.next_at, ← hnext]
          exact hrec

end

end IpLayerV6
