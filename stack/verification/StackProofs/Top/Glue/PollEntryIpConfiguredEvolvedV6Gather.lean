import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6GatherMarked
import IpLayer.Lemmas.SpecFields.FragEvent6
import IpLayer.Lemmas.V4.Timeout

/-! Evolved IPv6 fragment gathering (`v6.gather`) directly on `IpEvolvedInv`
with arbitrary live static routes `r4`/`r6`, preserving retained legacy IPv4
reassemblies and owed frames while emitting exact `IpEvolvedEv` witnesses. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6G2 (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6GatherEvolved

variable {R MB : Usize}

/-- Native `v6.gather` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`. -/
theorem v6_gather_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress} (fits : taken.Fits6 e6)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  have hdfp := decode_fragment_props c e4 e6 g4 g6 p h at_f hdec htail
  have h40_atf := hdfp.at_ge_40; have hatf8_le := hdfp.header_fits; have hend_le := hdfp.end_le
  have hlim_eq := hdfp.end_eq; have hfld_pos := hdfp.field_pos
  have hwf_frag := hdfp.walk_eq; have hqueue := hdfp.queueable; have hzero_props := hdfp.first_fragment
  rw [← walkFrom_taking (taken := taken)] at hwf_frag
  have hwf6 : WellFormed6 (wire p.val) :=
    ⟨by simpa [wire_length] using h40, hv6, by
      have hlim_def : 40 + payloadLength6 (wire p.val) = limit6 (wire p.val) := rfl
      have : (wire p.val).length = p.length := wire_length p.val; omega⟩
  have hnot_acc : ∀ pr pos, ¬ Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) pr pos := by
    intro pr pos hacc; have := hacc.2.2; rw [hwf_frag] at this; cases this
  have hstep_drop_all : ∀ q' : Whole.State,
      Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q' (.recv6 (wire p.val) (IpLayerV4.castOf cast != .unicast) .none) q' :=
    fun q' => ⟨Or.inl ⟨fun ⟨pr, pos, hacc, _⟩ => hnot_acc pr pos hacc, fun ⟨pos, hacc⟩ => hnot_acc 58 pos hacc⟩, rfl⟩
  have hdrop0 : v6.gather mem s now cast p h at_f = ok (.Done, s) →
      ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := fun hrun =>
    ⟨.Done, s, {
      gather_ok := hrun
      arrival := ⟨s, q, [], Or.inl ⟨rfl, rfl, rfl⟩, hinv, hinv6, rfl, Or.inl ⟨rfl, rfl, hstep_drop_all q⟩⟩ }⟩
  obtain ⟨of, hfrag_op, hfrag_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  cases of with
  | none => exact hdrop0 (by unfold v6.gather; exact v6_step_bind hfrag_op rfl)
  | some f =>
    obtain ⟨fragmentFits, hf_next_drop, hf_off_drop, hf_more_drop, hf_id_drop⟩ := hfrag_spec
    have hbyte_drop : ∀ k, byteAt ((wire p.val).drop at_f.val) k = byteAt (wire p.val) (at_f.val + k) := fun k => by
      unfold byteAt; rw [List.getElem?_drop]
    have hbe16_drop : be16 ((wire p.val).drop at_f.val) 2 = be16 (wire p.val) (at_f.val + 2) := by
      unfold be16 beNat; simp [List.range_succ, hbyte_drop]
    have hbe32_drop : be32 ((wire p.val).drop at_f.val) 4 = be32 (wire p.val) (at_f.val + 4) := by
      unfold be32 beNat; simp [List.range_succ, hbyte_drop]
    have hf_next : f.next_header.val = fragNext (wire p.val) at_f.val := by
      unfold fragNext; rw [← Nat.add_zero at_f.val, ← hbyte_drop 0]; exact hf_next_drop
    have hf_off : f.offset.val = fragOffset (wire p.val) at_f.val := by
      unfold fragOffset; rw [← hbe16_drop]; exact hf_off_drop
    have hf_more : f.more = fragMore (wire p.val) at_f.val := by
      unfold fragMore; rw [← hbe16_drop]; exact hf_more_drop
    have hf_id : f.identification.val = fragId (wire p.val) at_f.val := by
      unfold fragId; rw [← hbe32_drop]; exact hf_id_drop
    have hfo_lt : f.offset.val < 8192 := by
      rw [hf_off]; unfold fragOffset
      have hbe_lt : be16 (wire p.val) (at_f.val + 2) < 65536 := by
        unfold be16 beNat; rw [show List.range 2 = [0, 1] from rfl]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        have h0 : byteAt (wire p.val) (at_f.val + 2) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2]? with | none => simp | some x => simpa using x.toNat_lt
        have h1 : byteAt (wire p.val) (at_f.val + 2 + 1) < 256 := by unfold byteAt; cases (wire p.val)[at_f.val + 2 + 1]? with | none => simp | some x => simpa using x.toNat_lt
        omega
      omega
    have h65536_max : (65536 : Nat) ≤ Usize.max := by clear * -; scalar_tac
    have hp_max : p.length ≤ Usize.max := by scalar_tac
    let foU : Usize := UScalar.cast .Usize f.offset
    have hfoU_val : foU.val = f.offset.val := U16.cast_Usize_val_eq f.offset
    obtain ⟨startU, hstart_op, hstart_val⟩ := ok_of_spec
      (UScalar.mul_spec (x := foU) (y := 8#usize) (by rw [UScalar.max_USize_eq, show (8#usize : Usize).val = 8 from rfl]; omega))
    have hstart_eq : startU.val = 8 * fragOffset (wire p.val) at_f.val := by
      rw [hstart_val, hfoU_val, hf_off]; exact Nat.mul_comm _ 8
    obtain ⟨i1, hi1_op, hi1_val⟩ := ok_of_spec
      (Usize.add_spec (x := at_f) (y := 8#usize) (Nat.le_trans (Nat.le_trans hatf8_le hend_le) hp_max))
    obtain ⟨data, hdata_op, hdata_val, hdata_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := i1, «end» := h.end } p
        (by show i1.val ≤ h.end.val; rw [hi1_val, show (8#usize : Usize).val = 8 from rfl]; omega) hend_le)
    dsimp only at hdata_val hdata_len; rw [hi1_val] at hdata_val hdata_len
    have hdata_w : wire data.val = slice (wire p.val) (at_f.val + 8) (limit6 (wire p.val) - (at_f.val + 8)) := by
      rw [hdata_val, ← hlim_eq]; unfold slice List.slice; simp [wire_take, wire_drop]
    obtain ⟨bemp, hbemp_op, hbemp_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
    by_cases hemp : bemp = true
    · exact hdrop0 (by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hemp, ↓reduceIte])
    have hbemp_f : bemp = false := Bool.eq_false_iff.mpr hemp
    have hdl_pos : 0 < data.length := by
      by_contra h0; have := hbemp_iff.mpr (by omega); rw [hbemp_f] at this; cases this
    by_cases hgt_hd : at_f > reasm.HEAD
    · exact hdrop0 (by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd])
    have hatf_128 : at_f.val ≤ 128 := by
      have : ¬ (128 < at_f.val) := fun hc => hgt_hd (by show (reasm.HEAD : Usize).val < at_f.val; simp [reasm.HEAD]; omega)
      omega
    by_cases hgt_dm : Slice.len data > s.reasm.data_max
    · exact hdrop0 (by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm])
    have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
      have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac)
      omega
    obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
    by_cases hgt_rem : startU > remU
    · exact hdrop0 (by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte])
    have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
      have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac)
      rw [hrem_val, Slice.len_val] at this; omega
    let eff : U64 := if now > s.host.now then now else s.host.now
    have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = t := by rw [ht]; dsimp only [eff]; split_ifs with hgt <;> scalar_tac
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val, ht]; exact Nat.le_max_right _ _
    have heff_lt : eff.val < U64.max := by rw [heff_val]; exact ht_lt
    obtain ⟨_, _, _, hrm_o⟩ := hinv.slots
    have hdm_b := hrm_o.wf.dataMaxBound
    obtain ⟨endU, hend_op, hend_val⟩ := ok_of_spec
      (UScalar.add_spec (x := startU) (y := Slice.len data) (by rw [UScalar.max_USize_eq]; show startU.val + data.length ≤ _; omega))
    have hend_eq : endU.val = startU.val + data.length := hend_val
    let key : reasm.Key :=
      { source := h.source, destination := h.destination, id := f.identification, version := .V6, protocol := 0#u8 }
    have hcanon : KeyCanonical key := rfl
    have hsrc_nb : source6 (wire p.val) = natBytes 16 h.source.val := by
      rw [source6_eq _ (by simpa [wire_length] using h40), hsrc]
    have hdst_nb : destination6 (wire p.val) = natBytes 16 h.destination.val := by
      rw [destination6_eq _ (by simpa [wire_length] using h40), hdst]
    have hkey_eq : keyOf key = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val) := by
      unfold keyOf; dsimp only [key]; rw [← hsrc_nb, ← hdst_nb, hf_id]
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := by
      rw [hkey_eq]; unfold timeout v6.REASSEMBLY_MS; rfl
    have hto_eq_o := hto_eq
    rename' s => s_o, q => q_o, hinv => hinv_o, hinv6 => hinv6_o
    obtain ⟨s, q, pre, hexp⟩ := expire_key6_evolved s_o q_o hinv_o hinv6_o hunf key hcanon rfl eff heff_ge heff_lt
    have hinv := hexp.inv; have hinv6 := hexp.reasm6
    have hdmx := hexp.data_max; have heff_ge : s.host.now.val ≤ eff.val := hexp.now_le
    have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hdmx]; exact hfit_dm_o
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := hto_eq_o
    have hdm_pos : 0 < s.reasm.data_max.val := by
      have h1 := hinv.dataRoom; have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := IpLayerV4.hostOf_limit4_ge hinv.cfgOk; omega
    have hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he => hunf e (hexp.reasm_subset e he)
    have hpre_ok : (pre = [] ∧ s = s_o ∧ q = q_o) ∨
        (∃ k_e owe sg6, pre = [.routed (.expireReasm6 eff.val k_e owe) eff.val none sg6] ∧
          (∀ gw, sg6 = some gw → ∃ dst6, LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 eff.val (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q_o
            (.expireReasm6 eff.val k_e owe) q ∧
          s.host.now = eff ∧ q.sent4 = q_o.sent4) := by
      rcases hexp.pre_cases with h | ⟨owe, sg6, h1, h2, h3, h4, h5⟩
      · exact Or.inl h
      · exact Or.inr ⟨keyOf key, owe, sg6, h1, h2, h3, h4, h5⟩
    have fin : (∃ a s', v6.gather mem s_o now cast p h at_f = ok (a, s') ∧
          FragBody6Evolved (times := times) c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s q a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) →
        ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) :=
      fun ⟨a, s', hr, body⟩ => ⟨a, s', {
        gather_ok := hr
        arrival := ⟨s, q, pre, hpre_ok, hinv, hinv6, hexp.sent4, body⟩ }⟩
    obtain ⟨rCfg, life, hto_r, hrm⟩ := hinv.slots.reads hinv.within
    have hto_r_key : life (keyOf key) = v6.REASSEMBLY_MS.val :=
      (hto_r.timeout6 ⟨_, _, _, hkey_eq⟩ (hostOf c e4 e6 g4 g6)).trans hto_eq
    obtain ⟨atIdx, r0, hslot_post⟩ :=
      v4_slot_for_spec mem rCfg s.reasm q.reasm key eff v6.REASSEMBLY_MS
        hrm hcanon hinv.holdNone hdm_pos hto_r_key
    have hslot_for := hslot_post.run; have hat_le := hslot_post.idx_le
    have hcnt0 := hslot_post.count; have hdm0 := hslot_post.data_max; have hhold0 := hslot_post.holding
    by_cases hat_eq : atIdx = r0.count
    · obtain ⟨hr0_eq, _⟩ := hslot_post.no_slot (by rw [hat_eq, hcnt0])
      exact fin ⟨.Done, s, by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        refine v6_step_bind heff_ok (v6_step_bind hend_op (v6_step_bind hexp.expire_key_ok (v6_step_bind hslot_for ?_)))
        change (if atIdx = r0.count then _ else _) = _; simp only [hat_eq, ↓reduceIte, hr0_eq],
        Or.inl ⟨rfl, rfl, hstep_drop_all q⟩⟩
    · have hat_lt : atIdx.val < s.reasm.count.val := by
        have : atIdx.val ≠ s.reasm.count.val := fun e => hat_eq (UScalar.eq_of_val_eq (by rw [hcnt0]; exact e))
        omega
      have hat_lt0 : atIdx.val < r0.count.val := by rw [hcnt0]; exact hat_lt
      obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hslot_post.slot hat_lt
      obtain ⟨ss0, bs0, hsl0⟩ := hrinv0.wf.memSlices
      have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
      have hcnt0_le := hsl0.count_le; have hblen0 := hsl0.memory_fit
      have hswfs0 := hsl0.slot_wf; have hheld0 := hsl0.held_iff
      obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hss0 hbs0
      let k := Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
      let g := piece6 (wire p.val) (limit6 (wire p.val)) at_f.val
      let z0 := zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (IpLayerV4.castOf cast != .unicast) g
      have hg_start : g.start = startU.val := hstart_eq.symm
      have hg_bytes : g.bytes = wire data.val := hdata_w.symm
      have hg_finish : g.finish = endU.val := by unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, hend_eq]
      have hg_more : g.more = f.more := hf_more.symm
      have hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4 := rfl
      have haligned : Aligned g := hqueue.1
      have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := ⟨_, _, _, rfl⟩
      have hq_nab : q_base.abandoned = false := by
        rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
        · exact hab
        · rw [hgath0] at hab; cases hab
      let hasOv : Prop := ∃ h0 ∈ q_base.fragments, Overlap g h0
      let r_new : Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g]
          last := if g.more then q_base.last else some g.finish
          zero := match q_base.zero with | some z' => some z' | none => z0 }
      let r_next : Reassembly := if hasOv then { q_base with abandoned := true } else r_new
      have hcases : Whole.SlotTable4 q k t s.reasm.count.val qr0 := by
        have hc := hqr0_cases; rw [hkey_eq, heff_val] at hc; exact hc
      have hmem0' : (k, q_base) ∈ qr0 := by
        show (Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val), q_base) ∈ qr0
        rw [← hkey_eq]; exact hmem0
      obtain ⟨ev0, kr, hev0, hkr, hmem_rest_iff, hqb, hpresent, hstep1, hstep1_held⟩ :=
        Whole.frag6_event (cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (ch := ipChoices) (group := IpLayerV4.castOf cast != .unicast)
          (field := h.field.val) rfl hinv.heldNone hwf6 haddr hwf_frag (queueable_taking.2 hqueue) hunfq hinv.slotsFrozen qr0 q_base
          hmem0' hq_nab hcases
          (fun qx hm => by have hfr := hexp.key_unexpired qx (by rw [hkey_eq]; exact hm); rw [hkey_eq, heff_val] at hfr; exact hfr)
      let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ kr))
      let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_next)] }
      have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hrm.pairwise kr
      have hnot_in_rest : ∀ qx, (k, qx) ∉ qrRest := fun qx hm => hkr _ hm rfl
      have hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest :=
        fun k0 r0' hm0 hk0 => hinv6 k0 r0' (List.mem_filter.mp hm0).1 hk0
      have hstep1_drop : ∃ ev1 q1x, Whole.Frag6Ev t (wire p.val) (IpLayerV4.castOf cast != .unicast) at_f.val h.field.val ev1 ∧
          Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q ev1 q1x ∧
          ∀ q', Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1 (.dropReasm6 k) q' →
            Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1x (.dropReasm6 k) q' := by
        by_cases hfin : ∃ n z', Finished r_next n z'
        · exact ⟨ev0, { q1 with held := some k }, hev0, hstep1_held hfin, fun _ hs => IpLayerRuns.step_dropReasm6_held hinv.heldNone hs⟩
        · exact ⟨ev0, q1, hev0, hstep1 hfin, fun _ hs => hs⟩
      have hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_append_fresh hpw_rest k r_next hnot_in_rest
      have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
        simp only [q1, List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.filter_eq_self.mpr (fun x hx => by simpa using hkr x hx)]
      obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
      have hhold_ne0 : r0.holding.val ≠ atIdx.val := by
        intro heq; have hh := (hheld0 atIdx.val hat_lt0).mpr heq.symm; rw [hgath0] at hh; cases hh
      have hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := by
        intro z hz; rcases hqb with hbase | rfl
        · exact (reasmV6Inv_stored hinv6 k q_base hbase hk_v6).1 z hz
        · cases hz
      have hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish := by
        intro f hf; rcases hqb with hbase | rfl
        · exact (hinv6 k q_base hbase hk_v6).2.1 f hf
        · cases hf
      have hqbase_key : ∀ z, q_base.zero = some z → ∀ source destination ident,
          k = Key.v6 source destination ident → destination6 z.header = destination := by
        intro z stored source destination ident keyed; rcases hqb with hbase | rfl
        · exact (hinv6 k q_base hbase hk_v6).2.2 z stored source destination ident keyed
        · cases stored
      have hkey_new := v6_gather_zero_destination c e4 e6 g4 g6 cast p h at_f h40_atf hfld_pos
        fragmentFits q_base g hqbase_key
      have hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish := by
        intro f hf; simp only [r_new, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hqbase_pos f hf
        · rw [hg_start, hg_finish, hend_eq]; omega
      let host_eff : IpHostV6G2 R MB := { s.host with now := eff }
      have hinv_free_drop := v6_gather_free_drop_evolved s_o now p at_f heff_lt key hcanon hkey_eq s q hinv heff_ge
        atIdx r0 hcnt0 hdm0 hhold0 hat_lt0 qr0 hto_r hrinv0 ss0 bs0 hsl0 hblen0 hvl0 hgath0 hkey0 kr hkr hpw_rest
        hact_qr0 hqr_act0 hmem_rest_iff hhold_ne0
      have hmk_rinv : ∀ (r_cur : _) (ssc : Slice reasm.Slot) (bsc : Slice U8),
          ReasmWf mem r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max → r_cur.earliest = r0.earliest →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
          ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
          (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
          (∀ (h_1 : atIdx.val < ssc.val.length),
            (ssc.val[atIdx.val]'h_1).phase.isActive = true ∧ (ssc.val[atIdx.val]'h_1).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
            (ssc.val[atIdx.val]'h_1).key = key ∧ SlotMatches (life := life) rCfg r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h_1) k r_next) →
          (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
            bsc.val[pos]? = bs0.val[pos]?) →
          ReasmInv (life := life) mem rCfg r_cur (qrRest ++ [(k, r_next)]) := fun r_cur ssc bsc hwf hc hd he hssc hbsc hsscl hbscl hos hatc hob =>
        v6_gather_reasm_inv_cfg rCfg atIdx r0 r_cur qr0 qrRest key k r_next ss0 ssc bs0 bsc hat_lt0 hrinv0 hss0 hbs0
          hvl0 hgath0 hkey0 hcanon hkey_eq hmem_rest_iff hkr hqr1_pw hwf hc hd he hssc hbsc hsscl hbscl hos hatc hob
      have hdrop_fin : ∀ (r_d : _) (hinv_d : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := host_eff, reasm := r_d } { q with reasm := qrRest })
          (hrun_d : v6.gather mem s_o now cast p h at_f = ok (.Done, { s with host := host_eff, reasm := r_d }))
          (hdrop_ev : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest }),
          ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s_o q_o now t cast p h at_f a s' (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := fun r_d hinv_d hrun_d hdrop_ev => by
        obtain ⟨ev1, q1x, hev1, hstep1x, hlift⟩ := hstep1_drop
        exact fin ⟨.Done, { s with host := host_eff, reasm := r_d }, hrun_d,
          Or.inr (Or.inl ⟨rfl, heff_val, hostSameCore_refl host_eff, rfl, rfl, rfl, q1x, ev1, hev1, hstep1x,
            Or.inr ⟨[], _, .dropReasm6 k, none, { q with reasm := qrRest }, AgedRun6.nil,
              { not_reconfig := (by intro hr; cases hr), route_ok := (fun _ h => by cases h)
                takes := hlift _ hdrop_ev, below := rfl, above := rfl, up := rfl, down := rfl
                time := Or.inl rfl, time_if_routed := fun h => absurd rfl h
                inv := hinv_d, table := hinv6_rest, sent4_eq := rfl }⟩⟩)⟩
      have hgather_prefix : v6.gather mem s_o now cast p h at_f = (do
          let (p1, r1) ← reasm.Reassembly.place mem r0 atIdx startU data reasm.Overlaps.Refused
          let b3 ← match p1 with | .In => ok false | .Overlap => ok true
          if b3 then
            let r4 ← reasm.Reassembly.abandon mem r1 atIdx
            ok (.Done, { s with host := host_eff, reasm := r4 })
          else
            let (b1, r2) ← reasm.Reassembly.ends mem r1 atIdx endU f.more
            if b1 then
              let i6 ← fictionet_proto_ip.ipv6.ecn p
              let (b2, r3) ← reasm.Reassembly.mark_ecn mem r2 atIdx i6
              if b2 then
                if startU = 0#usize then
                  let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
                  let s1 ← Slice.index_usize s_sl atIdx
                  if s1.head = 0#usize then
                    let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := at_f }
                    let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
                    let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
                    let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
                    let i7 := Slice.len data
                    let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut slot.zero_quote)
                    let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := at_f, «end» := i1 }
                    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
                    let a := to_slice_mut_back s6
                    let s7 := index_mut_back { slot with zero := i7, cast := cast, next := f.next_header, field := h.field, zero_quote := a }
                    let t_sl := as_mut_back s7
                    let b4 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
                    if b4 then v6.reassembled mem { s with host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                    else ok (.Done, { s with host := host_eff, reasm := { r4 with slots := t_sl } })
                  else
                    let b4 ← reasm.Reassembly.complete mem r3 atIdx
                    if b4 then v6.reassembled mem { s with host := host_eff, reasm := r3 } eff atIdx
                    else ok (.Done, { s with host := host_eff, reasm := r3 })
                else
                  let b4 ← reasm.Reassembly.complete mem r3 atIdx
                  if b4 then v6.reassembled mem { s with host := host_eff, reasm := r3 } eff atIdx
                  else ok (.Done, { s with host := host_eff, reasm := r3 })
              else
                let r4 ← reasm.Reassembly.free mem r3 atIdx
                ok (.Done, { s with host := host_eff, reasm := r4 })
            else
              let r3 ← reasm.Reassembly.free mem r2 atIdx
              ok (.Done, { s with host := host_eff, reasm := r3 })) := by
        unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        refine v6_step_bind heff_ok (v6_step_bind hend_op (v6_step_bind hexp.expire_key_ok (v6_step_bind hslot_for ?_)))
        change (if atIdx = r0.count then _ else _) = _; simp only [hat_eq, ↓reduceIte]; rfl
      have hgath_fn0 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
          ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering := by
        intro ss hss h0; rw [hss0, Result.ok.injEq] at hss; subst hss; exact hgath0
      have hG0 := hmatch0.gathering hgath0
      obtain ⟨placed, r1, hplace_post⟩ :=
        reasm_place_exc_spec mem r0 atIdx startU data .Refused hrinv0.wf hat_lt0 (by rw [hdm0]; exact hfit_dm) hgath_fn0
      have hplace := hplace_post.ok_eq; have hwf1x := hplace_post.wf
      have hcnt1 := hplace_post.count_eq; have hdm1 := hplace_post.data_max_eq
      have hhold1 := hplace_post.holding_eq; have hearl1 := hplace_post.earliest_eq
      obtain ⟨ss1, bs3, hsl1⟩ := hwf1x.memSlices
      have hss1 := hsl1.slots_ref; have hbs1p := hsl1.memory_ref
      obtain ⟨hov_iff, hov_eq, hin_p⟩ := hplace_post.on_data hdl_pos ss0 bs0 ss1 bs3 hss0 hbs0 hss1 hbs1p
      have hpl_iff_ov := v6_gather_place_overlap r0.data_max.val startU.val data.length
        hrinv0.wf.dataMaxAligned (by rw [hdm0]; exact hfit_dm) hdl_pos q_base g hg_start
        (hg_finish.trans hend_eq) (by rw [hg_start, hstart_eq]; omega) hqbase_pos hG0.fragments_ok _ hG0.blocks_marked placed hov_iff
      cases hpl : placed with
      | Overlap =>
        have hov := hpl_iff_ov.mp hpl; have hr1_eq := hov_eq hpl
        have overlap_run (r : _) (abandoned : reasm.Reassembly.abandon mem r0 atIdx = ok r) :
            v6.gather mem s_o now cast p h at_f = ok (.Done, { s with host := host_eff, reasm := r }) := by
          rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl, hr1_eq]
          refine v6_step_bind rfl ?_; simp only [↓reduceIte]; exact v6_step_bind abandoned rfl
        have hbase : (k, q_base) ∈ q.reasm := by
          rcases hqb with hbase | hq0
          · exact hbase
          · obtain ⟨_, hh0, _⟩ := hov; rw [hq0] at hh0; cases hh0
        obtain ⟨hev_eq, hkr_eq, hqr0_eq⟩ := hpresent ⟨q_base, hbase⟩
        subst hev_eq hkr_eq
        exact v6_gather_abandoned_overlap_taking s_o q_o now t cast p h at_f eff key k rfl
          heff_val heff_lt hcanon hkey_eq s q qrRest rfl hinv heff_ge hunfq fin atIdx r0 hcnt0 hdm0 hhold0 hat_lt0
          qr0 hto_r hrinv0 (Or.inl ⟨hqr0_eq, q_base, by rw [hkey_eq]; exact hbase, hq_nab⟩)
          ss0 bs0 hss0 hbs0 hvl0 q_base hkey0 hmem0 hmatch0 g hinv6_rest r_next (ite_eq_left hov)
          hstep1 hqbase_zok hqbase_pos hqbase_key hmk_rinv overlap_run hgath_fn0 hov
      | In =>
        have hnov : ¬ hasOv := fun hov => by have := hpl_iff_ov.mpr hov; rw [hpl] at this; cases this
        have hrnext_eq : r_next = r_new := by simp only [r_next, hnov, ↓reduceIte]
        obtain ⟨hss1l, hbs1l, hss1_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ := hin_p hpl
        obtain ⟨newReach, hnr_val0, hss1_set0⟩ := hss1_s hvl0
        have hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val := by rw [hnr_val0, hend_eq]
        have hss1_set : ss1.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with reach := newReach } := hss1_set0
        have hvl1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hss1l; omega
        have hsl1_eq : ss1.val[atIdx.val]'hvl1 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } := by
          simp only [hss1_set, List.getElem_set_self]
        have hbs3_dt : ∀ pos < r0.data_max.val,
            bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
              if startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
              else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
          simpa [hend_eq] using hbs3_dt0 pos hpos
        have hbs3_bk : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
              if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
              else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := fun b hb => by
          simpa [hend_eq, show startU.val < startU.val + data.length by omega] using hbs3_bk0 b hb
        have hbsrel1 : ∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bsx →
            bsx.length = bs0.length ∧
            ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]? := by
          intro bsx hbsx; rw [hbs1p, Result.ok.injEq] at hbsx; subst hbsx; exact ⟨hbs1l, hbs3_ot0⟩
        by_cases hE : (ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ endU.val ≤ (ss0.val[atIdx.val]'hvl0).total.val
        · have hwf1 : ReasmWf mem r1 := hwf1x.toWf (fun ssx hssx hl => by
            rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [hdm1, show ss1.val[atIdx.val]'hl = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]
            exact slotTotalOk_reach (hswfs0 atIdx.val hat_lt0).totalBound hnr_val hE)
          have hgath1 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
              ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := fun ssx hssx h0 => by
            rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]; exact hgath0
          obtain ⟨b1, r2, hends_post⟩ := reasm_ends_spec mem r1 atIdx endU f.more hwf1 (by rw [hcnt1]; exact hat_lt0)
            (by rw [hdm1, hdm0, hend_eq]; exact hfit_dm) hgath1
          have hends := hends_post.ok_eq; have hwf2 := hends_post.wf
          have hcnt2 := hends_post.count_eq; have hdm2 := hends_post.data_max_eq
          have hhold2 := hends_post.holding_eq; have hearl2 := hends_post.earliest_eq; have hmem2 := hends_post.memory_eq
          obtain ⟨ss2, bs2, hsl2⟩ := hwf2.memSlices
          have hss2 := hsl2.slots_ref
          have hbs2_eq : bs2 = bs3 := by have := hsl2.memory_ref; rw [hmem2, hbs1p, Result.ok.injEq] at this; exact this.symm
          subst bs2
          obtain ⟨hss2_len, hss2_at⟩ := hends_post.slots_after ss1 ss2 hss1 hss2
          obtain ⟨hm1_iff, hm0_iff⟩ := hss2_at hvl1
          rw [hsl1_eq] at hm1_iff hm0_iff; dsimp only at hm1_iff hm0_iff
          cases b1 with
          | false =>
            have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
                ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                  ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
              intro ssx hssx; rw [hss2, Result.ok.injEq] at hssx; subst hssx
              have hv : ss2.val = ss1.val := by cases hm : f.more with | true => exact (hm1_iff hm).2 | false => exact (hm0_iff hm).2.1 rfl
              exact ⟨hss2_len.trans hss1l, fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
            obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 (hwf2.toExc _) (hcnt2.trans hcnt1) (hdm2.trans hdm1)
              (hhold2.trans hhold1) (fun bsx hbsx => hbsrel1 bsx (by rw [hmem2] at hbsx; exact hbsx)) hss2_eq_all
            have hdrop_ev : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
              refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
                (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
              rw [hrnext_eq]
              cases hm : f.more with
              | true =>
                have hcond := (hm1_iff hm).1; simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
                exfalso; rcases hE with hu | hle; exact hcond.1 hu; omega
              | false =>
                have hcond := (hm0_iff hm).1; simp only [Bool.false_eq_true, false_iff] at hcond
                by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
                · rw [hG0.reach_eq] at hreach_lt; unfold Reassembly.reach at hreach_lt
                  obtain ⟨f_old, hf_mem, hf_gt⟩ := IpLayerV6.reach_gt_exists q_base.fragments endU.val hreach_lt
                  exact ⟨.pastLastFragment g f_old {
                    final_mem := List.mem_append_right _ List.mem_cons_self
                    final := by rw [hg_more]; exact hm
                    mem := List.mem_append_left _ hf_mem
                    past := by rw [hg_finish]; exact hf_gt }⟩
                · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) :=
                    fun hc => hcond ⟨hc, by show newReach.val ≤ endU.val; rw [hnr_val]; omega⟩
                  push Not at hnot_tot
                  have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
                    rcases hG0.total_last with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu hnot_tot.1; exact hl
                  obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
                  have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val := fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
                  by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
                  · exact ⟨.pastLastFragment f_old g {
                      final_mem := List.mem_append_left _ hf_mem, final := hf_m0
                      mem := List.mem_append_right _ List.mem_cons_self, past := by rw [hf_fin, hg_finish]; exact hlt_t }⟩
                  · exact ⟨.pastLastFragment g f_old {
                      final_mem := List.mem_append_right _ List.mem_cons_self
                      final := by rw [hg_more]; exact hm
                      mem := List.mem_append_left _ hf_mem, past := by rw [hg_finish, hf_fin]; omega }⟩
            exact hdrop_fin r3 hinv3 (by
              rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
              refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
              refine v6_step_bind hends ?_; change (if false = true then _ else _) = _
              simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl) hdrop_ev
          | true =>
            have hss2_val_set : ∃ newTot : Usize,
                ss2.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } ∧
                ((newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val)) ∧
                (newTot = reasm.UNKNOWN ∨ endU.val ≤ newTot.val) := by
              cases hm : f.more with
              | true =>
                obtain ⟨hcond, hsame⟩ := hm1_iff hm
                exact ⟨(ss0.val[atIdx.val]'hvl0).total, by rw [hsame, hss1_set],
                  by simp only [r_new, hg_more, hm, ↓reduceIte]; exact hG0.total_last, hcond.mp rfl⟩
              | false =>
                obtain ⟨_, _, hset⟩ := hm0_iff hm; obtain ⟨hset_val, hne_unk⟩ := hset rfl
                exact ⟨endU, by rw [hset_val, hss1_set, List.set_set],
                  Or.inr ⟨hne_unk, by simp only [r_new, hg_more, hm, Bool.false_eq_true, ↓reduceIte, hg_finish]⟩, Or.inr (le_refl _)⟩
            obtain ⟨newTot, hss2_set, htot1, _⟩ := hss2_val_set
            have hvl2 : atIdx.val < ss2.val.length := by simp only [Slice.length] at hss2_len; omega
            have hsl2_eq : ss2.val[atIdx.val]'hvl2 = { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } := by
              simp only [hss2_set, List.getElem_set_self]
            obtain ⟨ecnU, hecn_op, hecnU_val, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read p (by omega))
            have hecnU_eq : ecnU.val = byteAt (wire p.val) 1 / 16 % 4 := by rw [hecnU_val]; unfold ecnField; simp [wire]
            obtain ⟨b2, r3, hmark_post⟩ := reasm_mark_ecn_spec mem r2 atIdx ecnU hwf2 (by rw [hcnt2, hcnt1]; exact hat_lt0)
            have hmark := hmark_post.ok_eq; have hwf3 := hmark_post.wf
            have hcnt3 := hmark_post.count_eq; have hdm3 := hmark_post.data_max_eq
            have hhold3 := hmark_post.holding_eq; have hearl3 := hmark_post.earliest_eq; have hmem3 := hmark_post.memory_eq
            obtain ⟨ss3, bs3', hsl3⟩ := hwf3.memSlices
            have hss3 := hsl3.slots_ref
            have hbs3_eq' : bs3' = bs3 := by have := hsl3.memory_ref; rw [hmem3, hmem2, hbs1p, Result.ok.injEq] at this; exact this.symm
            subst bs3'
            have hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3 := by rw [hmem3, hmem2, hbs1p]
            obtain ⟨hss3_len0, hss3_at⟩ := hmark_post.slots_after ss2 ss3 hss2 hss3
            obtain ⟨ecn', hecn'_val, hss3_set0, hb2_iff⟩ := hss3_at hvl2
            have hss3_len : ss3.length = ss0.length := hss3_len0.trans (hss2_len.trans hss1l)
            have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
            have hsl3_eq : ss3.val[atIdx.val]'hvl3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              simp only [hss3_set0, List.getElem_set_self, hsl2_eq]
            have hss3_set : ss3.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              rw [hss3_set0, hsl2_eq, hss2_set, List.set_set]
            have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
              rw [hecn'_val, hsl2_eq]; dsimp only
              rw [hG0.ecn_eq, hecnU_eq, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
              simp only [r_new, List.map_append, List.map_singleton, IpLayerV6.foldl_or_append_singleton, hg_ecn]
            cases b2 with
            | false =>
              have hss3_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
                  ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                    ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
                intro ssx hssx; rw [hss3, Result.ok.injEq] at hssx; subst hssx
                exact ⟨hss3_len, fun i hi hne => by simp only [hss3_set0, hss2_set, List.getElem_set_ne (Ne.symm hne)]⟩
              obtain ⟨r4', hfree4, hinv4⟩ := hinv_free_drop r3 (hwf3.toExc _)
                (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hhold3.trans (hhold2.trans hhold1))
                (fun bsx hbsx => hbsrel1 bsx (by rw [hmem3, hmem2] at hbsx; exact hbsx)) hss3_eq_all
              have hdrop_ev : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
                refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
                  (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
                rw [hrnext_eq]
                have hmix : 0 ∈ r_new.fragments.map Fragment.ecn ∧ 3 ∈ r_new.fragments.map Fragment.ecn := by
                  have h9 : ecn'.val &&& 9 = 9 := by by_contra hne; exact absurd (hb2_iff.mpr hne) (by decide)
                  have ⟨hb0, hb3⟩ : ecn'.val.testBit 0 = true ∧ ecn'.val.testBit 3 = true := by
                    by_contra hnot; exact (mark_ecn_bit_iff ecn'.val).mpr hnot h9
                  rw [hecn'_fold, testBit_fold] at hb0 hb3
                  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hb0 hb3; exact ⟨hb0, hb3⟩
                exact ⟨.conflictingEcn fun ⟨_, _, hce, _⟩ => (hce hmix.2).1 hmix.1⟩
              exact hdrop_fin r4' hinv4 (by
                rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
                exact v6_step_bind hfree4 rfl) hdrop_ev
            | true =>
              have hcast_eq : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
                cases cast <;> simp [IpLayerV4.castOf, bne, BEq.beq]
              exact v6_gather_marked_taking fits s_o q_o now t cast p h at_f i1 f
                h40_atf hatf_128 hi1_val hatf8_le hend_le hlim_eq hfld_pos hv6 haddr hf_next hf_more hzero_props
                data hdata_val hdata_len startU endU hstart_eq hend_eq eff heff_val heff_lt s q hinv hinv6 heff_ge
                (by rw [hdmx]; exact hdl_le_dm) hfit_dm key rfl hcanon k rfl hkey_eq atIdx r0 r3
                hcnt0 hdm0 hhold0 hat_lt0 rCfg hto_r qr0 qrRest hrinv0 ss0 bs0 ss3 bs3 hvl0 hblen0
                q_base r_new r_next g hrnext_eq hgath0 hkey0 hmatch0 hG0 hq_nab
                hg_start hg_bytes hg_finish hg_more hg_ecn haligned hnov rfl q1 kr rfl rfl hqr1_pw
                ev0 hev0 hstep1 hstep1_held hqbase_zok hqbase_pos
                (fun z hz s0 d0 i0 hk => by
                  exact hkey_new z (by
                    dsimp only [r_new, z0] at hz ⊢
                    cases hqz : q_base.zero with
                    | some z' => rw [hqz] at hz; exact hz
                    | none => rw [hqz] at hz; dsimp only at hz ⊢; cases cast <;> simpa [IpLayerV4.castOf, bne, BEq.beq] using hz)
                    s0 d0 i0 hk) hpos_new
                hwf3 (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1))
                (hearl3.trans (hearl2.trans hearl1)) (hhold3.trans (hhold2.trans hhold1))
                hss3 hbs3 hss3_len hbs1l hvl3 newTot newReach ecn' hnr_val hsl3_eq hss3_set
                (fun pos hpos => hbs3_hd0 (slotBase r0.data_max.val atIdx.val + pos) (by omega) (by omega))
                hbs3_dt hbs3_bk hbs3_ot0 htot1 (fun hm => (hm0_iff hm).1.mp rfl)
                hecn'_fold (hb2_iff.mp rfl) hmk_rinv fin (fun a' s' hrest => by
                  rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                  refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                  simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                  change (if true = true then _ else _) = _; simp only [↓reduceIte]; exact hrest)
        · have htot_ne : (ss0.val[atIdx.val]'hvl0).total ≠ reasm.UNKNOWN := fun hu => hE (Or.inl hu)
          have htot_lt : (ss0.val[atIdx.val]'hvl0).total.val < endU.val := by by_contra hge; exact hE (Or.inr (by omega))
          obtain ⟨r2, hends_post⟩ := reasm_ends_bad_spec mem r1 atIdx endU f.more hwf1x (by rw [hcnt1]; exact hat_lt0)
            (fun ssx hssx h0 => by
              rw [hss1, Result.ok.injEq] at hssx; subst hssx
              rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
                simp only [hss1_set, List.getElem_set_self]]
              exact ⟨htot_ne, htot_lt⟩)
          have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
              ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
            intro ssx hssx; have hv := hends_post.slots_same ss1 ssx hss1 hssx
            exact ⟨by simp only [Slice.length] at hss1l ⊢; rw [hv]; exact hss1l,
              fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
          obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 hends_post.wf (hends_post.count_eq.trans hcnt1)
            (hends_post.data_max_eq.trans hdm1) (hends_post.holding_eq.trans hhold1)
            (fun bsx hbsx => hbsrel1 bsx (by rw [hends_post.memory_eq] at hbsx; exact hbsx)) hss2_eq_all
          have hdrop_ev : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
            refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
              (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
            rw [hrnext_eq]
            have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
              rcases hG0.total_last with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu htot_ne; exact hl
            obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
            exact ⟨.pastLastFragment f_old g {
              final_mem := List.mem_append_left _ hf_mem, final := hf_m0
              mem := List.mem_append_right _ List.mem_cons_self, past := by rw [hf_fin, hg_finish]; exact htot_lt }⟩
          exact hdrop_fin r3 hinv3 (by
            rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
            refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
            refine v6_step_bind hends_post.ok_eq ?_; change (if false = true then _ else _) = _
            simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl) hdrop_ev

/-- The same with nothing taken in. -/
theorem v6_gather_evolved {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now t cast p h at_f a s' := by
  have law := v6_gather_taking (TakenAddress.fits6_none e6) s q hinv hinv6 hunf now t ht ht_lt cast p h at_f
    hdec htail h40 hv6 (by rw [hostConfigTaking_none]; exact haddr) hsrc hdst
  rwa [hostConfigTaking_none] at law

end V6GatherEvolved

#print axioms v6_gather_taking
#print axioms v6_gather_evolved

end StackGlue.Poll
