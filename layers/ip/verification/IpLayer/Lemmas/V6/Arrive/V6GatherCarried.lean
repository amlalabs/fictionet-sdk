import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Inv.Reasm.FrameTactic

/-! # IPv6 arrival, delivery, and fragment gathering (`v6.gather`, `v6.deliver`, `v6.arrive`)

This file: `v6_gather_carried_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- An IPv6 fragment's arrival from `s`, `q`: the expiry `pre` logged ahead of it, the state `s1`, `q0`
it leaves, and what the fragment then does (`FragBody6`). -/
structure GatherArrival6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb → Whole.State → Prop)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  pre_ok : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now) s s1 q q0 pre zeroOk
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  table : tableOk q0.reasm
  sent4_eq : q0.sent4 = q.sent4
  body : FragBody6 mem c e4 e6 g4 g6 t (if now > s.host.now then now else s.host.now) cast p at_f h.field.val
    s1 q0 a s' tableOk heldOk

/-- What `v6.gather` gives for an IPv6 fragment: the arrival `a`, the state `s'`,
and the expiry logged ahead of it with the state it leaves (carried invariant). -/
structure V6GatherCarriedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (live : Prop) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  gather_ok : v6.gather mem s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre, GatherArrival6 mem c e4 e6 g4 g6 s q now t cast p h at_f a s'
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
        (V6HeldCarried mem c e4 e6 g4 g6 live) s1 q0 pre

/-- **Specification of `v6.gather`** on a decoded IPv6 fragment (`h.tail = .Fragment at_f`): the fragment is
dropped, or `Ip::expire_key` first ends the reassembly of its key when its deadline has come, and then
`FragBody6`. -/
theorem v6_gather_carried_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (live : Prop) (hinv6 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Fragment at_f)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherCarriedPost mem c e4 e6 g4 g6 s q live now t cast p h at_f a s' := by
  have hdfp :=
    decode_fragment_props c e4 e6 g4 g6 p h at_f hdec htail
  have h40_atf := hdfp.at_ge_40
  have hatf8_le := hdfp.header_fits
  have hend_le := hdfp.end_le
  have hlim_eq := hdfp.end_eq
  have hfld_pos := hdfp.field_pos
  have hpl65 := hdfp.payload_le
  have hwf_frag := hdfp.walk_eq
  have hqueue := hdfp.queueable
  have hzero_props := hdfp.first_fragment
  have hwf6 : WellFormed6 (wire p.val) :=
    ⟨by simpa [wire_length] using h40, hv6, by
      have hlim_def : 40 + payloadLength6 (wire p.val) = limit6 (wire p.val) := rfl
      have : (wire p.val).length = p.length := wire_length p.val
      omega⟩
  have hnot_acc : ∀ pr pos, ¬ Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr pos := by
    intro pr pos hacc; have := hacc.2.2; rw [hwf_frag] at this; cases this
  have hstep_drop_all : ∀ q' : Whole.State,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.recv6 (wire p.val) (cast != .Unicast) .none) q' :=
    fun q' => ⟨Or.inl ⟨fun ⟨pr, pos, hacc, _⟩ => hnot_acc pr pos hacc, fun ⟨pos, hacc⟩ => hnot_acc 58 pos hacc⟩, rfl⟩
  have hstep_drop := hstep_drop_all q
  obtain ⟨of, hfrag_op, hfrag_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  cases of with
  | none =>
    exact ⟨.Done, s,
      { gather_ok := by unfold v6.gather; exact v6_step_bind hfrag_op rfl
        arrival := ⟨s, q, [],
          { pre_ok := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, table := hinv6, sent4_eq := rfl,
            body := Or.inl ⟨rfl, rfl, hstep_drop⟩ }⟩ }⟩
  | some f =>
    obtain ⟨_, hf_next_drop, hf_off_drop, hf_more_drop, hf_id_drop⟩ := hfrag_spec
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
        unfold be16 beNat
        rw [show List.range 2 = [0, 1] from rfl]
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
    dsimp only at hdata_val hdata_len
    rw [hi1_val] at hdata_val hdata_len
    have hdata_w : wire data.val = slice (wire p.val) (at_f.val + 8) (limit6 (wire p.val) - (at_f.val + 8)) := by
      rw [hdata_val, ← hlim_eq]; unfold slice List.slice; simp [wire_take, wire_drop]
    obtain ⟨bemp, hbemp_op, hbemp_iff⟩ := ok_of_spec (core.slice.Slice.is_empty_spec data)
    by_cases hemp : bemp = true
    · exact ⟨.Done, s,
      { gather_ok := by
          unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
          refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
          simp only [hemp, ↓reduceIte]
        arrival := ⟨s, q, [],
          { pre_ok := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, table := hinv6, sent4_eq := rfl,
            body := Or.inl ⟨rfl, rfl, hstep_drop⟩ }⟩ }⟩
    have hbemp_f : bemp = false := Bool.eq_false_iff.mpr hemp
    have hdl_pos : 0 < data.length := by
      by_contra h0; have := hbemp_iff.mpr (by omega); rw [hbemp_f] at this; cases this
    by_cases hgt_hd : at_f > reasm.HEAD
    · exact ⟨.Done, s,
      { gather_ok := by
          unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
          refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
          simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd]
        arrival := ⟨s, q, [],
          { pre_ok := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, table := hinv6, sent4_eq := rfl,
            body := Or.inl ⟨rfl, rfl, hstep_drop⟩ }⟩ }⟩
    have hatf_128 : at_f.val ≤ 128 := by
      have : ¬ (128 < at_f.val) := fun hc => hgt_hd (by show (reasm.HEAD : Usize).val < at_f.val; simp [reasm.HEAD]; omega)
      omega
    by_cases hgt_dm : Slice.len data > s.reasm.data_max
    · exact ⟨.Done, s,
      { gather_ok := by
          unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
          refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
          simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        arrival := ⟨s, q, [],
          { pre_ok := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, table := hinv6, sent4_eq := rfl,
            body := Or.inl ⟨rfl, rfl, hstep_drop⟩ }⟩ }⟩
    have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
      have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac)
      omega
    obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec
      (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
    by_cases hgt_rem : startU > remU
    · exact ⟨.Done, s,
      { gather_ok := by
          unfold v6.gather; refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
          refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
          simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
          refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        arrival := ⟨s, q, [],
          { pre_ok := Or.inl ⟨rfl, rfl, rfl⟩, inv := hinv, table := hinv6, sent4_eq := rfl,
            body := Or.inl ⟨rfl, rfl, hstep_drop⟩ }⟩ }⟩
    have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
      have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac)
      rw [hrem_val, Slice.len_val] at this; omega
    let eff : U64 := if now > s.host.now then now else s.host.now
    have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = t := by rw [ht]; dsimp only [eff]; split_ifs with hgt <;> scalar_tac
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val, ht]; exact Nat.le_max_right _ _
    have heff_lt : eff.val < U64.max := by rw [heff_val]; exact ht_lt
    have hdm_b := hinv.reasm.wf.dataMaxBound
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
    have hkey_eq : keyOf key = FictionetSpec.Ip.Host.Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val) := by
      unfold keyOf; dsimp only [key]; rw [← hsrc_nb, ← hdst_nb, hf_id]
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := by
      rw [hkey_eq]; unfold timeout v6.REASSEMBLY_MS; rfl
    have hto_eq_o := hto_eq
    -- `Ip::expire_key` ends the reassembly of this key when its deadline has come; from here on `s`, `q` are
    -- the state that remains.
    rename' s => s_o, q => q_o, hinv => hinv_o, hinv6 => hinv6_o
    obtain ⟨s, q, pre, hexp⟩ :=
      expire_key6_carried_spec mem c e4 e6 g4 g6 s_o q_o hinv_o live hinv6_o hunf key hcanon rfl eff heff_ge heff_lt
    have hinv := hexp.inv
    have hinv6 := hexp.reasm6
    have hcntx := hexp.count
    have hdmx := hexp.data_max
    have hholdx := hexp.holding
    have hcfgx := hexp.config
    have hpre_id := hexp.pre_nil
    have heff_ge : s.host.now.val ≤ eff.val := hexp.now_le
    have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.count_pos
    have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hdmx]; exact hfit_dm_o
    have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = v6.REASSEMBLY_MS.val := hto_eq_o
    have hdm_pos : 0 < s.reasm.data_max.val := by
      have h1 := hinv.frozen.2.2
      have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := hostOf_limit4_ge hinv.cfgOk
      omega
    have hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z := fun e he => hunf e (hexp.reasm_subset e he)
    have fin : (∃ a s', v6.gather mem s_o now cast p h at_f = ok (a, s') ∧
          FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f h.field.val s q a s'
            (ReasmV6Carried (hostOf c e4 e6 g4 g6) live) (V6HeldCarried mem c e4 e6 g4 g6 live)) →
        ∃ a s', V6GatherCarriedPost mem c e4 e6 g4 g6 s_o q_o live now t cast p h at_f a s' :=
      fun ⟨a, s', hr, body⟩ => ⟨a, s',
        { gather_ok := hr
          arrival := ⟨s, q, pre,
            { pre_ok := hexp.arrival_pre, inv := hinv, table := hinv6, sent4_eq := hexp.sent4, body := body }⟩ }⟩
    obtain ⟨atIdx, r0, hslot_post⟩ :=
      v4_slot_for_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key eff v6.REASSEMBLY_MS
        hinv.reasm hcanon hinv.holdNone hdm_pos hto_eq
    have hslot_for := hslot_post.run
    have hat_le := hslot_post.idx_le
    have hcnt0 := hslot_post.count
    have hdm0 := hslot_post.data_max
    have hhold0 := hslot_post.holding
    have hfull0 := hslot_post.no_slot
    have hopen0 := hslot_post.slot
    by_cases hat_eq : atIdx = r0.count
    · obtain ⟨hr0_eq, _⟩ := hfull0 (by rw [hat_eq, hcnt0])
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
      obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hopen0 hat_lt
      obtain ⟨ss0, bs0, hsl0⟩ := hrinv0.wf.memSlices
      have hss0 := hsl0.slots_ref
      have hbs0 := hsl0.memory_ref
      have hcnt0_le := hsl0.count_le
      have hblen0 := hsl0.memory_fit
      have hswfs0 := hsl0.slot_wf
      have hheld0 := hsl0.held_iff
      have huniq0 := hsl0.keys_distinct
      obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hss0 hbs0
      let k := FictionetSpec.Ip.Host.Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
      let g := piece6 (wire p.val) (limit6 (wire p.val)) at_f.val
      let z0 := zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast) g
      let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
      have hg_start : g.start = startU.val := hstart_eq.symm
      have hg_bytes : g.bytes = wire data.val := hdata_w.symm
      have hg_finish : g.finish = endU.val := by
        unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, hend_eq]
      have hg_more : g.more = f.more := hf_more.symm
      have hg_ecn : g.ecn = byteAt (wire p.val) 1 / 16 % 4 := rfl
      have haligned : Aligned g := hqueue.1
      have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := ⟨_, _, _, rfl⟩
      have hq_nab : q_base.abandoned = false := by
        rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
        · exact hab
        · rw [hgath0] at hab; cases hab
      have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
      have hnot_in_rest : ∀ qx, (k, qx) ∉ qrRest := by
        intro qx hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
      have hinv6_rest : ReasmV6Carried (hostOf c e4 e6 g4 g6) live qrRest := reasmV6Carried_filter hinv6 _
      -- Check whether `g` overlaps an existing fragment in `q_base.fragments`:
      let hasOv : Prop := ∃ h0 ∈ q_base.fragments, Overlap g h0
      let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 }
      let r_next : FictionetSpec.Ip.Host.Reassembly :=
        if hasOv then { q_base with abandoned := true } else r_new
      let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_next)] }
      have hstep1_r :
          ((∀ r0, (k, r0) ∉ q.reasm) ∧
            r_next = { first := t, fragments := [g], last := if g.more then none else some g.finish,
                       zero := z0, abandoned := false }) ∨
          ∃ r0, (k, r0) ∈ q.reasm ∧ t < r0.first + timeout (hostOf c e4 e6 g4 g6) k ∧
            let bad := r0.abandoned = true ∨ ∃ h0 ∈ r0.fragments, Overlap g h0 ∧ (ipChoices.dropDuplicates6 = true ∨ ¬ SameFragment g h0)
            (bad ∧ r_next = { r0 with abandoned := true }) ∨
            (¬ bad ∧ r_next = { r0 with fragments := r0.fragments ++ [g],
                                        last := if g.more then r0.last else some g.finish,
                                        zero := match r0.zero with | some z' => some z' | none => z0 }) := by
        rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · have hm0' : (k, q_base) ∈ q.reasm := by rwa [hkey_eq] at hmem0
          have hme' : (k, q_ex) ∈ q.reasm := by rwa [hkey_eq] at hmem_ex
          have hq_eq : q_base = q_ex := pairwise_unique_val hinv.reasm.pairwise hm0' hme'
          subst hq_eq
          right; refine ⟨q_base, hm0', ?_, ?_⟩
          · have hfr := hexp.key_unexpired q_base (by rw [hkey_eq]; exact hm0')
            rw [hkey_eq, heff_val] at hfr; exact hfr
          by_cases hov : hasOv
          · left; refine ⟨Or.inr ?_, by simp only [r_next, hov, ↓reduceIte]⟩
            obtain ⟨h0, hh0, hov0⟩ := hov; exact ⟨h0, hh0, hov0, Or.inl rfl⟩
          · right; refine ⟨?_, by simp only [r_next, hov, ↓reduceIte, r_new, g, z0]⟩
            rintro (hab | ⟨h0, hh0, hov0, _⟩)
            · rw [hq_nab] at hab; cases hab
            · exact hov ⟨h0, hh0, hov0⟩
        · have hq_eq : q_base = { first := eff.val, fragments := [], last := none, zero := none, abandoned := false } := by
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact absurd hm (hnot_in q_base)
            · exact (Prod.mk.inj hpair).2
          subst hq_eq
          have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
          left; exact ⟨fun r_x hm => hnot_in r_x (by rwa [hkey_eq]),
            by simp only [r_next, hno_ov, ↓reduceIte, r_new, g, z0, heff_val, List.nil_append]⟩
      have hstep1 : (¬ ∃ n z', Finished r_next n z') →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) q1 :=
        fun hunf_new => ⟨hinv.heldNone, hwf6, haddr, hwf_frag, hqueue, r_next, hstep1_r, Or.inl ⟨hunf_new, rfl⟩⟩
      have hstep1_held : (∃ n z', Finished r_next n z') →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) { q1 with held := some k } :=
        fun hfin => ⟨hinv.heldNone, hwf6, haddr, hwf_frag, hqueue, r_next, hstep1_r, Or.inr ⟨hfin, rfl⟩⟩
      have hstep1_drop : ∃ q1x, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val) q1x ∧
          ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) q' →
            Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm6 k) q' := by
        by_cases hfin : ∃ n z', Finished r_next n z'
        · refine ⟨{ q1 with held := some k }, hstep1_held hfin, fun q' hs => ?_⟩
          exact IpLayerRuns.step_dropReasm6_held hinv.heldNone hs
        · exact ⟨q1, hstep1 hfin, fun _ hs => hs⟩
      have hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_append_fresh hpw_rest k r_next hnot_in_rest
      have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
        simp only [q1, List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp hx).2)]
      obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
      have hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest) := by
        intro k0 q0 hkne
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨_, hqr0_eq⟩
        · simp [qrRest, hkne]
        · rw [hqr0_eq, hkey_eq]
          change (k0, q0) ∈ q.reasm ++ [(k, _)] ↔ (k0, q0) ∈ qrRest
          simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hkne,
            false_and, or_false, qrRest, List.mem_filter, decide_eq_true_eq, and_iff_left hkne]
      have hhold_ne0 : r0.holding.val ≠ atIdx.val := by
        intro heq; have hh := (hheld0 atIdx.val hat_lt0).mpr heq.symm; rw [hgath0] at hh; cases hh
      have hqbase_zok : ∀ z, q_base.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := by
        intro z hz
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).1 z hz
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hz; cases hz
      have hqbase_live : live → ∀ z, q_base.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z := by
        intro input z hz
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.2 input k q_base (by rwa [hkey_eq] at hmem0) hk_v6).1 z hz
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hz; cases hz
      have hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish := by
        intro f hf
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).2.1 f hf
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at hf; cases hf
      have hqbase_key : ∀ z, q_base.zero = some z → ∀ source destination ident,
          k = Key.v6 source destination ident → destination6 z.header = destination := by
        intro z stored source destination ident keyed
        rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
        · exact (hinv6.1 k q_base (by rwa [hkey_eq] at hmem0) hk_v6).2.2 z stored source destination ident keyed
        · rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · rw [(Prod.mk.inj hpair).2] at stored
            cases stored
      have hkey_new : ∀ z, r_new.zero = some z → ∀ source destination ident,
          k = Key.v6 source destination ident → destination6 z.header = destination := by
        intro z stored source destination ident keyed
        have packetKey : Key.v6 (source6 (wire p.val)) (destination6 (wire p.val))
            (fragId (wire p.val) at_f.val) = Key.v6 source destination ident := keyed
        have destinationEq := (Key.v6.inj packetKey).2.1
        have storedUpdate : (match q_base.zero with
            | some prior => some prior
            | none => zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
                at_f.val h.field.val (cast != .Unicast) g) = some z := stored
        exact zeroIf6_destination_frame (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
          at_f.val h.field.val (cast != .Unicast) g q_base.zero destination h40_atf
          (by rw [wire_length]; change at_f.val ≤ p.length; omega) hfld_pos destinationEq
          (fun prior old => hqbase_key prior old source destination ident keyed) z storedUpdate
      have hpos_new : ∀ f ∈ r_new.fragments, f.start < f.finish := by
        intro f hf
        simp only [r_new, List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · exact hqbase_pos f hf
        · rw [hg_start, hg_finish, hend_eq]; omega
      let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
      have hinv_free_drop : ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
          ReasmWfExc mem r_x atIdx.val → r_x.count = r0.count → r_x.data_max = r0.data_max →
          r_x.holding = r0.holding →
          (∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bsx →
            bsx.length = bs0.length ∧
            ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]?) →
          (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
            ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
              ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) →
          ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
            IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
        intro r_x hwfx hcntx hdmx hholdx hbsrel hssx_eq
        obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
        have hssx := hslx.slots_ref
        have hbsx := hslx.memory_ref
        have hcntx_le := hslx.count_le
        have hblenx := hslx.memory_fit
        have hswfsx := hslx.slot_wf
        have hheldx := hslx.held_iff
        have huniqx := hslx.keys_distinct
        obtain ⟨hbsx_len, hbsx_ot⟩ := hbsrel bsx hbsx
        obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
        have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
            mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
            mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
            ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
              r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
              (∀ (i : Nat) (hi : i < r_x.count.val),
                SlotWfExc atIdx.val r_x.data_max.val bs1 i
                  (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
              (∀ (i : Nat) (hi : i < r_x.count.val), i ≠ atIdx.val →
                ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = r_x.holding.val)) ∧
              (∀ (i j : Nat) (hi : i < r_x.count.val) (hj : j < r_x.count.val),
                i ≠ j →
                (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
                (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
                (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
                  (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
              (∀ (i : Nat), i < r_x.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
                (ss1.val[i]'hilen).phase.isActive = true →
                  ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                    SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen)
                      (keyOf (ss1.val[i]'hilen).key) q0) ∧
              (∀ k0 q0, (k0, q0) ∈ qrRest →
                ∃ (i : Nat), i < r_x.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
                  (ss1.val[i]'hilen).phase.isActive = true ∧
                  SlotMatches (hostOf c e4 e6 g4 g6) r_x.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
          refine ⟨ssx, bsx, hssx, hbsx, hcntx_le, hblenx, hswfsx, fun i hi _ => hheldx i hi, huniqx, ?_, ?_⟩
          · intro i hi hilen hne hact
            have hi0 : i < r0.count.val := by rw [← hcntx]; exact hi
            have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hssx_len; omega
            rw [hssx_ne i hilen hne] at hact ⊢
            obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi0 hilen0 hact
            have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
              intro heq
              have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
              exact huniq0 i atIdx.val hi0 hat_lt0 hne hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi0) hblen0
            exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by
              rw [hdmx]; exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0⟩
          · intro k0 q0 hm0
            have hkne : k0 ≠ k := of_decide_eq_true (List.mem_filter.mp hm0).2
            obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
            have hne : i ≠ atIdx.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
            have hilenx : i < ssx.val.length := by simp only [Slice.length] at hssx_len; omega
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨i, by rw [hcntx]; exact hi, hilenx, hne, by rw [hssx_ne i hilenx hne]; exact hact, ?_⟩
            rw [hssx_ne i hilenx hne, hdmx]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbsx_len (hbsx_ot i hne) hmt0
        obtain ⟨r_f, hfree_post⟩ :=
          reasm_free_other_exc_spec mem (hostOf c e4 e6 g4 g6) r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
            hwfx.dataMaxAligned hwfx.holdingBound (by rw [hcntx]; exact hat_lt0) (by rw [hholdx]; exact hhold_ne0)
            hpw_rest hslices
        have hfree := hfree_post.ok_eq
        have hrinv_f := hfree_post.inv
        have hcf := hfree_post.count_eq
        have hdf := hfree_post.data_max_eq
        have hhf := hfree_post.holding_eq
        have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
        refine ⟨r_f, hfree,
          { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
            pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
            groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
            last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
            reasm := hrinv_f,
            reasmV4Ok := fun k0 r0 hm0 hv40 => hinv_eff.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
            owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
            owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
            limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
            sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
            holdNone := by
              show r_f.holding = r_f.count
              rw [hhf, hcf, hholdx, hcntx, hhold0, hcnt0]; exact hinv.holdNone,
            defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
            frozen := hinv_eff.frozen_of rfl rfl (hcf.trans (hcntx.trans hcnt0)) rfl (hdf.trans (hdmx.trans hdm0)),
            sound := fun k0 r0 hm0 => hinv_eff.sound k0 r0 (List.mem_filter.mp hm0).1,
            v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1 }⟩
      -- Helper: build `ReasmInv` for `q1.reasm` when `r_cur` updates slot `atIdx` (keeping phase active + same deadline)
      -- and leaves other slots' memory untouched:
      have hmk_rinv : ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
          (ssc : Slice reasm.Slot) (bsc : Slice U8),
          ReasmWf mem r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max →
          r_cur.earliest = r0.earliest →
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
          ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
          (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega)) →
          (∀ (h : atIdx.val < ssc.val.length),
            (ssc.val[atIdx.val]'h).phase.isActive = true ∧
            (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
            (ssc.val[atIdx.val]'h).key = key ∧
            SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_next) →
          (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) →
          ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm := by
        intro r_cur ssc bsc hwfc hcntc hdmc hearlc hssc hbsc hsscl hbscl hss_ne hat_p hbs_ot
        have hvlc : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
        obtain ⟨hact_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc
        refine hrinv0.frame [.part .memory, .part .slots, .part .holding, .table]
          (by reasm_same [hcntc, hdmc, hearlc]) ?_
        reasm_rest
        case wf => exact hwfc
        case pairwise => exact hqr1_pw
        intro ss' bs' hss' hbs'
        rw [hssc, Result.ok.injEq] at hss'; subst hss'
        rw [hbsc, Result.ok.injEq] at hbs'; subst hbs'
        have htake_eq : ssc.val.take r0.count.val = (ss0.val.take r0.count.val).set atIdx.val (ssc.val[atIdx.val]'hvlc) := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_set]; simp only [Slice.length] at hsscl; omega
          · intro i hi1 hi2
            rw [List.getElem_take]
            by_cases hieq : i = atIdx.val
            · subst hieq; rw [List.getElem_set_self]
            · rw [List.getElem_set_ne (Ne.symm hieq), List.getElem_take, hss_ne i _ hieq]
        have hearl_eq : r_cur.earliest.val = minWake (ssc.val.take r_cur.count.val) := by
          rw [hearlc, hcntc, hearl0, htake_eq]
          symm
          apply minWake_set_same_wake _ atIdx.val (ssc.val[atIdx.val]'hvlc)
            (by rw [List.length_take]; simp only [Slice.length] at hcnt0_le; omega)
          rw [List.getElem_take]; unfold slotWakeOpt
          cases hp : (ssc.val[atIdx.val]'hvlc).phase <;> rw [hp] at hact_c <;> simp [hgath0, hdl_c, reasm.Phase.isActive] at hact_c ⊢
        refine ⟨hearl_eq, ?_, ?_⟩
        · intro i hi hilen hact
          rw [hcntc] at hi
          by_cases hieq : i = atIdx.val
          · subst hieq
            exact ⟨r_next, by rw [hkey_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self,
              by rw [hdmc, hkey_c, hkey_eq]; exact hmatch_c⟩
          · have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hsscl; omega
            rw [hss_ne i hilen hieq] at hact ⊢
            obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi hilen0 hact
            have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
              intro heq
              have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
              exact huniq0 i atIdx.val hi hat_lt0 hieq hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨q0, List.mem_append_left _ ((hmem_rest_iff _ _ hkne).mp hm0), ?_⟩
            rw [hdmc]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hieq) hmt0
        · intro k0 q0 hm0
          simp only [q1, List.mem_append, List.mem_singleton] at hm0
          rcases hm0 with hm_r | hpair
          · have hkne : k0 ≠ k := of_decide_eq_true (List.mem_filter.mp hm_r).2
            obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm_r)
            have hine : i ≠ atIdx.val := by intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
            have hilenc : i < ssc.val.length := by simp only [Slice.length] at hsscl; omega
            have hblen_i : slotBase r0.data_max.val (i + 1) ≤ bs0.val.length := by
              simp only [Slice.length] at hblen0; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen0
            refine ⟨i, by rw [hcntc]; exact hi, hilenc, by rw [hss_ne i hilenc hine]; exact hact, ?_⟩
            rw [hss_ne i hilenc hine, hdmc]
            exact slotMatches_of_mem_eq hrinv0.wf.dataMaxAligned hblen_i hbscl (hbs_ot i hine) hmt0
          · rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2]
            exact ⟨atIdx.val, by rw [hcntc]; exact hat_lt0, hvlc, hact_c, by rw [hdmc]; exact hmatch_c⟩
      have hgather_prefix : v6.gather mem s_o now cast p h at_f = (do
          let (p1, r1) ← reasm.Reassembly.place mem r0 atIdx startU data reasm.Overlaps.Refused
          let b3 ← match p1 with | .In => ok false | .Overlap => ok true
          if b3 then
            let r4 ← reasm.Reassembly.abandon mem r1 atIdx
            ok (.Done, { host := host_eff, reasm := r4 })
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
                    if b4 then v6.reassembled mem { host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                    else ok (.Done, { host := host_eff, reasm := { r4 with slots := t_sl } })
                  else
                    let b4 ← reasm.Reassembly.complete mem r3 atIdx
                    if b4 then v6.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                    else ok (.Done, { host := host_eff, reasm := r3 })
                else
                  let b4 ← reasm.Reassembly.complete mem r3 atIdx
                  if b4 then v6.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                  else ok (.Done, { host := host_eff, reasm := r3 })
              else
                let r4 ← reasm.Reassembly.free mem r3 atIdx
                ok (.Done, { host := host_eff, reasm := r4 })
            else
              let r3 ← reasm.Reassembly.free mem r2 atIdx
              ok (.Done, { host := host_eff, reasm := r3 })) := by
        unfold v6.gather
        refine v6_step_bind hfrag_op ?_; simp only [lift, bind_ok]
        refine v6_step_bind hstart_op (v6_step_bind hi1_op (v6_step_bind hdata_op (v6_step_bind hbemp_op ?_)))
        simp only [hbemp_f, Bool.false_eq_true, ↓reduceIte, hgt_hd, hgt_dm]
        refine v6_step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
        refine v6_step_bind heff_ok (v6_step_bind hend_op (v6_step_bind hexp.expire_key_ok (v6_step_bind hslot_for ?_)))
        change (if atIdx = r0.count then _ else _) = _; simp only [hat_eq, ↓reduceIte]; rfl
      -- Step 1: `place` with `Overlaps.Refused`; an overlap abandons the packet before the end and ECN checks
      have hgath_fn0 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
          ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering := by
        intro ss hss h0; rw [hss0, Result.ok.injEq] at hss; subst hss; exact hgath0
      have hG0 := hmatch0.gathering hgath0
      have htot0 := hG0.total_last
      have hreach0 := hG0.reach_eq
      have hfrags0 := hG0.fragments_ok
      have hblks0 := hG0.blocks_marked
      have hdat0 := hG0.data_held
      have hecn0 := hG0.ecn_eq
      have hhd0_0 := hG0.head_zero_iff
      obtain ⟨placed, r1, hplace_post⟩ :=
        reasm_place_exc_spec mem r0 atIdx startU data .Refused hrinv0.wf hat_lt0
          (by rw [hdm0]; exact hfit_dm) hgath_fn0
      have hplace := hplace_post.ok_eq
      have hwf1x := hplace_post.wf
      have hcnt1 := hplace_post.count_eq
      have hdm1 := hplace_post.data_max_eq
      have hhold1 := hplace_post.holding_eq
      have hearl1 := hplace_post.earliest_eq
      have hpos1 := hplace_post.on_data
      obtain ⟨ss1, bs3, hsl1⟩ := hwf1x.memSlices
      have hss1 := hsl1.slots_ref
      have hbs1p := hsl1.memory_ref
      have hcnt1_le := hsl1.count_le
      have hblen1 := hsl1.memory_fit
      obtain ⟨hov_iff, hov_eq, hin_p⟩ := hpos1 hdl_pos ss0 bs0 ss1 bs3 hss0 hbs0 hss1 hbs1p
      -- Exact equivalence `placed = .Overlap ↔ hasOv`
      have hpl_iff_ov : placed = .Overlap ↔ hasOv := by
        rw [hov_iff]
        constructor
        · rintro ⟨_, b, hb_lo, hb_hi, hb_one⟩
          have hb_dm : b < r0.data_max.val / 8 := by
            have hce : ceilDiv8 (startU.val + data.length) ≤ r0.data_max.val / 8 := by
              unfold ceilDiv8; have := hrinv0.wf.dataMaxAligned; rw [← hdm0] at hfit_dm; omega
            omega
          obtain ⟨h0, hh0, hh_pos, hh_lo, hh_hi⟩ := (hblks0 b hb_dm).mp hb_one
          have hh_s8 := (hfrags0 h0 hh0).2.1
          have hg_s8 : g.start % 8 = 0 := by rw [hg_start, hstart_eq]; omega
          have h8b_g : 8 * b < g.finish := by rw [hg_finish, hend_eq]; unfold ceilDiv8 at hb_hi; omega
          have h8b_h : 8 * b < h0.finish := by unfold ceilDiv8 at hh_hi; omega
          exact ⟨h0, hh0, Or.inl ⟨by rw [hg_start, hg_finish, hend_eq]; omega, hh_pos, by rw [hg_start]; omega, by omega⟩⟩
        · rintro ⟨h0, hh0, hov0⟩
          have hh_pos : h0.start < h0.finish := hqbase_pos h0 hh0
          have hg_pos : g.start < g.finish := by rw [hg_start, hg_finish, hend_eq]; omega
          have hgl_hh : g.start < h0.finish ∧ h0.start < g.finish := by
            rcases hov0 with ⟨_, _, h1, h2⟩ | ⟨h0', _, _⟩ | ⟨h0', _, _⟩
            · exact ⟨h1, h2⟩
            · omega
            · omega
          let pos := max g.start h0.start
          have hgl : g.start ≤ pos := Nat.le_max_left _ _
          have hhl : h0.start ≤ pos := Nat.le_max_right _ _
          have hgh : pos < g.finish := by dsimp only [pos]; omega
          have hhh : pos < h0.finish := by dsimp only [pos]; omega
          refine ⟨rfl, pos / 8, by rw [← hg_start]; omega, by rw [← hend_eq, ← hg_finish]; unfold ceilDiv8; omega, ?_⟩
          have hb_dm : pos / 8 < r0.data_max.val / 8 := by
            have := (hfrags0 h0 hh0).2.2.1; have := hrinv0.wf.dataMaxAligned; omega
          exact (hblks0 (pos / 8) hb_dm).mpr ⟨h0, hh0, hh_pos, by omega, by unfold ceilDiv8; omega⟩
      cases hpl : placed with
      | Overlap =>
        have hov : hasOv := hpl_iff_ov.mp hpl
        have hr1_eq : r1 = r0 := hov_eq hpl
        have hsound_next : IpLayerRuns.Sound r_next := by
          simp only [r_next, hov, ↓reduceIte]
          rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
          · have original := hinv.sound k q_base (by rwa [hkey_eq] at hmem0)
            exact { ecn := original.ecn, within_known_end := original.within_known_end
                    within_final_fragment := original.within_final_fragment }
          · exfalso
            obtain ⟨h0, hh0, _⟩ := hov
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact hnot_in q_base hm
            · rw [(Prod.mk.inj hpair).2] at hh0; cases hh0
        have hnfin_next : ¬ ∃ n z', Finished r_next n z' := by
          simp only [r_next, hov, ↓reduceIte]
          rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
          · intro ⟨n, z', hfin⟩
            exact hunfq (k, q_base) (by rwa [hkey_eq] at hmem0) ⟨n, z', hfin⟩
          · exfalso
            obtain ⟨h0, hh0, _⟩ := hov
            rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
            rcases hmem0 with hm | hpair
            · exact hnot_in q_base hm
            · rw [(Prod.mk.inj hpair).2] at hh0; cases hh0
        have hact0 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase.isActive = true := by
          intro ssx hssx h0; rw [hgath_fn0 ssx hssx h0]; rfl
        obtain ⟨r4, habandon_post⟩ :=
          reasm_abandon_wf_spec mem r0 atIdx hrinv0.wf hat_lt0 hact0
        have hab := habandon_post.ok_eq
        have hwf4 := habandon_post.wf
        have hcnt4 := habandon_post.count_eq
        have hdm4 := habandon_post.data_max_eq
        have hhold4 := habandon_post.holding_eq
        have hearl4 := habandon_post.earliest_eq
        have hmem4 := habandon_post.memory_eq
        have hss4_rel := habandon_post.slots_after
        obtain ⟨ss4, bs4, hsl4⟩ := hwf4.memSlices
        have hss4 := hsl4.slots_ref
        have hbs4 := hsl4.memory_ref
        have hbs4_eq : bs4 = bs0 := by rw [hmem4, hbs0, Result.ok.injEq] at hbs4; exact hbs4.symm
        subst bs4
        obtain ⟨hss4_len, hss4_at⟩ := hss4_rel ss0 ss4 hss0 hss4
        have hss4_set := hss4_at hvl0
        have hvl4 : atIdx.val < ss4.val.length := by simp only [Slice.length] at hss4_len; omega
        have hsl4_eq : ss4.val[atIdx.val]'hvl4 =
            { ss0.val[atIdx.val]'hvl0 with phase := .Abandoned } := by
          simp only [hss4_set, List.getElem_set_self]
        have hmatch4 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss4.val[atIdx.val]'hvl4) k r_next := by
          rw [hsl4_eq]; simp only [r_next, hov, ↓reduceIte]
          exact
            { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
              keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
              phaseMatch := Or.inr ⟨rfl, rfl⟩
              deadlineEq := hmatch0.deadlineEq
              firstEq := hmatch0.firstEq
              timeoutEq := hmatch0.timeoutEq
              lastWitness := fun hc => by cases hc
              gathering := fun hc => by cases hc }
        have hrinv4 : ReasmInv mem (hostOf c e4 e6 g4 g6) r4 q1.reasm :=
          hmk_rinv r4 ss4 bs0 hwf4 hcnt4 hdm4 hearl4 hss4 hbs4 hss4_len rfl
            (fun i hi hne => by simp only [hss4_set, List.getElem_set_ne (Ne.symm hne)])
            (fun h => ⟨by rw [hsl4_eq]; rfl, by rw [hsl4_eq], by rw [hsl4_eq]; exact hkey0, hmatch4⟩)
            (fun _ _ _ _ _ => rfl)
        have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
        have hinv4 : IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r4 } q1 :=
          { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
            pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
            groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
            last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
            reasm := hrinv4,
            reasmV4Ok := by
              intro k0 r0' hm0 hv40
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
              · exfalso; have hk0_eq := (Prod.mk.inj hpair).1
                obtain ⟨_, _, _, _, hk4⟩ := hv40; rw [hk0_eq] at hk4; dsimp only [k] at hk4; cases hk4
            owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
            owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
            limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
            sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
            holdNone := ((hhold4.trans hhold0).trans hinv.holdNone).trans (hcnt4.trans hcnt0).symm,
            defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
            frozen := hinv_eff.frozen_of rfl rfl (hcnt4.trans hcnt0) rfl (hdm4.trans hdm0),
            sound := by
              intro k0 r0 hm0
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
              · rw [(Prod.mk.inj hpair).2]; exact hsound_next
            v4Live := by
              intro s0 d0 p0 i0 r0 hm0
              simp only [q1, List.mem_append, List.mem_singleton] at hm0
              rcases hm0 with hm_r | hpair
              · exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
              · exfalso; have hk0_eq := (Prod.mk.inj hpair).1; dsimp only [k] at hk0_eq; cases hk0_eq }
        have hinv6_4 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm :=
          reasmV6Carried_append_v6 hinv6_rest
            (fun z hz => by simp only [r_next, hov, ↓reduceIte] at hz; exact hqbase_zok z hz)
            (fun input z hz => by simp only [r_next, hov, ↓reduceIte] at hz; exact hqbase_live input z hz)
            (fun f hf => by simp only [r_next, hov, ↓reduceIte] at hf; exact hqbase_pos f hf)
            (fun z stored source destination ident keyed => by
              simp only [r_next, hov, ↓reduceIte] at stored
              exact hqbase_key z stored source destination ident keyed)
        have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r4 }) := by
          rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl, hr1_eq]
          refine v6_step_bind rfl ?_; simp only [↓reduceIte]
          exact v6_step_bind hab rfl
        exact fin ⟨.Done, { host := host_eff, reasm := r4 }, hrun,
          Or.inr (Or.inl { done := rfl, clock := heff_val, core := hostSameCore_refl host_eff,
                           next := ⟨q1, hstep1 hnfin_next, Or.inl ⟨hinv4, hinv6_4, rfl⟩⟩ })⟩
      | In =>
        have hnov : ¬ hasOv := fun hov => by have := hpl_iff_ov.mpr hov; rw [hpl] at this; cases this
        have hrnext_eq : r_next = r_new := by simp only [r_next, hnov, ↓reduceIte]
        obtain ⟨hss1l, hbs1l, hss1_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ := hin_p hpl
        obtain ⟨newReach, hnr_val0, hss1_set0⟩ := hss1_s hvl0
        have hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val := by
          rw [hnr_val0, hend_eq]
        have hss1_set : ss1.val = ss0.val.set atIdx.val
            { ss0.val[atIdx.val]'hvl0 with reach := newReach } := hss1_set0
        have hvl1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hss1l; omega
        have hsl1_eq : ss1.val[atIdx.val]'hvl1 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } := by
          simp only [hss1_set, List.getElem_set_self]
        have hbs3_len : bs3.length = bs0.length := hbs1l
        have hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
            bs3.val[pos]? = bs0.val[pos]? := hbs3_hd0
        have hbs3_dt : ∀ pos < r0.data_max.val,
            bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
              if startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
              else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
          simpa [hend_eq] using hbs3_dt0 pos hpos
        have hbs3_bk : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
              if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
              else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := fun b hb => by
          have := hbs3_bk0 b hb
          simpa [hend_eq, show startU.val < startU.val + data.length by omega] using this
        have hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]? := hbs3_ot0
        have hbsrel1 : ∀ bsx, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok bsx →
            bsx.length = bs0.length ∧
            ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsx.val[pos]? = bs0.val[pos]? := by
          intro bsx hbsx; rw [hbs1p, Result.ok.injEq] at hbsx; subst hbsx; exact ⟨hbs3_len, hbs3_ot⟩
        by_cases hE : (ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨
            endU.val ≤ (ss0.val[atIdx.val]'hvl0).total.val
        · -- the end the fragment implies is not below the known end: `ends` runs on a well-formed state
          have hwf1 : ReasmWf mem r1 := by
            refine hwf1x.toWf ?_
            intro ssx hssx hl
            rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [hdm1, show ss1.val[atIdx.val]'hl = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]
            exact slotTotalOk_reach (hswfs0 atIdx.val hat_lt0).totalBound hnr_val hE
          have hgath1 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
              ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := by
            intro ssx hssx h0; rw [hss1, Result.ok.injEq] at hssx; subst hssx
            rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
              simp only [hss1_set, List.getElem_set_self]]
            exact hgath0
          -- Step 2: `ends`
          obtain ⟨b1, r2, hends_post⟩ :=
            reasm_ends_spec mem r1 atIdx endU f.more hwf1 (by rw [hcnt1]; exact hat_lt0)
              (by rw [hdm1, hdm0, hend_eq]; exact hfit_dm) hgath1
          have hends := hends_post.ok_eq
          have hwf2 := hends_post.wf
          have hcnt2 := hends_post.count_eq
          have hdm2 := hends_post.data_max_eq
          have hhold2 := hends_post.holding_eq
          have hearl2 := hends_post.earliest_eq
          have hmem2 := hends_post.memory_eq
          have hss2_rel := hends_post.slots_after
          obtain ⟨ss2, bs2, hsl2⟩ := hwf2.memSlices
          have hss2 := hsl2.slots_ref
          have hbs2 := hsl2.memory_ref
          have hbs2_eq : bs2 = bs3 := by rw [hmem2, hbs1p, Result.ok.injEq] at hbs2; exact hbs2.symm
          subst bs2
          obtain ⟨hss2_len, hss2_at⟩ := hss2_rel ss1 ss2 hss1 hss2
          obtain ⟨hm1_iff, hm0_iff⟩ := hss2_at hvl1
          rw [hsl1_eq] at hm1_iff hm0_iff
          dsimp only at hm1_iff hm0_iff
          cases b1 with
          | false =>
            have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
                ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                  ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
              intro ssx hssx; rw [hss2, Result.ok.injEq] at hssx; subst hssx
              have hv : ss2.val = ss1.val := by
                cases hm : f.more with
                | true => exact (hm1_iff hm).2
                | false => exact (hm0_iff hm).2.1 rfl
              exact ⟨hss2_len.trans hss1l, fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
            obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 (hwf2.toExc _) (hcnt2.trans hcnt1) (hdm2.trans hdm1)
              (hhold2.trans hhold1)
              (fun bsx hbsx => hbsrel1 bsx (by rw [hmem2] at hbsx; exact hbsx)) hss2_eq_all
            have hincons : ∃ f ∈ r_new.fragments, f.more = false ∧ ∃ g' ∈ r_new.fragments, f.finish < g'.finish := by
              cases hm : f.more with
              | true =>
                have hcond := (hm1_iff hm).1
                simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
                obtain ⟨htne, hlt_end⟩ := hcond
                exfalso
                rcases hE with hu | hle
                · exact htne hu
                · omega
              | false =>
                have hcond := (hm0_iff hm).1
                simp only [Bool.false_eq_true, false_iff] at hcond
                by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
                · rw [hreach0] at hreach_lt; unfold Reassembly.reach at hreach_lt
                  obtain ⟨f_old, hf_mem, hf_gt⟩ := reach_gt_exists q_base.fragments endU.val hreach_lt
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_more]; exact hm,
                    f_old, List.mem_append_left _ hf_mem, by rw [hg_finish]; exact hf_gt⟩
                · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨
                      (ss0.val[atIdx.val]'hvl0).total = endU) :=
                    fun hc => hcond ⟨hc, by show newReach.val ≤ endU.val; rw [hnr_val]; omega⟩
                  push Not at hnot_tot
                  have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
                    rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu hnot_tot.1; exact hl
                  obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
                  have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val := fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
                  by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
                  · exact ⟨f_old, List.mem_append_left _ hf_mem, hf_m0, g, List.mem_append_right _ List.mem_cons_self,
                      by rw [hf_fin, hg_finish]; exact hlt_t⟩
                  · exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_more]; exact hm,
                      f_old, List.mem_append_left _ hf_mem, by rw [hg_finish, hf_fin]; omega⟩
            have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
              refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
                (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
              rw [hrnext_eq]
              obtain ⟨last, extra, facts⟩ := fragment_past_final hincons
              exact ⟨.pastLastFragment last extra facts⟩
            obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
            have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r3 }) := by
              rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
              refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
              refine v6_step_bind hends ?_; change (if false = true then _ else _) = _
              simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl
            exact fin ⟨.Done, { host := host_eff, reasm := r3 }, hrun,
              Or.inr (Or.inl { done := rfl, clock := heff_val, core := hostSameCore_refl host_eff,
                               next := ⟨q1x, hstep1x, Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest },
                                 { step := hlift _ hdrop_ev, below := rfl, above := rfl, up := rfl, down := rfl,
                                   time := Or.inl rfl, inv := hinv3, table := hinv6_rest, sent4_eq := rfl }⟩⟩ })⟩
          | true =>
            have hss2_val_set : ∃ newTot : Usize,
                ss2.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } ∧
                ((newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val)) ∧
                (newTot = reasm.UNKNOWN ∨ endU.val ≤ newTot.val) := by
              cases hm : f.more with
              | true =>
                obtain ⟨hcond, hsame⟩ := hm1_iff hm
                exact ⟨(ss0.val[atIdx.val]'hvl0).total, by rw [hsame, hss1_set],
                  by simp only [r_new, hg_more, hm, ↓reduceIte]; exact htot0, hcond.mp rfl⟩
              | false =>
                obtain ⟨_, _, hset⟩ := hm0_iff hm
                obtain ⟨hset_val, hne_unk⟩ := hset rfl
                exact ⟨endU, by rw [hset_val, hss1_set, List.set_set],
                  Or.inr ⟨hne_unk, by simp only [r_new, hg_more, hm, Bool.false_eq_true, ↓reduceIte, hg_finish]⟩,
                  Or.inr (le_refl _)⟩
            obtain ⟨newTot, hss2_set, htot1, hend_le_tot1⟩ := hss2_val_set
            have hvl2 : atIdx.val < ss2.val.length := by simp only [Slice.length] at hss2_len; omega
            have hsl2_eq : ss2.val[atIdx.val]'hvl2 =
                { ss0.val[atIdx.val]'hvl0 with reach := newReach, total := newTot } := by
              simp only [hss2_set, List.getElem_set_self]
            -- Step 3: `ipv6.ecn` + `mark_ecn`
            obtain ⟨ecnU, hecn_op, hecnU_val, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read p (by omega))
            have hecnU_eq : ecnU.val = byteAt (wire p.val) 1 / 16 % 4 := by
              rw [hecnU_val]; unfold ecnField; simp [wire]
            obtain ⟨b2, r3, hmark_post⟩ :=
              reasm_mark_ecn_spec mem r2 atIdx ecnU hwf2 (by rw [hcnt2, hcnt1]; exact hat_lt0)
            have hmark := hmark_post.ok_eq
            have hwf3 := hmark_post.wf
            have hcnt3 := hmark_post.count_eq
            have hdm3 := hmark_post.data_max_eq
            have hhold3 := hmark_post.holding_eq
            have hearl3 := hmark_post.earliest_eq
            have hmem3 := hmark_post.memory_eq
            have hss3_rel := hmark_post.slots_after
            obtain ⟨ss3, bs3', hsl3⟩ := hwf3.memSlices
            have hss3 := hsl3.slots_ref
            have hbs3' := hsl3.memory_ref
            have hbs3_eq' : bs3' = bs3 := by rw [hmem3, hmem2, hbs1p, Result.ok.injEq] at hbs3'; exact hbs3'.symm
            subst bs3'
            have hbs3 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok bs3 := by
              rw [hmem3, hmem2, hbs1p]
            obtain ⟨hss3_len0, hss3_at⟩ := hss3_rel ss2 ss3 hss2 hss3
            obtain ⟨ecn', hecn'_val, hss3_set0, hb2_iff⟩ := hss3_at hvl2
            have hss3_len : ss3.length = ss0.length := hss3_len0.trans (hss2_len.trans hss1l)
            have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
            have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
                { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              simp only [hss3_set0, List.getElem_set_self, hsl2_eq]
            have hss3_set : ss3.val = ss0.val.set atIdx.val
                { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              rw [hss3_set0, hsl2_eq, hss2_set, List.set_set]
            have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
              rw [hecn'_val, hsl2_eq]; dsimp only
              rw [hecn0, hecnU_eq, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
              simp only [r_new, List.map_append, List.map_singleton, foldl_or_append_singleton, hg_ecn]
            cases b2 with
            | false =>
              have hss3_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ssx →
                  ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                    ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
                intro ssx hssx; rw [hss3, Result.ok.injEq] at hssx; subst hssx
                exact ⟨hss3_len, fun i hi hne => by
                  simp only [hss3_set0, hss2_set, List.getElem_set_ne (Ne.symm hne)]⟩
              obtain ⟨r4, hfree4, hinv4⟩ := hinv_free_drop r3 (hwf3.toExc _)
                (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hhold3.trans (hhold2.trans hhold1))
                (fun bsx hbsx => hbsrel1 bsx (by rw [hmem3, hmem2] at hbsx; exact hbsx)) hss3_eq_all
              have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
                refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
                  (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
                rw [hrnext_eq]
                have hmix : 0 ∈ r_new.fragments.map Fragment.ecn ∧ 3 ∈ r_new.fragments.map Fragment.ecn := by
                  have h9 : ecn'.val &&& 9 = 9 := by by_contra hne; exact absurd (hb2_iff.mpr hne) (by decide)
                  have ⟨hb0, hb3⟩ : ecn'.val.testBit 0 = true ∧ ecn'.val.testBit 3 = true := by
                    by_contra hnot; exact (mark_ecn_bit_iff ecn'.val).mpr hnot h9
                  rw [hecn'_fold, testBit_fold] at hb0 hb3
                  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hb0 hb3
                  exact ⟨hb0, hb3⟩
                refine ⟨.conflictingEcn ?_⟩
                rintro ⟨code, _, hce, _⟩; exact (hce hmix.2).1 hmix.1
              obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
              have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r4 }) := by
                rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
                exact v6_step_bind hfree4 rfl
              exact fin ⟨.Done, { host := host_eff, reasm := r4 }, hrun,
                Or.inr (Or.inl { done := rfl, clock := heff_val, core := hostSameCore_refl host_eff,
                                 next := ⟨q1x, hstep1x, Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest },
                                   { step := hlift _ hdrop_ev, below := rfl, above := rfl, up := rfl, down := rfl,
                                     time := Or.inl rfl, inv := hinv4, table := hinv6_rest, sent4_eq := rfl }⟩⟩ })⟩
            | true =>
              have hecn'_nmix : (ecn'.val &&& 9) ≠ 9 := hb2_iff.mp rfl
              have hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
                  (f.more = false → r_new.last = some f.finish) := by
                intro f0 hf0
                simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                rcases hf0 with hm_o | rfl
                · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := hfrags0 f0 hm_o
                  refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
                  have hlo := hm0 hfm
                  cases hgm : g.more with
                  | true => dsimp only [r_new]; simp [hgm, hlo]
                  | false =>
                    have hm_f : f.more = false := hg_more.symm.trans hgm
                    obtain ⟨hcond0, _, _⟩ := hm0_iff hm_f
                    have hc0 := hcond0.mp rfl
                    rcases htot0 with ⟨_, hno⟩ | ⟨htne, hls⟩
                    · rw [hlo] at hno; cases hno
                    · rw [hlo] at hls
                      rcases hc0.1 with hu | heq_e
                      · exact absurd hu htne
                      · have hf_eq : f0.finish = endU.val := by have := Option.some.inj hls; rw [this, heq_e]
                        dsimp only [r_new]; simp [hgm, hg_finish, hf_eq]
                · refine ⟨haligned, by rw [hg_start, hstart_eq]; omega, by rw [hg_finish, hend_eq, hdm0]; exact hfit_dm,
                    by rw [hg_ecn]; exact Nat.mod_lt _ (by decide), fun hgm => by dsimp only [r_new]; simp [hgm]⟩
              have hreach_new : newReach.val = r_new.reach := by
                rw [hnr_val, hreach0, ← hg_finish]; unfold Reassembly.reach; simp only [r_new, reach_append_singleton]
              have hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n := by
                intro n hn
                cases hgm : g.more with
                | true =>
                  simp only [r_new, hgm, ↓reduceIte] at hn
                  obtain ⟨f0, hf0, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn
                  exact ⟨f0, List.mem_append_left _ hf0, hfm, hff⟩
                | false =>
                  simp only [r_new, hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩
              have hblks_new : ∀ b < r0.data_max.val / 8,
                  bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
                    ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish := by
                intro b hb
                rw [hbs3_bk b hb]
                by_cases hhit : startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val
                · simp only [hhit.1, hhit.2.1, hhit.2.2, and_self, ↓reduceIte, true_iff]
                  exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_start, hg_finish]; exact hhit.1,
                    by rw [hg_start]; exact hhit.2.1, by rw [hg_finish]; exact hhit.2.2⟩
                · simp only [hhit, ↓reduceIte, hblks0 b hb]
                  constructor
                  · rintro ⟨f0, hf0, h1, h2, h3⟩; exact ⟨f0, List.mem_append_left _ hf0, h1, h2, h3⟩
                  · rintro ⟨f0, hf0, h1, h2, h3⟩
                    simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                    rcases hf0 with hmo | rfl
                    · exact ⟨f0, hmo, h1, h2, h3⟩
                    · rw [hg_start] at h1 h2; rw [hg_finish] at h1 h3; exact absurd ⟨h1, h2, h3⟩ hhit
              have hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
                  ∃ f ∈ r_new.fragments, ∃ u : U8,
                    bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
                    f.byteAt pos = some (UInt8.ofBitVec u.bv) := by
                rintro pos ⟨f0, hf0, hlo0, hhi0⟩
                have hpos_lt : pos < r0.data_max.val := by have := (hfrags_new f0 hf0).2.2.1; omega
                rw [hbs3_dt pos hpos_lt]
                by_cases hin : startU.val ≤ pos ∧ pos < endU.val
                · simp only [hin.1, hin.2, and_self, ↓reduceIte]
                  have hidx_d : pos - startU.val < data.val.length := by show pos - startU.val < data.length; omega
                  refine ⟨g, List.mem_append_right _ List.mem_cons_self, data.val[pos - startU.val]'hidx_d,
                    List.getElem?_eq_getElem hidx_d, ?_⟩
                  unfold Fragment.byteAt
                  simp only [hg_start, hin.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map, List.getElem?_eq_getElem hidx_d, Option.map_some]
                · simp only [hin, ↓reduceIte]
                  have hex_old : ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
                    simp only [r_new, List.mem_append, List.mem_singleton] at hf0
                    rcases hf0 with hmo | rfl
                    · exact ⟨f0, hmo, hlo0, hhi0⟩
                    · rw [hg_start] at hlo0; rw [hg_finish] at hhi0; exact absurd ⟨hlo0, hhi0⟩ hin
                  obtain ⟨f', hf', u, hu, hfb⟩ := hdat0 pos hex_old
                  exact ⟨f', List.mem_append_left _ hf', u, hu, hfb⟩
              by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
              · obtain ⟨hstart0, hhd0_u⟩ := hfirst0
                have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
                have hfo0 : fragOffset (wire p.val) at_f.val = 0 := by
                  have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega
                obtain ⟨hfm_t, hinv_insp, hinv_fext, hinv_shift⟩ := hzero_props hfo0
                have hqbase_znone : q_base.zero = none := hhd0_0.mp (by rw [hhd0_u]; rfl)
                have hrnew_z : r_new.zero = some (zero6of (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val h.field.val (cast != .Unicast)) := by
                  simp only [r_new, hqbase_znone, z0, zeroIf6, hg_start0, ↓reduceIte]
                have hbs3_dt0_0 : ∀ pos < r0.data_max.val,
                    bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
                      if pos < data.length then data.val[pos]?
                      else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
                  have := hbs3_dt pos hpos; rw [hstart0] at this; simp [hend_eq, hstart0] at this; exact this
                obtain ⟨r5, ss5, bs4, hkz⟩ :=
                  v6_gather_keep_zero_spec mem c e4 e6 g4 g6 cast p h at_f i1 f h40_atf hatf_128 hi1_val hatf8_le hend_le
                    hlim_eq hfld_pos hv6 haddr hf_next hfm_t hinv_insp hinv_fext hinv_shift
                    data hdata_val hdata_len atIdx r0 r3 (by rw [hdm0, hdmx]; exact hdl_le_dm)
                    key rfl hcanon k hkey_eq r_new hrnew_z
                    g hg_start0 (by rw [hg_finish, hend_eq, hstart0]; simp) (by rw [hg_more, hf_more]; exact hfm_t)
                    hg_ecn (List.mem_append_right _ List.mem_cons_self)
                    ss0 bs0 ss3 bs3
                    hrinv0.wf.dataMaxAligned hss0 hbs0 hvl0 hgath0 hkey0 hhd0_u hwf3
                    (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
                    (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hearl3.trans (hearl2.trans hearl1))
                    (hhold3.trans (hhold2.trans hhold1))
                    hss3 hbs3 hss3_len hbs3_len
                    newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp) hss3_set hbs3_dt0_0 hbs3_ot
                    htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix hq_nab hmatch0.deadlineEq
                    hmatch0.firstEq hmatch0.timeoutEq
                have hstep_z := hkz.run_eq
                have hwf5 := hkz.wf
                have hcnt5 := hkz.count
                have hdm5 := hkz.data_max
                have hearl5 := hkz.earliest
                have hhold5 := hkz.holding
                have hss5_ref := hkz.slots_ok
                have hbs4 := hkz.memory_ok
                have hss5_len := hkz.slots_len
                have hbs4_len := hkz.memory_len
                have hss5_ne := hkz.slots_other
                have hat5 := hkz.slot_at
                have hbs4_ot := hkz.memory_other
                have hmatch5 := hkz.slot_matches
                have hzok5 := hkz.zero_ok
                have zeroDestination5 := hkz.zero_destination
                have zeroKeyDestination5 : ∀ z, r_new.zero = some z → ∀ source destination ident,
                    k = Key.v6 source destination ident → destination6 z.header = destination := by
                  intro z stored source destination ident keyed
                  have packetKey : Key.v6 (source6 (wire p.val)) (destination6 (wire p.val))
                      (fragId (wire p.val) at_f.val) = Key.v6 source destination ident := keyed
                  have destinationEq := (Key.v6.inj packetKey).2.1
                  exact (zeroDestination5 z stored).trans destinationEq
                have hzok5_current : ∀ z, r_new.zero = some z → V6ZeroOk (hostOf c e4 e6 g4 g6) z := by
                  intro z stored
                  have zeroOk := hzok5 z stored
                  refine { zeroOk with headerAddr := ?_ }
                  exact addressed6_of_current_destination c e4 e6 g4 g6 hinv.cfgOk
                    (hostOf c e4 e6 g4 g6) z.header (wire p.val) zeroOk.head40 zeroOk.headerAddr haddr
                    (zeroKeyDestination5 z stored _ _ _ rfl)
                have hrinv5 : ReasmInv mem (hostOf c e4 e6 g4 g6) r5 q1.reasm :=
                  hmk_rinv r5 ss5 bs4 hwf5 hcnt5 hdm5 hearl5 hss5_ref hbs4 hss5_len hbs4_len (hss5_ne hss5_len)
                    (fun h => ⟨by rw [(hat5 h).1]; rfl, (hat5 h).2.1, (hat5 h).2.2, by rw [hrnext_eq]; exact hmatch5 h⟩) hbs4_ot
                obtain ⟨a', s', hgf⟩ :=
                  v6_gather_finish_spec mem c e4 e6 g4 g6 s q hinv live hinv6 eff t heff_val heff_ge heff_lt key rfl k hk_v6 r_new
                    (fun z stored => (hzok5_current z stored).toV6ZeroStored)
                    (fun _ => hzok5_current) (fun z stored => (hzok5_current z stored).headerAddr)
                    hpos_new zeroKeyDestination5
                    atIdx r5 (by rw [hcnt5]; exact hat_lt0) (hcnt5.trans hcnt0) (hdm5.trans hdm0) (hhold5.trans hhold0) q1
                    (by simp only [q1, hrnext_eq, qrRest]) hrinv5
                    (fun ssc bsc hssc hbsc => by
                      rw [hss5_ref, Result.ok.injEq] at hssc; subst hssc
                      rw [hbs4, Result.ok.injEq] at hbsc; subst hbsc
                      have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
                      exact ⟨hvl5, (hat5 hvl5).1, (hat5 hvl5).2.2, by rw [hdm5]; exact hmatch5 hvl5⟩)
                have hres' := hgf.outcome
                have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') := by
                  rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                  refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                  simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                  change (if true = true then _ else _) = _; simp only [↓reduceIte, hstart0]
                  exact hstep_z a' s' (fun r_fin => do
                    let b4 ← reasm.Reassembly.complete mem r_fin atIdx
                    if b4 then v6.reassembled mem { host := host_eff, reasm := r_fin } eff atIdx
                    else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_fin } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) hgf.run_ok
                have hnow' : s'.host.now.val = t := by rw [hgf.core.now_eq]; exact heff_val
                rcases hres' with ⟨rfl, hrest⟩ | ⟨rfl, ⟨hhd, hlive⟩, hs4'⟩
                · rcases hrest with ⟨hinv', hinv6', hunf', hs4'⟩ | ⟨hfin, ev2, q2, hsilent⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl { done := rfl, clock := hnow', core := hgf.core,
                                                                      next := ⟨q1, hstep1 (by rw [hrnext_eq]; exact hunf'), Or.inl ⟨hinv', hinv6', hs4'⟩⟩ })⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl { done := rfl, clock := hnow', core := hgf.core,
                                                                      next := ⟨{ q1 with held := some k }, hstep1_held (by rw [hrnext_eq]; exact hfin), Or.inr ⟨ev2, q2, hsilent⟩⟩ })⟩
                · have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
                  have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
                    have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
                  have hr_eq : hhd.r = r_next :=
                    pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
                  exact fin ⟨.Held, s', hrun_full, Or.inr (Or.inr { held := rfl, clock := hnow', core := hgf.core,
                                                                    next := ⟨{ q1 with held := some k }, hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩, ⟨hhd, hlive⟩, hs4'⟩ })⟩
              · -- Not first offset-zero fragment: `r_new.zero = q_base.zero`!
                have hrnew_z : r_new.zero = q_base.zero := by
                  cases hz_o : q_base.zero with
                  | some z' => simp [r_new, hz_o]
                  | none =>
                    have hhd0_eq : (ss0.val[atIdx.val]'hvl0).head = 0#usize := UScalar.eq_of_val_eq (by rw [hhd0_0.mpr hz_o]; rfl)
                    have hstart_ne : startU ≠ 0#usize := fun hs => hfirst0 ⟨hs, hhd0_eq⟩
                    have hg_s_ne : g.start ≠ 0 := fun h0 => hstart_ne (UScalar.eq_of_val_eq (by rw [← hg_start, h0]; rfl))
                    simp [r_new, hz_o, z0, zeroIf6, hg_s_ne]
                have hzok_same : ∀ z, r_new.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z := by
                  intro z stored
                  have oldStored : q_base.zero = some z := hrnew_z.symm.trans stored
                  exact hqbase_zok z oldStored
                have headerAdmitted : ∀ z, r_new.zero = some z → Addressed6 (hostOf c e4 e6 g4 g6) z.header := by
                  intro z stored
                  have zeroOk := hzok_same z stored
                  exact addressed6_of_source_and_current_destination c e4 e6 g4 g6 hinv.cfgOk
                    z.header (wire p.val) zeroOk.head40 zeroOk.headerSource haddr
                    (hkey_new z stored _ _ _ rfl)
                have hmatch3 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new :=
                  v6_gather_nonfirst_slot_match c e4 e6 g4 g6 r0 atIdx startU endU newTot newReach ecn' key k q_base r_new g
                    ss0 ss3 bs0 bs3 hat_lt0 hvl0 hvl3 hblen0 hbs3_len hrinv0.wf.dataMaxAligned
                    rfl hcanon hkey_eq hgath0 hkey0 hq_nab (by have hm := hmatch0; rwa [hkey_eq] at hm) hqbase_pos hnov
                    hg_start hg_finish (by omega) rfl rfl rfl hrnew_z hsl3_eq hbs3_hd
                    (fun pos hpos => by
                      have h := hbs3_dt pos hpos
                      by_cases hin : startU.val ≤ pos ∧ pos < endU.val
                      · simp only [hin, ↓reduceIte]
                        rfl
                      · simp only [hin, ↓reduceIte] at h ⊢; exact h)
                    htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix
                have hrinv3 : ReasmInv mem (hostOf c e4 e6 g4 g6) r3 q1.reasm :=
                  hmk_rinv r3 ss3 bs3 hwf3 (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1))
                    (hearl3.trans (hearl2.trans hearl1)) hss3 hbs3 hss3_len hbs3_len
                    (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
                    (fun h => ⟨by rw [hsl3_eq, hgath0]; rfl, by rw [hsl3_eq], by rw [hsl3_eq]; exact hkey0, by rw [hrnext_eq]; exact hmatch3⟩)
                    hbs3_ot
                obtain ⟨a', s', hgf⟩ :=
                  v6_gather_finish_spec mem c e4 e6 g4 g6 s q hinv live hinv6 eff t heff_val heff_ge heff_lt key rfl k hk_v6 r_new
                    hzok_same (fun input z stored => hqbase_live input z (hrnew_z.symm.trans stored))
                    headerAdmitted hpos_new hkey_new
                    atIdx r3 (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
                    ((hcnt3.trans (hcnt2.trans hcnt1)).trans hcnt0) ((hdm3.trans (hdm2.trans hdm1)).trans hdm0)
                    ((hhold3.trans (hhold2.trans hhold1)).trans hhold0) q1 (by simp only [q1, hrnext_eq, qrRest]) hrinv3
                    (fun ssc bsc hssc hbsc => by
                      rw [hss3, Result.ok.injEq] at hssc; subst hssc
                      rw [hbs3, Result.ok.injEq] at hbsc; subst hbsc
                      exact ⟨hvl3, by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq]; exact hkey0,
                        by rw [hdm3, hdm2, hdm1]; exact hmatch3⟩)
                have hres' := hgf.outcome
                have hrun_full : v6.gather mem s_o now cast p h at_f = ok (a', s') := by
                  rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
                  refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
                  refine v6_step_bind hends ?_; change (if true = true then _ else _) = _
                  simp only [↓reduceIte]; refine v6_step_bind hecn_op (v6_step_bind hmark ?_)
                  change (if true = true then _ else _) = _; simp only [↓reduceIte]
                  by_cases hs0 : startU = 0#usize
                  · have hhd_ne : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
                    have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
                      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
                      rw [hx, hxv]
                    have hsl3_hdne : (ss3.val[atIdx.val]'hvl3).head ≠ 0#usize := by rw [hsl3_eq]; exact hhd_ne
                    simp only [hs0, ↓reduceIte]
                    refine v6_step_bind hss3 (v6_step_bind hsl3_idx ?_)
                    simp only [hsl3_hdne, ↓reduceIte]; exact hgf.run_ok
                  · simp only [hs0, ↓reduceIte]; exact hgf.run_ok
                have hnow' : s'.host.now.val = t := by rw [hgf.core.now_eq]; exact heff_val
                rcases hres' with ⟨rfl, hrest⟩ | ⟨rfl, ⟨hhd, hlive⟩, hs4'⟩
                · rcases hrest with ⟨hinv', hinv6', hunf', hs4'⟩ | ⟨hfin, ev2, q2, hsilent⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl { done := rfl, clock := hnow', core := hgf.core,
                                                                      next := ⟨q1, hstep1 (by rw [hrnext_eq]; exact hunf'), Or.inl ⟨hinv', hinv6', hs4'⟩⟩ })⟩
                  · exact fin ⟨.Done, s', hrun_full, Or.inr (Or.inl { done := rfl, clock := hnow', core := hgf.core,
                                                                      next := ⟨{ q1 with held := some k }, hstep1_held (by rw [hrnext_eq]; exact hfin), Or.inr ⟨ev2, q2, hsilent⟩⟩ })⟩
                · have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
                  have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
                    have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
                  have hr_eq : hhd.r = r_next :=
                    pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
                  exact fin ⟨.Held, s', hrun_full, Or.inr (Or.inr { held := rfl, clock := hnow', core := hgf.core,
                                                                    next := ⟨{ q1 with held := some k }, hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩, ⟨hhd, hlive⟩, hs4'⟩ })⟩

        · -- the fragment's end lies below the known end: `ends` refuses it
          have htot_ne : (ss0.val[atIdx.val]'hvl0).total ≠ reasm.UNKNOWN := fun hu => hE (Or.inl hu)
          have htot_lt : (ss0.val[atIdx.val]'hvl0).total.val < endU.val := by
            by_contra hge; exact hE (Or.inr (by omega))
          obtain ⟨r2, hends_post⟩ :=
            reasm_ends_bad_spec mem r1 atIdx endU f.more hwf1x (by rw [hcnt1]; exact hat_lt0)
              (fun ssx hssx h0 => by
                rw [hss1, Result.ok.injEq] at hssx; subst hssx
                rw [show ss1.val[atIdx.val]'h0 = { ss0.val[atIdx.val]'hvl0 with reach := newReach } from by
                  simp only [hss1_set, List.getElem_set_self]]
                exact ⟨htot_ne, htot_lt⟩)
          have hends := hends_post.ok_eq
          have hwf2x := hends_post.wf
          have hcnt2 := hends_post.count_eq
          have hdm2 := hends_post.data_max_eq
          have hhold2 := hends_post.holding_eq
          have hmem2 := hends_post.memory_eq
          have hss2eq := hends_post.slots_same
          have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
              ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
            intro ssx hssx
            have hv := hss2eq ss1 ssx hss1 hssx
            exact ⟨by simp only [Slice.length] at hss1l ⊢; rw [hv]; exact hss1l,
              fun i hi hne => by simp only [hv, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
          obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 hwf2x (hcnt2.trans hcnt1) (hdm2.trans hdm1)
            (hhold2.trans hhold1)
            (fun bsx hbsx => hbsrel1 bsx (by rw [hmem2] at hbsx; exact hbsx)) hss2_eq_all
          have hincons : ∃ f ∈ r_new.fragments, f.more = false ∧ ∃ g' ∈ r_new.fragments, f.finish < g'.finish := by
            have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
              rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩; exact absurd hu htot_ne; exact hl
            obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
            exact ⟨f_old, List.mem_append_left _ hf_mem, hf_m0, g, List.mem_append_right _ List.mem_cons_self,
              by rw [hf_fin, hg_finish]; exact htot_lt⟩
          have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm6 k) { q with reasm := qrRest } := by
            refine StepDropReasm6Facts.step_of (r := r_next) (mem := List.mem_append_right _ List.mem_cons_self)
              (key_v6 := hk_v6) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
            rw [hrnext_eq]
            obtain ⟨last, extra, facts⟩ := fragment_past_final hincons
            exact ⟨.pastLastFragment last extra facts⟩
          obtain ⟨q1x, hstep1x, hlift⟩ := hstep1_drop
          have hrun : v6.gather mem s_o now cast p h at_f = ok (.Done, { host := host_eff, reasm := r3 }) := by
            rw [hgather_prefix]; refine v6_step_bind hplace ?_; rw [hpl]
            refine v6_step_bind rfl ?_; simp only [Bool.false_eq_true, ↓reduceIte]
            refine v6_step_bind hends ?_; change (if false = true then _ else _) = _
            simp only [Bool.false_eq_true, ↓reduceIte]; exact v6_step_bind hfree3 rfl
          exact fin ⟨.Done, { host := host_eff, reasm := r3 }, hrun,
            Or.inr (Or.inl { done := rfl, clock := heff_val, core := hostSameCore_refl host_eff,
                             next := ⟨q1x, hstep1x, Or.inr ⟨.dropReasm6 k, { q with reasm := qrRest },
                               { step := hlift _ hdrop_ev, below := rfl, above := rfl, up := rfl, down := rfl,
                                 time := Or.inl rfl, inv := hinv3, table := hinv6_rest, sent4_eq := rfl }⟩⟩ })⟩
#print axioms v6_gather_carried_spec

end IpLayerV6
