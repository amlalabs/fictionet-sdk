import StackProofs.Top.Glue.PollEntryIpConfiguredFragHelpersV4
import IpLayer.Lemmas.V4.Arrive.V4Fragment

/-! Configured IPv4 fragment reassembly (`v4.fragment`) directly on
`IpConfiguredInv` with live static routes (`r4`, `r6`), merging retained
legacy IPv4 reassembly config with the current effective host config so old
and new IPv4 slots coexist without dropping old entries. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4FragmentAndArriveConfigured

variable {R MB : Usize}

/-- Postcondition of native `v4.fragment` on `IpConfiguredInv` with live `r4`. -/
structure V4FragmentConfiguredPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop where
  run : v4.fragment (StackEffect.Tx.ipMem R MB) s now link p = ok (a, s')
  not_refused : match (generalizing := false) a with | .Refused _ => False | _ => True
  limit_last : s'.host.limit.last = s.host.limit.last
  now_ge : s.host.now.val ≤ s'.host.now.val
  outcome :
    (a = .Done ∧ ∃ q', q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧ q'.held = none ∧
      IpConfiguredInv c e4 e6 r4 r6 g4 g6 s' q') ∨
    (a = .Held ∧ ∃ q', q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 ∧
      Nonempty (V4HeldConfigured c e4 e6 r4 r6 g4 g6 s' q'))

/-- Native `v4.fragment` directly on `IpConfiguredInv` with live `r4` and
`now.val < U64.max` (merging retained legacy IPv4 reassembly config with the
current host config so legacy and new IPv4 slots coexist without dropping old
entries). -/
theorem v4_fragment_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (hnow_lt : now.val < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hot : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hnwh : ¬ Whole4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (htos : h.tos.val = v4Tos (wire p.val))
    (hid : h.identification.val = v4Identification (wire p.val))
    (hfo : h.fragment_offset.val = v4FragmentOffset (wire p.val))
    (hmf : h.more_fragments = v4MF (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val)) :
    ∃ a s', V4FragmentConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p a s' := by
  let mem := StackEffect.Tx.ipMem R MB
  have allowed := taken_source_route_allowed hot
  have hlen_p : (wire p.val).length = p.length := wire_length p.val
  have hhl_tl : h.header_len.val ≤ h.total_len.val := by rw [hhl, htl]; exact hwf.fields.header_le_total
  have htl_le : h.total_len.val ≤ p.length := by rw [htl, ← hlen_p]; exact hwf.fields.total_le_len
  have hfo_lt : h.fragment_offset.val < 8192 := by rw [hfo]; unfold v4FragmentOffset; exact Nat.mod_lt _ (by decide)
  have h65536_max : (65536 : Nat) ≤ Usize.max := by clear * -; scalar_tac
  let foU : Usize := UScalar.cast .Usize h.fragment_offset
  have hfoU_val : foU.val = h.fragment_offset.val := U16.cast_Usize_val_eq h.fragment_offset
  obtain ⟨startU, hstart_op, hstart_val⟩ := ok_of_spec
    (UScalar.mul_spec (x := foU) (y := 8#usize) (by rw [UScalar.max_USize_eq, show (8#usize : Usize).val = 8 from rfl]; omega))
  have hstart_eq : startU.val = 8 * v4FragmentOffset (wire p.val) := by rw [hstart_val, hfoU_val, hfo]; change _ * 8 = _; omega
  obtain ⟨data, hdata_op, hdata_val, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧ sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, h1, h2⟩; exact ⟨h1, h2⟩)
  have hdata_w : wire data.val = payload4 (wire p.val) := by
    rw [hdata_val, hhl, htl]; unfold payload4 slice v4HeaderLen; simp [List.slice, wire_take, wire_drop]
  obtain ⟨bmul, hbmul_op, hbmul_iff⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have hbmul_eq : bmul = true ↔ data.length % 8 = 0 :=
    Iff.of_eq (by simpa only [Slice.len_val, show (8#usize : Usize).val = 8 from rfl] using hbmul_iff)
  have hnoop : v4.fragment mem s now link p = ok (.Done, s) →
      ∃ a s', V4FragmentConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p a s' :=
    fun hrun => ⟨.Done, s, hrun, trivial, rfl, Nat.le_refl _, Or.inl ⟨rfl, q, rfl, rfl, hinv.heldNone, hinv⟩⟩
  by_cases hbad_align : (h.more_fragments && (¬ bmul)) = true
  · exact hnoop (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]; simp only [hbad_align, ↓reduceIte])
  have hbad_align_f : (h.more_fragments && (¬ bmul)) = false := Bool.eq_false_iff.mpr hbad_align
  have haligned : Aligned (piece4 (wire p.val)) := by
    intro hmf_t
    have h1 : h.more_fragments = true := hmf.trans hmf_t
    rw [h1, Bool.true_and, decide_eq_false_iff_not, not_not] at hbad_align_f
    show (payload4 (wire p.val)).length % 8 = 0; rw [← hdata_w, wire_length]; exact hbmul_eq.mp hbad_align_f
  by_cases hgt_dm : Slice.len data > s.reasm.data_max
  · exact hnoop (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm])
  have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac); omega
  obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
  by_cases hgt_rem : startU > remU
  · exact hnoop (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm, hrem_op, bind_ok, hgt_rem])
  have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
    have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac); rw [hrem_val, Slice.len_val] at this; omega
  let eff : U64 := if now > s.host.now then now else s.host.now
  have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : s.host.now.val ≤ eff.val := by dsimp only [eff]; split_ifs with hgt <;> scalar_tac
  have heff_lt : eff.val < U64.max := by dsimp only [eff]; split_ifs <;> [exact hnow_lt; exact hinv.nowBelowMax]
  obtain ⟨_, hrinv_init⟩ := hinv.reasm
  have hdm_b := hrinv_init.wf.dataMaxBound
  obtain ⟨endU, hend_op, hend_eq⟩ := ok_of_spec
    (UScalar.add_spec (x := startU) (y := Slice.len data) (by rw [UScalar.max_USize_eq]; show startU.val + data.length ≤ _; omega))
  let key : reasm.Key :=
    { source := core.convert.num.FromU128U32.from h.source,
      destination := core.convert.num.FromU128U32.from h.destination,
      id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol }
  have hks_v : key.source.val = h.source.val := by
    show (core.convert.num.FromU128U32.from h.source).val = _; unfold core.convert.num.FromU128U32.from
    simp only [UScalar.val, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le (u32_lt h.source) (by decide))
  have hkd_v : key.destination.val = h.destination.val := by
    show (core.convert.num.FromU128U32.from h.destination).val = _; unfold core.convert.num.FromU128U32.from
    simp only [UScalar.val, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le (u32_lt h.destination) (by decide))
  have hki_v : key.id.val = h.identification.val := by
    show (core.convert.num.FromU32U16.from h.identification).val = _; unfold core.convert.num.FromU32U16.from
    simp only [UScalar.val, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le (u16_lt h.identification) (by decide))
  have hcanon : KeyCanonical key := ⟨by rw [hks_v]; exact u32_lt _, by rw [hkd_v]; exact u32_lt _, by rw [hki_v]; exact u16_lt _⟩
  have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
    have h4 : (source4 (wire p.val)).length = 4 := by have := hwf.1; unfold source4 slice; rw [List.length_take, List.length_drop]; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by rw [hsrc]; unfold source4 v4Src be32; rw [beNat_slice4]; rfl
    rw [hbe, Nat.mod_eq_of_lt (u32_lt _)]
  have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
    have h4 : (destination4 (wire p.val)).length = 4 := by have := hwf.1; unfold destination4 slice; rw [List.length_take, List.length_drop]; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by rw [hdst]; unfold destination4 v4Dst be32; rw [beNat_slice4]; rfl
    rw [hbe, Nat.mod_eq_of_lt (u32_lt _)]
  have hkey_eq : keyOf key = Host.key4 (wire p.val) := by
    unfold keyOf Host.key4; dsimp only [key]; rw [hks_v, hkd_v, hki_v, ← hsrc_nb, ← hdst_nb, hpr, hid]
  have hto_eq_o : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = s.host.config.reassembly_timeout_ms.val := by
    rw [hkey_eq, hinv.cfgEq]; unfold timeout hostOf RfcFormIpReading.ipHostOf Host.key4
    have := hinv.cfgOk.reassembly_timeout_pos; dsimp only; omega
  rename' s => s_o, q => q_o, hinv => hinv_o
  obtain ⟨s, q, hexp⟩ := expire_key4_configured hinv_o key hcanon rfl eff heff_ge heff_lt
  have hinv := hexp.inv
  -- Merge retained reassembly config with the current effective host config!
  obtain ⟨mCfg, hto_m, hweak_r, hrinv_s⟩ := hinv.reasm_merged
  have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hexp.data_max]; exact hfit_dm_o
  have hto_m_key : timeout mCfg (keyOf key) = s.host.config.reassembly_timeout_ms.val := by
    rw [hto_m, hexp.config]; exact hto_eq_o
  have hdm_pos : 0 < s.reasm.data_max.val := by
    have h1 := hinv.dataRoom; have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := hostOf_limit4_ge hinv.cfgOk; omega
  obtain ⟨atIdx, r0, hslot_post⟩ := v4_slot_for_spec mem mCfg s.reasm q.reasm key eff
    s.host.config.reassembly_timeout_ms hrinv_s hcanon hinv.holdNone hdm_pos
    (by rw [hinv.cfgEq]; exact hinv.timeoutHalf)
  by_cases hat_eq : atIdx = r0.count
  · obtain ⟨hr0_eq, _⟩ := hslot_post.no_slot (by rw [hat_eq, hslot_post.count])
    refine ⟨.Done, s, ?_, trivial, hexp.limit_last, hexp.now_ge,
      Or.inl ⟨rfl, q, hexp.sent4, hexp.errors6, hinv.heldNone, hinv⟩⟩
    unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
    rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
    simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm, hrem_op, bind_ok, hgt_rem,
      heff_ok, hend_op]
    have hexp_run : Ip.expire_key mem s_o key eff = ok s := hexp.run
    have hslot_run : v4.slot_for mem s.reasm key eff s.host.config.reassembly_timeout_ms = ok (atIdx, r0) := hslot_post.run
    rw [hexp_run, bind_ok, hslot_run, bind_ok]
    change (if atIdx = r0.count then ok (fictionet_core.layer.Arrival.Done, { s with reasm := r0 }) else _) = _
    simp only [hat_eq, ↓reduceIte, hr0_eq]
  · have hat_lt : atIdx.val < s.reasm.count.val := by
      have : atIdx.val ≠ s.reasm.count.val := fun e => hat_eq (UScalar.eq_of_val_eq (by rw [hslot_post.count]; exact e))
      have := hslot_post.idx_le; omega
    have hat_lt0 : atIdx.val < r0.count.val := by rw [hslot_post.count]; exact hat_lt
    obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hslot_post.slot hat_lt
    obtain ⟨ss0, bs0, hsl0⟩ := hrinv0.wf.memSlices
    obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hsl0.slots_ref hsl0.memory_ref
    let k := Host.key4 (wire p.val)
    let g := piece4 (wire p.val)
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g
    let qrRest := qr0.filter (fun e => decide (e.1 ≠ k))
    have hg_start : g.start = startU.val := hstart_eq.symm
    have hg_bytes : g.bytes = wire data.val := hdata_w.symm
    have hg_finish : g.finish = endU.val := by
      unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length]; exact hend_eq.symm
    have hg_more : g.more = h.more_fragments := hmf.symm
    have hg_ecn : g.ecn = h.tos.val % 4 := by unfold g piece4; dsimp only; rw [htos]; rfl
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    have hrest_sub : ∀ e ∈ qrRest, e ∈ q.reasm := by
      intro e he
      simp only [qrRest, List.mem_filter, decide_eq_true_eq] at he
      rcases hqr0_cases with ⟨hsame, _⟩ | ⟨_, hpush⟩ | ⟨_, _, _, _, _, _, hevict⟩
      · rw [← hsame]; exact he.1
      · rw [hpush, List.mem_append, List.mem_singleton] at he
        rcases he.1 with h | h
        · exact h
        · exfalso; exact he.2 (by rw [h, hkey_eq])
      · rw [hevict, List.mem_append, List.mem_singleton] at he
        rcases he.1 with h | h
        · exact (List.mem_filter.mp h).1
        · exfalso; exact he.2 (by rw [h, hkey_eq])
    have hrest_ne : ∀ e ∈ qrRest, e.1 ≠ k := fun e he => by simp only [qrRest, List.mem_filter, decide_eq_true_eq] at he; exact he.2
    have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hrinv0.pairwise k
    have hnot_in_rest : ∀ qx, (k, qx) ∉ qrRest := fun qx hm => hrest_ne (k, qx) hm rfl
    have hqr1_pw : (qrRest ++ [(k, r_new)]).Pairwise (fun a b => a.1 ≠ b.1) := pairwise_append_fresh hpw_rest k r_new hnot_in_rest
    have hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest) := fun k0 q0 hkne => by simp [qrRest, hkne]
    let host_eff := { s.host with now := eff }
    let placedCont := fun r3' =>
      if startU = 0#usize then do
        let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3'.slots
        let s1 ← Slice.index_usize s_sl atIdx
        if s1.head = 0#usize then
          let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.header_len }
          let r4 ← reasm.Reassembly.keep_headers mem r3' atIdx s2
          let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
          let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
          let i10 := Slice.len data
          let i11 := Slice.len data
          let qlen ← if i11 < 8#usize then ok (Slice.len data) else ok 8#usize
          let (s4, index_mut_back1) ← core.array.Array.index_mut
            (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) slot.zero_quote { «end» := qlen }
          let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := qlen }
          let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
          let t_sl := as_mut_back (index_mut_back { slot with zero := i10, cast := link, zero_quote := index_mut_back1 s6 })
          let b3 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
          if b3 then v4.reassembled mem { s with host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
          else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := { r4 with slots := t_sl } })
        else
          let b3 ← reasm.Reassembly.complete mem r3' atIdx
          if b3 then v4.reassembled mem { s with host := host_eff, reasm := r3' } eff atIdx
          else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := r3' })
      else do
        let b3 ← reasm.Reassembly.complete mem r3' atIdx
        if b3 then v4.reassembled mem { s with host := host_eff, reasm := r3' } eff atIdx
        else ok (fictionet_core.layer.Arrival.Done, { s with host := host_eff, reasm := r3' })
    have hfrag_prefix : v4.fragment mem s_o now link p =
        Aeneas.Std.bind (reasm.Reassembly.ends mem r0 atIdx endU h.more_fragments) fun p1 =>
        if p1.1 then
          Aeneas.Std.bind (lift (h.tos &&& 3#u8)) fun i9 =>
          Aeneas.Std.bind (reasm.Reassembly.mark_ecn mem p1.2 atIdx i9) fun p2 =>
          if p2.1 then
            Aeneas.Std.bind (reasm.Reassembly.place_ipv4 mem p2.2 atIdx startU endU data) fun p3 =>
            Aeneas.Std.bind (match p3.1 with | .In => ok false | .Overlap => ok true) fun overlap =>
            if overlap then
              Aeneas.Std.bind (reasm.Reassembly.free mem p3.2 atIdx) fun r4 =>
              ok (.Done, { s with host := host_eff, reasm := r4 })
            else placedCont p3.2
          else
            Aeneas.Std.bind (reasm.Reassembly.free mem p2.2 atIdx) fun r3 =>
            ok (.Done, { s with host := host_eff, reasm := r3 })
        else
          Aeneas.Std.bind (reasm.Reassembly.free mem p1.2 atIdx) fun r2 =>
          ok (.Done, { s with host := host_eff, reasm := r2 }) := by
      have hif_f : ∀ {α : Type _} (A B : α), (if false = true then A else B) = B := fun _ _ => rfl
      have hif_n : ∀ {p : Prop} [Decidable p] {α : Type _} (hp : ¬ p) (A B : α), (if p then A else B) = B :=
        fun hp _ _ => by split_ifs; rfl
      have hl0 : lift (UScalar.cast .Usize h.fragment_offset) = ok (UScalar.cast .Usize h.fragment_offset) := rfl
      have hl1 : lift (core.convert.num.FromU128U32.from h.source) = ok (core.convert.num.FromU128U32.from h.source) := rfl
      have hl2 : lift (core.convert.num.FromU128U32.from h.destination) = ok (core.convert.num.FromU128U32.from h.destination) := rfl
      have hl3 : lift (core.convert.num.FromU32U16.from h.identification) = ok (core.convert.num.FromU32U16.from h.identification) := rfl
      have hexp_run : Ip.expire_key mem s_o key eff = ok s := hexp.run
      have hslot_run : v4.slot_for mem s.reasm key eff s.host.config.reassembly_timeout_ms = ok (atIdx, r0) := hslot_post.run
      unfold v4.fragment
      rw [hot, bind_ok]; dsimp only
      rw [hl0, bind_ok, hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      rw [hbad_align_f, hif_f, hif_n hgt_dm, hrem_op, bind_ok, hif_n hgt_rem, heff_ok, bind_ok, hend_op, bind_ok]
      rw [hl1, bind_ok, hl2, bind_ok, hl3, bind_ok, hexp_run, bind_ok, hslot_run, bind_ok]
      change (if atIdx = r0.count then _ else _) = _
      rw [hif_n hat_eq]
      congr 1
    have hgath_fn0 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
        ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering := by
      intro ss hss h0; rw [hsl0.slots_ref, Result.ok.injEq] at hss; subst hss; exact hgath0
    obtain ⟨b1, r1, hends⟩ := reasm_ends_spec mem r0 atIdx endU h.more_fragments hrinv0.wf hat_lt0
      (by rw [hslot_post.data_max, hend_eq]; exact hfit_dm) hgath_fn0
    obtain ⟨ss1, bs1, hsl1⟩ := hends.wf.memSlices
    have hbs1_eq : bs1 = bs0 := Result.ok_injective (hsl1.memory_ref.symm.trans (by rw [hends.memory_eq]; exact hsl0.memory_ref))
    subst bs1
    obtain ⟨hss1_len, hss1_at⟩ := hends.slots_after ss0 ss1 hsl0.slots_ref hsl1.slots_ref
    obtain ⟨hm1_iff, hm0_iff⟩ := hss1_at hvl0
    have hG0 := hmatch0.gathering hgath0
    cases b1 with
    | false =>
      have hss1_ne : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
          ∃ (hl : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hl; omega) := by
        intro ssx hssx; rw [hsl1.slots_ref, Result.ok.injEq] at hssx; subst hssx
        refine ⟨hss1_len, fun i hi hne => ?_⟩
        cases hm : h.more_fragments with
        | true => have hss := (hm1_iff hm).2; simp only [hss]
        | false => have hss := (hm0_iff hm).2.1 rfl; simp only [hss]
      obtain ⟨r2, hfree2, hinv2⟩ := reasm_free_drop_configured hinv eff hexp.now_le heff_lt
        atIdx r0 r1 qr0 qrRest key k ss0 bs0 hat_lt0 hslot_post.count hslot_post.data_max hslot_post.holding
        hrinv0 hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hrest_sub hrest_ne hmem_rest_iff hpw_rest
        hends.wf hends.count_eq hends.data_max_eq hends.holding_eq hends.memory_eq hss1_ne
      exact ⟨.Done, { s with host := host_eff, reasm := r2 },
        by rw [hfrag_prefix, hends.ok_eq, bind_ok]; dsimp only; rw [hfree2, bind_ok]; rfl,
        trivial, hexp.limit_last, heff_ge,
        Or.inl ⟨rfl, { q with reasm := qrRest }, hexp.sent4, hexp.errors6, hinv.heldNone, hinv2⟩⟩
    | true =>
      obtain ⟨newTot, hss1_set, htot1, hend_le_tot1⟩ : ∃ newTot : Usize,
          ss1.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with total := newTot } ∧
          ((newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val)) ∧
          (newTot = reasm.UNKNOWN ∨ endU.val ≤ newTot.val) := by
        cases hm : h.more_fragments with
        | true =>
          obtain ⟨hcond, hsame⟩ := hm1_iff hm
          exact ⟨(ss0.val[atIdx.val]'hvl0).total, by rw [hsame, List.set_getElem_self],
            by simp only [r_new, hg_more, hm, ↓reduceIte]; exact hG0.total_last, hcond.mp rfl⟩
        | false =>
          obtain ⟨_, _, hset⟩ := hm0_iff hm
          obtain ⟨hset_val, hne_unk⟩ := hset rfl
          exact ⟨endU, hset_val, Or.inr ⟨hne_unk, by simp only [r_new, hg_more, hm, Bool.false_eq_true, ↓reduceIte, hg_finish]⟩,
            Or.inr (le_refl _)⟩
      have hvl1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
      have hsl1_eq : ss1.val[atIdx.val]'hvl1 = { ss0.val[atIdx.val]'hvl0 with total := newTot } := by
        simp only [hss1_set, List.getElem_set_self]
      let ecnU : U8 := h.tos &&& 3#u8
      have hecnU_val : ecnU.val = h.tos.val % 4 := by
        simp only [ecnU, UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      obtain ⟨b2, r2, hmark⟩ := reasm_mark_ecn_spec mem r1 atIdx ecnU hends.wf (by rw [hends.count_eq]; exact hat_lt0)
      obtain ⟨ss2, bs2, hsl2⟩ := hmark.wf.memSlices
      have hbs2_eq : bs2 = bs0 := Result.ok_injective (hsl2.memory_ref.symm.trans (by rw [hmark.memory_eq, hends.memory_eq]; exact hsl0.memory_ref))
      subst bs2
      obtain ⟨hss2_len, hss2_at⟩ := hmark.slots_after ss1 ss2 hsl1.slots_ref hsl2.slots_ref
      obtain ⟨ecn', hecn'_val, hss2_set, hb2_iff⟩ := hss2_at hvl1
      have hvl2 : atIdx.val < ss2.val.length := by simp only [Slice.length] at hss2_len; omega
      have hsl2_eq : ss2.val[atIdx.val]'hvl2 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn' } := by
        simp only [hss2_set, List.getElem_set_self, hsl1_eq]
      have hss2_ne : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
          ∃ (hl : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hl; omega) := by
        intro ssx hssx; rw [hsl2.slots_ref, Result.ok.injEq] at hssx; subst hssx
        exact ⟨hss2_len.trans hss1_len, fun i hi hne => by simp only [hss2_set, hss1_set, List.getElem_set_ne (Ne.symm hne)]⟩
      cases b2 with
      | false =>
        obtain ⟨r3, hfree3, hinv3⟩ := reasm_free_drop_configured hinv eff hexp.now_le heff_lt
          atIdx r0 r2 qr0 qrRest key k ss0 bs0 hat_lt0 hslot_post.count hslot_post.data_max hslot_post.holding
          hrinv0 hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hrest_sub hrest_ne hmem_rest_iff hpw_rest
          hmark.wf (hmark.count_eq.trans hends.count_eq) (hmark.data_max_eq.trans hends.data_max_eq)
          (hmark.holding_eq.trans hends.holding_eq) (hmark.memory_eq.trans hends.memory_eq) hss2_ne
        exact ⟨.Done, { s with host := host_eff, reasm := r3 },
          by rw [hfrag_prefix, hends.ok_eq, bind_ok]; dsimp only
             have hl : lift (h.tos &&& 3#u8) = ok ecnU := rfl
             rw [hl, bind_ok, hmark.ok_eq, bind_ok]; dsimp only; rw [hfree3, bind_ok]; rfl,
          trivial, hexp.limit_last, heff_ge,
          Or.inl ⟨rfl, { q with reasm := qrRest }, hexp.sent4, hexp.errors6, hinv.heldNone, hinv3⟩⟩
      | true =>
        have hecn'_nmix : ecn'.val &&& 9 ≠ 9 := hb2_iff.mp rfl
        have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
          rw [hecn'_val, hsl1_eq]; dsimp only
          rw [hG0.ecn_eq, hecnU_val, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
          simp only [r_new, List.map_append, List.map_singleton, foldl_or_append_singleton, hg_ecn]
        have hgath2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := by
          intro ssx hssx h0; rw [hsl2.slots_ref, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; exact hgath0
        have htot_fit2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length),
              (ssx.val[atIdx.val]'h).total = reasm.UNKNOWN ∨ endU.val ≤ (ssx.val[atIdx.val]'h).total.val := by
          intro ssx hssx h0; rw [hsl2.slots_ref, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; exact hend_le_tot1
        have hfit0 : g.finish ≤ r0.data_max.val := by rw [hg_finish, hend_eq, hslot_post.data_max]; exact hfit_dm
        have hwithin : ∀ n, q_base.last = some n → g.finish ≤ n := by
          intro n hn
          rcases hG0.total_last with ⟨_, empty⟩ | ⟨known, total⟩
          · rw [empty] at hn; cases hn
          rw [hn] at total; cases total; rw [hg_finish]
          cases hm : h.more_fragments with
          | true => exact ((hm1_iff hm).1.mp rfl).resolve_left known
          | false => rw [((hm0_iff hm).1.mp rfl).1.resolve_left known]
        obtain ⟨placed, r3, hplace⟩ := place_ipv4_spec mem r2 atIdx startU endU data bs0 hmark.wf
          (by rw [hmark.count_eq, hends.count_eq]; exact hat_lt0) hend_eq
          (by rw [hmark.data_max_eq, hends.data_max_eq, ← hg_finish]; exact hfit0) hsl2.memory_ref hgath2 htot_fit2
        have hstart8 : startU.val % 8 = 0 := by omega
        have hafter_mark : v4.fragment mem s_o now link p =
            Aeneas.Std.bind (reasm.Reassembly.place_ipv4 mem r2 atIdx startU endU data) fun p3 =>
            Aeneas.Std.bind (match p3.1 with | .In => ok false | .Overlap => ok true) fun overlap =>
            if overlap then
              Aeneas.Std.bind (reasm.Reassembly.free mem p3.2 atIdx) fun r4' =>
              ok (.Done, { s with host := host_eff, reasm := r4' })
            else placedCont p3.2 := by
          rw [hfrag_prefix, hends.ok_eq, bind_ok]; dsimp only
          have hl : lift (h.tos &&& 3#u8) = ok ecnU := rfl
          rw [hl, bind_ok, hmark.ok_eq, bind_ok]; rfl
        by_cases rejected : placed = .Overlap
        · have hbr := hplace.branch; rw [rejected] at hbr
          obtain ⟨_, same⟩ := fragment_placement_overlap hbr (hmark.data_max_eq.trans hends.data_max_eq) hend_eq
            hg_start hg_finish hfit0 hrinv0.wf.dataMaxAligned hstart8 hwithin hG0 hsl2.slots_ref hsl2.memory_ref
          obtain ⟨r4, hfree4, hinv4⟩ := reasm_free_drop_configured hinv eff hexp.now_le heff_lt
            atIdx r0 r2 qr0 qrRest key k ss0 bs0 hat_lt0 hslot_post.count hslot_post.data_max hslot_post.holding
            hrinv0 hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hrest_sub hrest_ne hmem_rest_iff hpw_rest
            hmark.wf (hmark.count_eq.trans hends.count_eq) (hmark.data_max_eq.trans hends.data_max_eq)
            (hmark.holding_eq.trans hends.holding_eq) (hmark.memory_eq.trans hends.memory_eq) hss2_ne
          have hrun : v4.fragment mem s_o now link p = ok (.Done, { s with host := host_eff, reasm := r4 }) := by
            have hrp := hplace.run; rw [rejected, same] at hrp
            rw [hafter_mark, hrp, bind_ok]; dsimp only; rw [bind_ok, hfree4, bind_ok]; rfl
          exact ⟨.Done, { s with host := host_eff, reasm := r4 }, hrun, trivial, hexp.limit_last, heff_ge,
            Or.inl ⟨rfl, { q with reasm := qrRest }, hexp.sent4, hexp.errors6, hinv.heldNone, hinv4⟩⟩
        have hp_in : placed = .In := by cases placed with | In => rfl | Overlap => exact (rejected rfl).elim
        have ⟨hwf3, hcnt3, hdm3, hhold3, hearl3⟩ :
            ReasmWf mem r3 ∧ r3.count = r2.count ∧ r3.data_max = r2.data_max ∧
              r3.holding = r2.holding ∧ r3.earliest = r2.earliest := by
          cases hplace.branch with
          | repeated => exact ⟨hmark.wf, rfl, rfl, rfl, rfl⟩
          | tried _ post => exact ⟨post.wf, post.count_eq, post.data_max_eq, post.holding_eq, post.earliest_eq⟩
        obtain ⟨ss3, bs3, hsl3⟩ := hwf3.memSlices
        obtain ⟨writes, _, hkept, hss3l, hbs3l, hss3_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ :=
          fragment_placement_in hplace.branch hp_in (hmark.data_max_eq.trans hends.data_max_eq) hend_eq
            hg_start hg_finish hfit0 hrinv0.wf.dataMaxAligned hstart8 hwithin hG0 (fun _ => by rw [hsl2_eq, hG0.reach_eq])
            hsl2.slots_ref hsl2.memory_ref hsl3.slots_ref hsl3.memory_ref
        obtain ⟨newReach, hnr_val0, hss3_set0⟩ := hss3_s hvl2
        have hss3_len : ss3.length = ss0.length := hss3l.trans (hss2_len.trans hss1_len)
        have hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val := by
          have hdlen : data.len.val = data.length := by scalar_tac
          rw [hnr_val0, hsl2_eq]; dsimp only; omega
        have hss3_set : ss3.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
          rw [hss3_set0, hsl2_eq, hss2_set, hsl1_eq, hss1_set, List.set_set, List.set_set]
        have hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
            bs3.val[pos]? = bs0.val[pos]? := by simpa [hmark.data_max_eq, hends.data_max_eq] using hbs3_hd0
        have hbs3_dt : ∀ pos < r0.data_max.val,
            bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
              if writes = true ∧ startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
              else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
          simpa [hmark.data_max_eq, hends.data_max_eq, hend_eq] using hbs3_dt0 pos (by rw [hmark.data_max_eq, hends.data_max_eq]; exact hpos)
        have hbs3_bk : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
              if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
              else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := fun b hb => by
          have := hbs3_bk0 b (by rw [hmark.data_max_eq, hends.data_max_eq]; exact hb)
          have hdlen : data.len.val = data.length := by scalar_tac
          by_cases hdl0 : data.length = 0
          · have hnc : ¬ (startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length)) := by
              rw [hdl0, Nat.add_zero]; unfold ceilDiv8; omega
            have hnc2 : ¬ (startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val) := by
              have : endU.val = startU.val := by omega
              rw [this]; omega
            simp only [hnc, ↓reduceIte] at this; simp only [hnc2, ↓reduceIte]; simpa only [hmark.data_max_eq, hends.data_max_eq] using this
          · simpa [hmark.data_max_eq, hends.data_max_eq, hend_eq, hdlen, show startU.val < startU.val + data.length by omega] using this
        have hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]? := by
          simpa [hmark.data_max_eq, hends.data_max_eq] using hbs3_ot0
        have hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
            (f.more = false → r_new.last = some f.finish) :=
          v4_fragment_new_fragments c e4 e6 g4 g6 link p h startU hstart_eq data haligned
            endU hend_eq s hfit_dm atIdx r0 hslot_post.data_max ss0 hvl0 q_base hg_start hg_finish hg_more
            hg_ecn ss1 hG0.total_last hG0.fragments_ok hm0_iff
        have hreach_new : newReach.val = r_new.reach := by
          rw [hnr_val, hG0.reach_eq, ← hg_finish]; unfold Reassembly.reach; simp only [r_new, reach_append_singleton]
        have hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n := by
          intro n hn
          cases hgm : g.more with
          | true => simp only [r_new, hgm, ↓reduceIte] at hn; obtain ⟨f, hf, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn; exact ⟨f, List.mem_append_left _ hf, hfm, hff⟩
          | false => simp only [r_new, hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn; exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩
        have hblks_new : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
              ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish := by
          intro b hb; rw [hbs3_bk b hb]
          by_cases hhit : startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val
          · simp only [hhit.1, hhit.2.1, hhit.2.2, and_self, ↓reduceIte, true_iff]
            exact ⟨g, List.mem_append_right _ List.mem_cons_self, by rw [hg_start, hg_finish]; exact hhit.1,
              by rw [hg_start]; exact hhit.2.1, by rw [hg_finish]; exact hhit.2.2⟩
          · simp only [hhit, ↓reduceIte, hG0.blocks_marked b hb]
            constructor
            · rintro ⟨f, hf, h1, h2, h3⟩; exact ⟨f, List.mem_append_left _ hf, h1, h2, h3⟩
            · rintro ⟨f, hf, h1, h2, h3⟩
              simp only [r_new, List.mem_append, List.mem_singleton] at hf
              rcases hf with hmo | rfl
              · exact ⟨f, hmo, h1, h2, h3⟩
              · rw [hg_start] at h1 h2; rw [hg_finish] at h1 h3; exact absurd ⟨h1, h2, h3⟩ hhit
        have hdat_new : ∀ pos, (∃ f ∈ r_new.fragments, f.start ≤ pos ∧ pos < f.finish) →
            ∃ f ∈ r_new.fragments, ∃ u : U8,
              bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? = some u ∧
              f.byteAt pos = some (UInt8.ofBitVec u.bv) := by
          rintro pos ⟨f0, hf0, hlo0, hhi0⟩
          have hpos_lt : pos < r0.data_max.val := by have := (hfrags_new f0 hf0).2.2.1; omega
          rw [hbs3_dt pos hpos_lt]
          by_cases hin : writes = true ∧ startU.val ≤ pos ∧ pos < endU.val
          · simp only [hin]
            have hidx_d : pos - startU.val < data.val.length := by
              have hdlen : data.len.val = data.val.length := by scalar_tac
              omega
            refine ⟨g, List.mem_append_right _ List.mem_cons_self, data.val[pos - startU.val]'hidx_d,
              List.getElem?_eq_getElem hidx_d, ?_⟩
            unfold Fragment.byteAt
            simp only [hg_start, hin.2.1, ↓reduceIte, hg_bytes, wire, List.getElem?_map, List.getElem?_eq_getElem hidx_d, Option.map_some]
          · simp only [hin, ↓reduceIte]
            have hex_old : ∃ f ∈ q_base.fragments, f.start ≤ pos ∧ pos < f.finish := by
              simp only [r_new, List.mem_append, List.mem_singleton] at hf0
              rcases hf0 with hmo | rfl
              · exact ⟨f0, hmo, hlo0, hhi0⟩
              · rw [hg_start] at hlo0; rw [hg_finish] at hhi0; exact hkept (Bool.eq_false_iff.mpr (fun hw => hin ⟨hw, hlo0, hhi0⟩)) pos hlo0 hhi0
            obtain ⟨f', hf', u, hu, hfb⟩ := hG0.data_held pos hex_old
            exact ⟨f', List.mem_append_left _ hf', u, hu, hfb⟩
        have hplaced_run : v4.fragment mem s_o now link p = placedCont r3 := by
          have hrp := hplace.run; rw [hp_in] at hrp; rw [hafter_mark, hrp, bind_ok]; dsimp only; rw [bind_ok]; rfl
        by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
        · obtain ⟨hstart0, hhd0_u⟩ := hfirst0
          have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
          have hqbase_znone : q_base.zero = none := hG0.head_zero_iff.mp (by rw [hhd0_u]; rfl)
          have hrnew_z : r_new.zero = some (zero4of (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) := by
            simp only [r_new, hqbase_znone, z0, zeroIf4, hg_start0, ↓reduceIte]
          have hmf_t : h.more_fragments = true := by
            by_contra hmf_f; apply hnwh
            exact ⟨by rw [← hmf]; exact Bool.eq_false_iff.mpr hmf_f,
              by rw [← hfo]; have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega⟩
          obtain ⟨r5, ss5, bs4, hkeep⟩ := v4_fragment_keep_zero_spec mem c e4 e6 g4 g6 link p h hwf allowed haddr
            hhl htl hhl_tl hmf hfo hpr hsrc_nb hdst_nb data hdata_len hdata_w key hks_v hkd_v rfl rfl k hkey_eq
            r_new hrnew_z g (by rw [hg_ecn, htos]; rfl) (List.mem_append_right _ List.mem_cons_self)
            (by have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; rw [hfo]; omega)
            hmf_t atIdx r0 r3 ss0 bs0 ss3 bs3 hrinv0.wf.dataMaxAligned hvl0 hgath0 hkey0 hhd0_u hwf3
            (by rw [hcnt3, hmark.count_eq, hends.count_eq]; exact hat_lt0)
            (hcnt3.trans (hmark.count_eq.trans hends.count_eq)) (hdm3.trans (hmark.data_max_eq.trans hends.data_max_eq))
            (hearl3.trans (hmark.earliest_eq.trans hends.earliest_eq)) (hhold3.trans (hmark.holding_eq.trans hends.holding_eq))
            hsl3.slots_ref hsl3.memory_ref hss3_len hbs3l newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp)
            hss3_set hbs3_ot htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix
            q_base
            (by
              have hm : SlotMatches mCfg r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0) (keyOf key) q_base := by
                simpa only [hkey0] using hmatch0
              exact { hm with
                gathering := fun hg => { hm.gathering hg with
                  zero_kept := fun z hz => by rw [hqbase_znone] at hz; cases hz } })
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> rfl)
          have hmatch5_m : ∀ (h5 : atIdx.val < ss5.val.length),
              SlotMatches mCfg r0.data_max.val bs4 atIdx.val (ss5.val[atIdx.val]'h5) k r_new := fun h5 =>
            slotMatches_weaken_cfg (fun d hd => hweak_r d hd) (hkeep.slot_matches h5)
          have hrinv5 : ReasmInv mem mCfg r5 (qrRest ++ [(k, r_new)]) :=
            reasm_inv_update_at mCfg atIdx r0 r5 qr0 qrRest key k r_new ss0 ss5 bs0 bs4 hat_lt0 hrinv0
              hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hmem_rest_iff hrest_ne hqr1_pw
              hkeep.wf hkeep.count hkeep.data_max hkeep.earliest hkeep.slots_ref hkeep.memory_ref
              hkeep.slots_len hkeep.memory_len (hkeep.others_kept hkeep.slots_len)
              (fun h5 => ⟨(hkeep.slot h5).1, (hkeep.slot h5).2.1, (hkeep.slot h5).2.2, hmatch5_m h5⟩) hkeep.other_bytes
          obtain ⟨a', s', hfin_run, hfin_lim, hfin_now, hfin_out⟩ := v4_frag_finish_configured hinv hto_m
            eff hexp.now_le heff_lt key rfl k r_new atIdx r5 (by rw [hkeep.count]; exact hat_lt0)
            (hkeep.count.trans hslot_post.count) (hkeep.data_max.trans hslot_post.data_max)
            (hkeep.holding.trans hslot_post.holding) qrRest hrest_sub hrinv5 (fun ssc bsc hssc hbsc => by
              rw [hkeep.slots_ref, Result.ok.injEq] at hssc; subst hssc
              rw [hkeep.memory_ref, Result.ok.injEq] at hbsc; subst hbsc
              have hsl5 := hkeep.slots_len
              have h5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hsl5; omega
              exact ⟨h5, (hkeep.slot h5).1, (hkeep.slot h5).2.2, by rw [hkeep.data_max]; exact hmatch5_m h5⟩)
          have hrun : v4.fragment mem s_o now link p = ok (a', s') := by
            rw [hplaced_run]; dsimp only [placedCont]; simp only [hstart0, ↓reduceIte]
            exact hkeep.run a' s' (fun rx => do
              let b3 ← reasm.Reassembly.complete mem rx atIdx
              if b3 then v4.reassembled mem { s with host := host_eff, reasm := rx } eff atIdx
              else ok (.Done, { s with host := host_eff, reasm := rx })) hfin_run
          refine ⟨a', s', hrun, ?_, hfin_lim.trans hexp.limit_last, by rw [hfin_now]; exact heff_ge, ?_⟩
          · rcases hfin_out with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
          · rcases hfin_out with ⟨rfl, q', hs4', he6', hhd', hinv'⟩ | ⟨rfl, hhd⟩
            · exact Or.inl ⟨rfl, q', hs4'.trans hexp.sent4, he6'.trans hexp.errors6, hhd', hinv'⟩
            · exact Or.inr ⟨rfl, { q with reasm := qrRest ++ [(k, r_new)], held := some k },
                hexp.sent4, hexp.errors6, hhd⟩
        · -- `startU ≠ 0#usize ∨ ss0[atIdx].head ≠ 0#usize`: header slot untouched!
          have hmatch3 : ∀ (h3 : atIdx.val < ss3.val.length),
              SlotMatches mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new := by
            intro h3
            have h3eq : ss3.val[atIdx.val]'h3 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
              simp only [hss3_set, List.getElem_set_self]
            have hzr_eq : r_new.zero = q_base.zero := by
              by_cases hs0 : startU = 0#usize
              · have hne0 : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
                have hsome : q_base.zero ≠ none := fun hn => hne0 (UScalar.eq_of_val_eq (hG0.head_zero_iff.mpr hn))
                cases hqz : q_base.zero with | none => exact absurd hqz hsome | some _ => simp [r_new, hqz]
              · have hgn0 : g.start ≠ 0 := by rw [hg_start]; intro h0; exact hs0 (UScalar.eq_of_val_eq h0)
                cases hqz : q_base.zero with | none => simp [r_new, hqz, z0, zeroIf4, hgn0] | some _ => simp [r_new, hqz]
            have hsame_hd : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
                slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
              have h60 : (ss0.val[atIdx.val]'hvl0).head.val ≤ 128 := by
                have := (hsl0.slot_wf atIdx.val hat_lt0).headBound (by rw [hgath0]; intro hc; cases hc); omega
              have hblen0 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
                have hfit := hsl0.memory_fit; simp only [Slice.length] at hfit
                have hsb : (atIdx.val + 1) * slotBytesNat r0.data_max.val ≤ bs0.val.length :=
                  Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hfit
                rw [Nat.add_mul, Nat.one_mul] at hsb
                have hceil : ceilDiv8 r0.data_max.val = r0.data_max.val / 8 := by unfold ceilDiv8; have := hrinv0.wf.dataMaxAligned; omega
                unfold slotBytesNat at hsb; unfold slotBase slotBytesNat; omega
              have hbs3l' : bs3.val.length = bs0.val.length := by simpa [Slice.length] using hbs3l
              unfold slotHeadBytes List.slice
              refine List.ext_getElem (by simp only [List.length_take, List.length_drop, hbs3l']) fun j hj1 hj2 => ?_
              have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by
                rw [List.length_take, List.length_drop] at hj1; omega
              have hpos_le : slotBase r0.data_max.val atIdx.val ≤
                  slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j := by omega
              have hpos_lt : slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j <
                  slotBase r0.data_max.val atIdx.val + 128 := by omega
              have hget := hbs3_hd _ hpos_le hpos_lt
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at hget
              simp only [List.getElem_take, List.getElem_drop, hget]
            have hgath3 : (ss3.val[atIdx.val]'h3).phase = .Gathering →
                SlotGathering (destined4 mCfg) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) r_new := fun _ => {
                total_last := by rw [h3eq]; exact htot1,
                reach_eq := by rw [h3eq]; exact hreach_new,
                fragments_ok := hfrags_new,
                blocks_marked := hblks_new,
                data_held := hdat_new,
                ecn_eq := by rw [h3eq]; exact hecn'_fold,
                ecn_no_mix := by rw [h3eq]; exact hecn'_nmix,
                head_zero_iff := by rw [h3eq, hzr_eq]; exact hG0.head_zero_iff,
                zero_kept := fun z hz => by
                  rw [hzr_eq] at hz; rw [h3eq]; dsimp only
                  have hzk := hG0.zero_kept z hz
                  have hv40 : (ss0.val[atIdx.val]'hvl0).key.version = .V4 := by rw [hkey0]
                  refine ⟨hzk.1, hzk.2.1, hzk.2.2.1, ?_⟩
                  have h4 := hzk.2.2.2; rw [hv40] at h4 ⊢
                  refine ⟨by rw [hsame_hd]; exact h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1,
                    h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1,
                    h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.1,
                    h4.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
                  simp only [r_new, List.map_append]; exact List.mem_append_left _ h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                zero_source_route := fun hv4' z hz => by
                  rw [hzr_eq] at hz; rw [h3eq] at hv4'; exact hG0.zero_source_route hv4' z hz }
            rw [h3eq] at hgath3 ⊢
            exact { hmatch0 with
              keyEq := hkey_eq.symm.trans hmatch0.keyEq
              gathering := hgath3
              lastWitness := fun _ => hlw_new }
          have hrinv3 : ReasmInv mem mCfg r3 (qrRest ++ [(k, r_new)]) :=
            reasm_inv_update_at mCfg atIdx r0 r3 qr0 qrRest key k r_new ss0 ss3 bs0 bs3 hat_lt0 hrinv0
              hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hmem_rest_iff hrest_ne hqr1_pw
              hwf3 (hcnt3.trans (hmark.count_eq.trans hends.count_eq)) (hdm3.trans (hmark.data_max_eq.trans hends.data_max_eq))
              (hearl3.trans (hmark.earliest_eq.trans hends.earliest_eq)) hsl3.slots_ref hsl3.memory_ref
              hss3_len hbs3l (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
              (fun h3 => ⟨by simp [hss3_set, hgath0], by simp [hss3_set], by simp [hss3_set, hkey0], hmatch3 h3⟩) hbs3_ot
          obtain ⟨a', s', hfin_run, hfin_lim, hfin_now, hfin_out⟩ := v4_frag_finish_configured hinv hto_m
            eff hexp.now_le heff_lt key rfl k r_new atIdx r3 (by rw [hcnt3, hmark.count_eq, hends.count_eq]; exact hat_lt0)
            (hcnt3.trans (hmark.count_eq.trans (hends.count_eq.trans hslot_post.count)))
            (hdm3.trans (hmark.data_max_eq.trans (hends.data_max_eq.trans hslot_post.data_max)))
            (hhold3.trans (hmark.holding_eq.trans (hends.holding_eq.trans hslot_post.holding)))
            qrRest hrest_sub hrinv3 (fun ssc bsc hssc hbsc => by
              rw [hsl3.slots_ref, Result.ok.injEq] at hssc; subst hssc
              rw [hsl3.memory_ref, Result.ok.injEq] at hbsc; subst hbsc
              have h3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
              exact ⟨h3, by simp [hss3_set, hgath0], by simp [hss3_set, hkey0],
                by rw [hdm3, hmark.data_max_eq, hends.data_max_eq]; exact hmatch3 h3⟩)
          have hrun : v4.fragment mem s_o now link p = ok (a', s') := by
            rw [hplaced_run]; dsimp only [placedCont]
            by_cases hs0 : startU = 0#usize
            · simp only [hs0, ↓reduceIte, hsl3.slots_ref, bind_ok]
              have h3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
              obtain ⟨s1, hs1_op, hs1_eq⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using h3))
              rw [hs1_op, bind_ok]
              have hhd_ne : s1.head ≠ 0#usize := by
                rw [hs1_eq]; simp only [hss3_set, List.getElem_set_self]
                exact fun hh => hfirst0 ⟨hs0, hh⟩
              simp only [hhd_ne, ↓reduceIte]; exact hfin_run
            · simp only [hs0, ↓reduceIte]; exact hfin_run
          refine ⟨a', s', hrun, ?_, hfin_lim.trans hexp.limit_last, by rw [hfin_now]; exact heff_ge, ?_⟩
          · rcases hfin_out with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
          · rcases hfin_out with ⟨rfl, q', hs4', he6', hhd', hinv'⟩ | ⟨rfl, hhd⟩
            · exact Or.inl ⟨rfl, q', hs4'.trans hexp.sent4, he6'.trans hexp.errors6, hhd', hinv'⟩
            · exact Or.inr ⟨rfl, { q with reasm := qrRest ++ [(k, r_new)], held := some k },
                hexp.sent4, hexp.errors6, hhd⟩


end V4FragmentAndArriveConfigured

#print axioms v4_fragment_configured

end StackGlue.Poll
