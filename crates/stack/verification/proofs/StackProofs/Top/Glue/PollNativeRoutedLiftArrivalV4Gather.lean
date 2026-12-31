import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Top.PlacesTaken
import IpLayer.Top.Fragment.Empty4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherExpire
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHelpers
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollReassemblyDrop

/-! The native IPv4 fragment call on the routed native IP invariant, with
arbitrary static routes, default router, broadcast ties and Redirect state. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerFrontFitting
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Postcondition of `v4.fragment` on `IpNativeRoutedInv` across all `68..65535`
device MTUs, with the silent ends of reassemblies past their deadline (`pre`)
and the exact body refinement by the host that judged the fragment. A reassembly that opens takes
the reassembly timeout set now as its deadline. -/
structure V4FragmentRoutedPost
    (c₀ c cM : Config) (e4 e4M : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (st : IpEvolvedState)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState im) : Prop where
  run : v4.fragment (ipMem im) s now link p = ok (a, s')
  not_refused : match (generalizing := false) a with | .Refused _ => False | _ => True
  limit_last : NoSweep6 st.q (Host.key4 (wire p.val)) t → s'.host.limit.last = s.host.limit.last
  after_pre : ∃ s1 q0 pre,
    RoutedFragmentEnds c₀ (FragDrop4 (hostOf cM e4M e6 g4 g6) st.q (wire p.val) ∧ a = .Done ∧ s' = s)
      (Host.key4 (wire p.val)) t s st s1 q0 pre ∧
    AccountedRun c₀ st pre { st with q := q0 } ∧
    RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) pre { st with q := q0 } (IpLayerId4.hostIds s1.host) ∧
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s1 q0 ∧
    ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm ∧
    q0.sent4 = st.q.sent4 ∧ q0.aged = st.q.aged ∧ q0.paths = st.q.paths ∧
    redirOf s1.host = redirOf s.host ∧
    V4FragBodyRouted c₀ c cM e4 e4M e6 r4 r6 g4 g6 s1 s' q0 t link p a

/-- Native `v4.fragment` directly on `IpNativeRoutedInv` across all `68..65535`
device MTUs with arbitrary live static routes `r4`/`r6`, preserving retained
legacy IPv4 reassemblies and owed frames while emitting exact
`IpEvolvedStep` / `Whole.Step` witnesses. -/
theorem v4_fragment_routed
    {c₀ c cM : Config} {e4 e4M : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hAny : st.anyIp = c.any_ip) (hA4 : st.addrs4 = e4)
    (hR4Eq : st.tried4 = r4) (hR6Eq : st.tried6 = r6)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths) (idKey : c.ipv4_id_key = c₀.ipv4_id_key)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hot : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostOf cM e4M e6 g4 g6) (wire p.val) (castOf link))
    (hcM : cM.reassembly_timeout_ms = c.reassembly_timeout_ms)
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
    ∃ a s', V4FragmentRoutedPost c₀ c cM e4 e4M e6 r4 r6 g4 g6 s st now t link p a s' := by
  let mem := ipMem im
  let q := st.q
  have allowed := taken_source_route_allowed hot
  have hstep_drop_frag : ∀ (q' : Whole.State),
      FragDrop4 (hostOf cM e4M e6 g4 g6) q' (wire p.val) →
      Whole.Step (hostOf cM e4M e6 g4 g6) ipChoices q' (.recv4 (wire p.val) (castOf link) .none) q' :=
    fun q' hd =>
      ⟨Or.inl ⟨allowed,
        ⟨fun hc => hnwh hc.left.right.left, fun hc => hnwh (acceptedAcquiring4_whole hc.left)⟩,
        fun hc => hnwh hc.right.right.left, fun _ => hd⟩, rfl⟩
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
  have hpiece_finish : (piece4 (wire p.val)).finish = startU.val + data.length := by
    have h1 : (piece4 (wire p.val)).start = startU.val := hstart_eq.symm
    have h2 : (piece4 (wire p.val)).bytes = wire data.val := hdata_w.symm
    unfold Fragment.finish; rw [h1, h2, wire_length]
  obtain ⟨bmul, hbmul_op, hbmul_iff⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have hbmul_eq : bmul = true ↔ data.length % 8 = 0 :=
    Iff.of_eq (by simpa only [Slice.len_val, show (8#usize : Usize).val = 8 from rfl] using hbmul_iff)
  have hdrop0 : v4.fragment mem s now link p = ok (.Done, s) →
      FragDrop4 (hostOf cM e4M e6 g4 g6) q (wire p.val) →
      ∃ a s', V4FragmentRoutedPost c₀ c cM e4 e4M e6 r4 r6 g4 g6 s st now t link p a s' :=
    fun hrun hfd => ⟨.Done, s, {
      run := hrun, not_refused := trivial, limit_last := fun _ => rfl
      after_pre := ⟨s, q, [], .inl ⟨⟨hfd, rfl, rfl⟩, rfl, rfl, rfl⟩, .nil rfl, .nil, hinv, hinv6, rfl, rfl, rfl, rfl,
        Or.inl ⟨rfl, rfl, hstep_drop_frag q hfd⟩⟩ }⟩
  by_cases hbad_align : (h.more_fragments && (¬ bmul)) = true
  · refine hdrop0 (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]; simp only [hbad_align, ↓reduceIte]) (Or.inl ?_)
    intro hal
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad_align
    apply hbad_align.2
    have h1 : (payload4 (wire p.val)).length % 8 = 0 := hal (hmf.symm.trans hbad_align.1)
    exact hbmul_eq.mpr (by rw [← hdata_w, wire_length] at h1; exact h1)
  have hbad_align_f : (h.more_fragments && (¬ bmul)) = false := Bool.eq_false_iff.mpr hbad_align
  have haligned : Aligned (piece4 (wire p.val)) := by
    intro hmf_t
    have h1 : h.more_fragments = true := hmf.trans hmf_t
    rw [h1, Bool.true_and, decide_eq_false_iff_not, not_not] at hbad_align_f
    show (payload4 (wire p.val)).length % 8 = 0; rw [← hdata_w, wire_length]; exact hbmul_eq.mp hbad_align_f
  by_cases hgt_dm : Slice.len data > s.reasm.data_max
  · refine hdrop0 (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]) (Or.inr (Or.inl ?_))
    unfold BeyondReassemblyData4; rw [hinv.reassemblyData4, hpiece_finish]
    have : s.reasm.data_max.val < data.length := by scalar_tac
    omega
  have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
    have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac); omega
  obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
  by_cases hgt_rem : startU > remU
  · refine hdrop0 (by
      unfold v4.fragment; rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm, hrem_op, bind_ok, hgt_rem]) (Or.inr (Or.inl ?_))
    unfold BeyondReassemblyData4; rw [hinv.reassemblyData4, hpiece_finish]
    have : remU.val < startU.val := by scalar_tac
    rw [hrem_val, Slice.len_val] at this; omega
  have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
    have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac); rw [hrem_val, Slice.len_val] at this; omega
  let eff : U64 := if now > s.host.now then now else s.host.now
  have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by dsimp only [eff]; split_ifs <;> rfl
  have heff_val : eff.val = t := by dsimp only [eff]; rw [ht]; split_ifs with hgt <;> scalar_tac
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val, ht]; omega
  have heff_lt : eff.val < U64.max := by rw [heff_val]; exact ht_lt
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
  rename' s => s_o, q => q_o, hinv => hinv_o, hinv6 => hinv6_o
  obtain ⟨s, q, pre, hexp⟩ := expire_key4_routed
    (hinv_o.at_ hinv6_o hunf hHost hAny hA4 hR4Eq hR6Eq hns clean6 idKey) hinv_o hcanon rfl heff_ge heff_lt
  have hinvT := hexp.inv
  have hinv6 := hexp.v6_entries
  have hns_s : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths := by
    rw [hexp.redir_eq, hexp.paths_eq]; exact hns
  have hpre_ok : RoutedKeyEnds c₀ (Host.key4 (wire p.val)) t s_o st s q pre := by
    have ends := hexp.ends
    rwa [heff_val, hkey_eq] at ends
  have hto_k : timeout (hostOf cM e4M e6 g4 g6) (Host.key4 (wire p.val)) = s.host.config.reassembly_timeout_ms.val := by
    rw [hinvT.cfgEq]; unfold timeout hostOf RfcFormIpReading.ipHostOf Host.key4
    have hto_pos : 0 < c.reassembly_timeout_ms.val := hinvT.cfgOk.reassembly_timeout_pos
    dsimp only; rw [hcM]; omega
  have core : ∃ a s', v4.fragment mem s_o now link p = ok (a, s') ∧
        (match (generalizing := false) a with | .Refused _ => False | _ => True) ∧
        s'.host.limit.last = s.host.limit.last ∧
        V4FragBodyRouted c₀ c cM e4 e4M e6 r4 r6 g4 g6 s s' q t link p a := by
    have hinv := hinvT
    have fin : ∀ a s', v4.fragment mem s_o now link p = ok (a, s') →
        (match (generalizing := false) a with | .Refused _ => False | _ => True) →
        s'.host.limit.last = s.host.limit.last →
        V4FragBodyRouted c₀ c cM e4 e4M e6 r4 r6 g4 g6 s s' q t link p a →
        ∃ a' s'', v4.fragment mem s_o now link p = ok (a', s'') ∧
          (match (generalizing := false) a' with | .Refused _ => False | _ => True) ∧
          s''.host.limit.last = s.host.limit.last ∧
          V4FragBodyRouted c₀ c cM e4 e4M e6 r4 r6 g4 g6 s s'' q t link p a' :=
      fun a s' hrun hnr hlim hbody => ⟨a, s', hrun, hnr, hlim, hbody⟩
    obtain ⟨rCfg, hR⟩ := hinv.reasm
    let mCfg := mergeReasmCfg rCfg (hostOf cM e4M e6 g4 g6)
    have hweak_r := destined4_mergeReasmCfg_right rCfg (hostOf cM e4M e6 g4 g6)
    have hrinv_s : ReasmInv mem mCfg s.reasm q.reasm := reasmInv_weaken_cfg (destined4_mergeReasmCfg_left rCfg _) hR
    have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hexp.data_max]; exact hfit_dm_o
    have hdm_pos : 0 < s.reasm.data_max.val := by
      have := hinv.toEvolvedV6Only.data_max_ge_556; dsimp only at this; omega
    -- A fragment with no data ends the reassembly of its key, and without one changes nothing.
    by_cases hno_data : data.length = 0
    · have hbytes : (piece4 (wire p.val)).bytes = [] :=
        List.eq_nil_of_length_eq_zero ((congrArg List.length hdata_w.symm).trans ((wire_length _).trans hno_data))
      rcases v4_fragment_no_data hot ⟨hwf, hclean, haddr, hnwh⟩ hbytes (hstart_eq.ge.trans (by omega)) heff_ok rfl
        hcanon hkey_eq hexp.run hrinv_s hinv.heldNone hexp.ends.unexpired with
        ⟨run, dropped⟩ | ⟨r, run, ended, table, count, dataMax, holding⟩
      · exact fin .Done s run trivial rfl (.inl ⟨rfl, rfl, dropped⟩)
      · rw [heff_val] at ended
        have kept : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ Host.key4 (wire p.val))), e ∈ q.reasm :=
          fun _ held => (List.mem_filter.mp held).1
        exact fin .Done _ run trivial rfl (.inr (.inr (.inr ⟨rfl, heff_val, _, ended,
          (hinv.with_now hexp.now_le heff_lt).with_reasm_eq r _ table count dataMax holding
            (fun _ _ held => hinv.sound _ _ (kept _ held)) (fun _ _ _ _ _ held => hinv.v4Live _ _ _ _ _ (kept _ held))
            ((IpLayerQueue.taken_fewer (hR.pairwise.filter _) kept).trans hinv.waits),
          fun _ _ held => hinv6 _ _ (kept _ held), rfl, rfl, rfl, rfl, rfl⟩)))
    have hempty : core.slice.Slice.is_empty data = ok false := by
      simp only [core.slice.Slice.is_empty, hno_data, decide_false]
    have hdata_ne : (piece4 (wire p.val)).bytes ≠ [] := fun none_ =>
      hno_data ((wire_length data.val).symm.trans ((congrArg List.length hdata_w).trans (congrArg List.length none_)))
    obtain ⟨none_, asked, unplaced⟩ := unplaced_spec hrinv_s hinv.holdNone hinv.routed.messages hinv.ringFrozen
      hinv.slotsFrozen hcanon
    rw [hkey_eq] at unplaced
    cases none_ with
    | true =>
      refine fin .Done s ?_ trivial rfl (.inl ⟨rfl, rfl, hstep_drop_frag _ (.inr (.inr (.inl (unplaced.mp rfl))))⟩)
      unfold v4.fragment
      rw [hot, bind_ok]; simp only [lift, bind_ok]
      rw [hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
      simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm, hrem_op, bind_ok, hgt_rem]
      rw [heff_ok, bind_ok, hend_op, bind_ok, show Ip.expire_key mem s_o key eff = ok s from hexp.run, bind_ok, hempty, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [asked, bind_ok]; rfl
    | false =>
    have placed : ¬ Whole.Unplaced q (Host.key4 (wire p.val)) := fun full => Bool.false_ne_true (unplaced.mpr full)
    obtain ⟨atIdx, r0, hslot_post⟩ := v4_slot_for_spec mem mCfg s.reasm q.reasm key eff
      s.host.config.reassembly_timeout_ms hrinv_s hcanon hinv.holdNone hdm_pos
      (by rw [hinv.cfgEq]; exact hinv.timeoutHalf)
    by_cases hat_eq : atIdx = r0.count
    · obtain ⟨_, q_ab, hq_mem, hq_ab⟩ := hslot_post.no_slot (by rw [hat_eq, hslot_post.count])
      rw [hkey_eq] at hq_mem
      exact absurd (hinv.v4Live _ _ _ _ q_ab hq_mem) (by rw [hq_ab]; decide)
    · have hat_lt : atIdx.val < s.reasm.count.val := by
        have : atIdx.val ≠ s.reasm.count.val := fun e => hat_eq (UScalar.eq_of_val_eq (by rw [hslot_post.count]; exact e))
        have := hslot_post.idx_le; omega
      have hat_lt0 : atIdx.val < r0.count.val := by rw [hslot_post.count]; exact hat_lt
      obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hslot_post.slot hat_lt
      obtain ⟨ss0, bs0, hsl0⟩ := hrinv0.wf.memSlices
      obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hsl0.slots_ref hsl0.memory_ref
      let k := Host.key4 (wire p.val)
      let g := piece4 (wire p.val)
      let z0 := zeroIf4 (hostOf cM e4M e6 g4 g6) (wire p.val) (castOf link) g
      let qrRest := qr0.filter (fun e => decide (e.1 ≠ k))
      have hg_start : g.start = startU.val := hstart_eq.symm
      have hg_bytes : g.bytes = wire data.val := hdata_w.symm
      have hg_finish : g.finish = endU.val := by unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length]; exact hend_eq.symm
      have hg_more : g.more = h.more_fragments := hmf.symm
      have hg_ecn : g.ecn = h.tos.val % 4 := by unfold g piece4; dsimp only; rw [htos]; rfl
      let r_new : FictionetSpec.Ip.Host.Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more then q_base.last else some g.finish,
          zero := match q_base.zero with | some z' => some z' | none => z0 }
      let qr1 := qr0.map (fun e => if e.1 = k then (k, r_new) else e)
      let q1 : Whole.State := { q with reasm := qr1 }
      have hcases : Whole.SlotTable4 (hostOf cM e4M e6 g4 g6) q k t qr0 := by
        rcases hqr0_cases with ⟨hqr_eq, qx, hmem_qx, hab_qx⟩ | ⟨habsent, hqr_eq⟩
        · exact Or.inl ⟨hqr_eq, qx, by change (Host.key4 (wire p.val), qx) ∈ q.reasm; rw [← hkey_eq]; exact hmem_qx, hab_qx⟩
        · refine Or.inr ⟨fun qx => by change (Host.key4 (wire p.val), qx) ∉ q.reasm; rw [← hkey_eq]; exact habsent qx,
            ⟨Whole.room_of_placed placed (by rw [← hkey_eq]; exact habsent), fun hfull => ?_⟩, ?_⟩
          · obtain ⟨_, before⟩ := hinv_o.reasm
            have hlate := IpLayerExpire.full_none_due before hexp.reasm_subset hrinv_s.pairwise hexp.ends.none_due habsent
              (by rw [← hexp.count, ← hinv.slotsFrozen]; exact hfull)
            rw [heff_val] at hlate; exact hlate
          · rw [hkey_eq, heff_val, ← hto_k, ← hinv.slotsFrozen] at hqr_eq; exact hqr_eq
      have places : q1.taken ≤ q1.slots := by
        refine taken_opened ?_ ?_ hinv.waits <;> rw [List.length_map]
        · rcases hcases with ⟨same, -⟩ | ⟨-, ⟨room, -⟩, opened⟩
          · exact .inl (congrArg List.length same).le
          · refine .inr ⟨room, ?_⟩
            rw [opened]; split_ifs <;> simp
        · rw [hinv.slotsFrozen, ← hslot_post.count]; exact IpLayerExpire.reasm_length_le hrinv0
      have hmem0' : (k, q_base) ∈ qr0 := by show (Host.key4 (wire p.val), q_base) ∈ qr0; rw [← hkey_eq]; exact hmem0
      obtain ⟨hkeep_eq, hstep1_un, hstep1_fin, discard_overlap, hrest_sub, hrest_ne⟩ :=
        Whole.frag4_event (cfg := hostOf cM e4M e6 g4 g6) (ch := ipChoices) (link := castOf link) rfl
          hinv.heldNone hwf hclean allowed haddr hnwh haligned hdata_ne qr0 q_base hmem0' hcases
          (fun qx hm => by
            have hfr := hexp.ends.unexpired qx (by rw [hkey_eq]; exact hm)
            rw [heff_val] at hfr; exact hfr)
      have hstep1_drop : ¬ g.PartialOverlap q_base.fragments → ∃ q1x,
          Whole.Step (hostOf cM e4M e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1x ∧
          q1x.sent4 = q.sent4 ∧ q1x.errors6 = q.errors6 ∧ q1x.paths = q.paths ∧ q1x.reasm = q1.reasm ∧
          ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) q' →
            Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm4 k) q' := fun hdisj => by
        by_cases hfin : ∃ n z', Finished r_new n z'
        · exact ⟨{ q1 with held := some k }, hstep1_fin hdisj hfin, rfl, rfl, rfl, rfl,
            fun q' hs => IpLayerRuns.step_dropReasm4_held hinv.heldNone hs⟩
        · exact ⟨q1, hstep1_un hdisj hfin, rfl, rfl, rfl, rfl, fun _ hs => hs⟩
      have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hrinv0.pairwise k
      have hmem_qr1 : (k, r_new) ∈ qr1 := List.mem_map.mpr ⟨(k, q_base), hmem0', by simp⟩
      have hqr1_other : ∀ e ∈ qr1, e ∈ q.reasm ∨ e = (k, r_new) := fun e he => Whole.mem_keep (hkeep_eq ▸ he)
      have hqr1_pw : qr1.Pairwise (fun a b => a.1 ≠ b.1) := by
        refine List.pairwise_map.mpr (hrinv0.pairwise.imp fun {a b} hne => ?_)
        split_ifs <;> simp_all
      have hqr1_filter : qr1.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
        change (qr0.map (fun e => if e.1 = k then (k, r_new) else e)).filter (fun e => decide (e.1 ≠ k)) =
          qr0.filter (fun e => decide (e.1 ≠ k))
        generalize qr0 = l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.map_cons, List.filter_cons]
          by_cases hk : hd.1 = k
          · simp only [hk, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]; exact ih
          · simp only [hk, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]; exact congrArg (hd :: ·) ih
      have hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest) := fun k0 q0 hkne => by simp [qrRest, hkne]
      have hinv6_rest : ReasmV6Inv (hostOf c e4 e6 g4 g6) qrRest := fun k0 r0 hm hk0 => hinv6 k0 r0 (hrest_sub _ hm) hk0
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
            let t_sl := as_mut_back (index_mut_back { slot with zero := i10, cast := link })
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
        unfold v4.fragment; rw [hot, bind_ok]; dsimp only
        rw [hl0, bind_ok, hstart_op, bind_ok, hdata_op, bind_ok, hbmul_op, bind_ok]
        rw [hbad_align_f, hif_f, hif_n hgt_dm, hrem_op, bind_ok, hif_n hgt_rem, heff_ok, bind_ok, hend_op, bind_ok]
        rw [hl1, bind_ok, hl2, bind_ok, hl3, bind_ok, hexp_run, bind_ok, hempty, bind_ok, hif_f, asked, bind_ok, hif_f,
          hslot_run, bind_ok]
        change (if atIdx = r0.count then _ else _) = _; rw [hif_n hat_eq]; congr 1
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
        obtain ⟨r2, hfree2, hbody2⟩ := v4_frag_past_last_routed hinv hinv6 eff t heff_val hexp.now_le heff_lt
          link p h endU atIdx r0 r1 hslot_post.count hslot_post.data_max hslot_post.holding hat_lt0
          qr0 qrRest key hrinv0 ss0 ss1 bs0 hsl0.slots_ref hsl0.memory_ref hvl0 q_base hgath0 hkey0 hkey_eq hmatch0
          hrest_sub hrest_ne hmem_rest_iff rfl hpw_rest qr1 hmem_qr1 hqr1_filter hg_finish hg_more
          hends.wf hends.count_eq hends.data_max_eq hends.holding_eq hends.memory_eq hsl1.slots_ref hss1_len
          hm1_iff (fun hm => ⟨(hm0_iff hm).1, (hm0_iff hm).2.1, fun _ => trivial⟩) hstep1_drop discard_overlap
        exact fin .Done { s with host := host_eff, reasm := r2 }
          (by rw [hfrag_prefix, hends.ok_eq, bind_ok]; dsimp only; rw [hfree2, bind_ok]; rfl) trivial rfl hbody2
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
            obtain ⟨_, _, hset⟩ := hm0_iff hm; obtain ⟨hset_val, hne_unk⟩ := hset rfl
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
        have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
          rw [hecn'_val, hsl1_eq]; dsimp only
          rw [hG0.ecn_eq, hecnU_val, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
          simp only [r_new, List.map_append, List.map_singleton, IpLayerV4.foldl_or_append_singleton, hg_ecn]
        have hss2_ne : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∃ (hl : ssx.length = ss0.length),
              (∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
                ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hl; omega)) ∧
              (∀ (h : atIdx.val < ssx.val.length),
                (ssx.val[atIdx.val]'h).key = (ss0.val[atIdx.val]'hvl0).key) := by
          intro ssx hssx; rw [hsl2.slots_ref, Result.ok.injEq] at hssx; subst hssx
          exact ⟨hss2_len.trans hss1_len, fun i hi hne => by simp only [hss2_set, hss1_set, List.getElem_set_ne (Ne.symm hne)],
            fun h => by rw [hsl2_eq]⟩
        cases b2 with
        | false =>
          obtain ⟨r3, hfree3, hinv3⟩ := reasm_free_drop_routed hinv eff hexp.now_le heff_lt
            atIdx r0 r2 qr0 qrRest key k ss0 bs0 hat_lt0 hslot_post.count hslot_post.data_max hslot_post.holding
            hrinv0 hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hrest_sub hrest_ne hmem_rest_iff hpw_rest
            hmark.wf (hmark.count_eq.trans hends.count_eq) (hmark.data_max_eq.trans hends.data_max_eq)
            (hmark.holding_eq.trans hends.holding_eq) (hmark.memory_eq.trans hends.memory_eq) hss2_ne rfl
          have hrun3 : v4.fragment mem s_o now link p = ok (.Done, { s with host := host_eff, reasm := r3 }) := by
            rw [hfrag_prefix, hends.ok_eq, bind_ok]; dsimp only
            have hl : lift (h.tos &&& 3#u8) = ok ecnU := rfl
            rw [hl, bind_ok, hmark.ok_eq, bind_ok]; dsimp only; rw [hfree3, bind_ok]; rfl
          have hmix : 0 ∈ r_new.fragments.map Fragment.ecn ∧ 3 ∈ r_new.fragments.map Fragment.ecn := by
            have h9 : ecn'.val &&& 9 = 9 := by by_contra hne; exact absurd (hb2_iff.mpr hne) (by decide)
            have ⟨hb0, hb3⟩ : ecn'.val.testBit 0 = true ∧ ecn'.val.testBit 3 = true := by
              by_contra hnot; exact (mark_ecn_bit_iff ecn'.val).mpr hnot h9
            rw [hecn'_fold, testBit_fold] at hb0 hb3
            simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hb0 hb3; exact ⟨hb0, hb3⟩
          have droppable : Droppable4 k r_new := fun _ _ _ held left =>
            StepDropReasm4Facts.step_of held ⟨_, _, _, _, rfl⟩ ⟨.conflictingEcn (fun ⟨_, _, hce, _⟩ => (hce hmix.2).1 hmix.1)⟩ left
          have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) { q with reasm := qrRest } :=
            droppable _ _ _ hmem_qr1 (by simp only [without, q1, hqr1_filter, hinv.heldNone]; simp)
          by_cases overlap : g.PartialOverlap q_base.fragments
          · exact fin .Done { s with host := host_eff, reasm := r3 } hrun3 trivial rfl
              (Or.inr (Or.inr (Or.inr ⟨rfl, heff_val, { q with reasm := qrRest }, discard_overlap overlap,
                hinv3, hinv6_rest, rfl, rfl, rfl, rfl, rfl⟩)))
          · obtain ⟨q1x, hstep1x, hs4x, he6x, hpx, hreasm, hdrop_lift⟩ := hstep1_drop overlap
            have hin : (k, r_new) ∈ q1x.reasm := by rw [hreasm]; exact hmem_qr1
            exact fin .Done { s with host := host_eff, reasm := r3 } hrun3 trivial rfl
              (Or.inr (Or.inl ⟨rfl, heff_val, q1x, hstep1x,
                Or.inr ⟨q1x, [], q1x.owed, .evolved (.normal (.dropReasm4 k)), { q with reasm := qrRest }, .inl rfl,
                  .nil (droppable.not_ringRefuses hin), {
                  step := fun st host _ _ _ _ start => by
                    refine ⟨(IpEvolvedStep.normal id _ (by intro hr; cases hr) ?_), IpEvolvedEv.noEnd4 rfl⟩
                    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ _
                    rw [host, start]; exact hdrop_lift _ hdrop_ev
                  rule := fun _ _ _ _ _ => answerRule4_normal trivial rfl
                  below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl
                  time_ok := Or.inl rfl, keepsSix := by intro hr; cases hr
                  ids := fun _ _ _ => .silent rfl ⟨heff_val.ge, rfl, rfl⟩
                  inv := hinv3
                  no_stale := fun hns' => by simpa [hpx, redirOf, host_eff] using hns'
                  routes6 := fun e he _ => by rw [hpx]; exact he
                  sent4_eq := hs4x.symm, errors6_eq := he6x.symm }, hinv6_rest, hs4x, he6x, hpx⟩⟩))
        | true =>
          have hecn'_nmix : ecn'.val &&& 9 ≠ 9 := hb2_iff.mp rfl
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
            obtain ⟨hover, same⟩ := fragment_placement_overlap hbr (hmark.data_max_eq.trans hends.data_max_eq) hend_eq
              hg_start hg_finish hfit0 hrinv0.wf.dataMaxAligned hstart8 hwithin hG0 hsl2.slots_ref hsl2.memory_ref
            obtain ⟨r4, hfree4, hinv4⟩ := reasm_free_drop_routed hinv eff hexp.now_le heff_lt
              atIdx r0 r2 qr0 qrRest key k ss0 bs0 hat_lt0 hslot_post.count hslot_post.data_max hslot_post.holding
              hrinv0 hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hrest_sub hrest_ne hmem_rest_iff hpw_rest
              hmark.wf (hmark.count_eq.trans hends.count_eq) (hmark.data_max_eq.trans hends.data_max_eq)
              (hmark.holding_eq.trans hends.holding_eq) (hmark.memory_eq.trans hends.memory_eq) hss2_ne rfl
            have hrun : v4.fragment mem s_o now link p = ok (.Done, { s with host := host_eff, reasm := r4 }) := by
              have hrp := hplace.run; rw [rejected, same] at hrp
              rw [hafter_mark, hrp, bind_ok]; dsimp only; rw [bind_ok, hfree4, bind_ok]; rfl
            exact fin .Done { s with host := host_eff, reasm := r4 } hrun trivial rfl
              (Or.inr (Or.inr (Or.inr ⟨rfl, heff_val, { q with reasm := qrRest }, discard_overlap hover,
                hinv4, hinv6_rest, rfl, rfl, rfl, rfl, rfl⟩)))
          have hp_in : placed = .In := by cases placed with | In => rfl | Overlap => exact (rejected rfl).elim
          have ⟨hwf3, hcnt3, hdm3, hhold3, hearl3⟩ :
              ReasmWf mem r3 ∧ r3.count = r2.count ∧ r3.data_max = r2.data_max ∧
                r3.holding = r2.holding ∧ r3.earliest = r2.earliest := by
            cases hplace.branch with
            | repeated => exact ⟨hmark.wf, rfl, rfl, rfl, rfl⟩
            | tried _ post => exact ⟨post.wf, post.count_eq, post.data_max_eq, post.holding_eq, post.earliest_eq⟩
          obtain ⟨ss3, bs3, hsl3⟩ := hwf3.memSlices
          obtain ⟨writes, hdisj, hkept, hss3l, hbs3l, hss3_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ :=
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
            v4_fragment_new_fragments cM e4M e6 g4 g6 link p h startU hstart_eq data haligned
              endU hend_eq s hfit_dm atIdx r0 hslot_post.data_max ss0 hvl0 q_base hg_start hg_finish hg_more
              hg_ecn ss1 hG0.total_last hG0.fragments_ok hm0_iff
          have hreach_new : newReach.val = r_new.reach := by
            rw [hnr_val, hG0.reach_eq, ← hg_finish]; unfold Reassembly.reach; simp only [r_new, IpLayerV4.reach_append_singleton]
          have hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n := by
            intro n hn
            cases hgm : g.more with
            | true => simp only [r_new, hgm, ↓reduceIte] at hn; obtain ⟨f, hf, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn; exact ⟨f, List.mem_append_left _ hf, hfm, hff⟩
            | false => simp only [r_new, hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn; exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩
          have hblks_new := piece_blocks (r := r_new) rfl hg_start hg_finish hG0.blocks_marked hbs3_bk
          have hdat_new := piece_data (r := r_new) hG0.data_held rfl hg_start hg_finish hg_bytes
            (fun f hf => (hfrags_new f hf).2.2.1) hkept hbs3_dt
          have hplaced_run : v4.fragment mem s_o now link p = placedCont r3 := by
            have hrp := hplace.run; rw [hp_in] at hrp; rw [hafter_mark, hrp, bind_ok]; dsimp only; rw [bind_ok]; rfl
          by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
          · obtain ⟨hstart0, hhd0_u⟩ := hfirst0
            have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
            have hqbase_znone : q_base.zero = none := hG0.head_zero_iff.mp (by rw [hhd0_u]; rfl)
            have hrnew_z : r_new.zero = some (zero4of (hostOf cM e4M e6 g4 g6) (wire p.val) (castOf link)) := by
              simp only [r_new, hqbase_znone, z0, zeroIf4, hg_start0, ↓reduceIte]
            have hmf_t : h.more_fragments = true := by
              by_contra hmf_f; apply hnwh
              exact ⟨by rw [← hmf]; exact Bool.eq_false_iff.mpr hmf_f,
                by rw [← hfo]; have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega⟩
            obtain ⟨r5, ss5, bs4, hkeep⟩ := v4_fragment_keep_zero_spec mem cM e4M e6 g4 g6 link p h hwf allowed haddr
              hhl htl hhl_tl hmf hfo hpr hsrc_nb hdst_nb data hdata_len hdata_w key hks_v hkd_v rfl rfl k hkey_eq
              r_new hrnew_z g (by rw [hg_ecn, htos]; rfl) (List.mem_append_right _ List.mem_cons_self)
              (by have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; rw [hfo]; omega)
              hmf_t atIdx r0 r3 ss0 bs0 ss3 bs3 hrinv0.wf.dataMaxAligned hvl0 hgath0 hkey0 hhd0_u hwf3
              (by rw [hcnt3, hmark.count_eq, hends.count_eq]; exact hat_lt0)
              (hcnt3.trans (hmark.count_eq.trans hends.count_eq)) (hdm3.trans (hmark.data_max_eq.trans hends.data_max_eq))
              (hearl3.trans (hmark.earliest_eq.trans hends.earliest_eq)) (hhold3.trans (hmark.holding_eq.trans hends.holding_eq))
              hsl3.slots_ref hsl3.memory_ref hss3_len hbs3l newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp)
              hss3_set hbs3_ot htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new
              (piece_first (hG0.headless hqbase_znone) rfl hg_start0 hg_finish hg_bytes
                (fun pos _ => hkept pos (by rw [hstart0]; exact Nat.zero_le _))) hecn'_fold hecn'_nmix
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
            have hrinv5 : ReasmInv mem mCfg r5 qr1 :=
              reasm_inv_update_at mCfg atIdx r0 r5 qr0 key k q_base r_new ss0 ss5 bs0 bs4 hat_lt0 hrinv0
                hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hmem0' hqr1_pw
                hkeep.wf hkeep.count hkeep.data_max hkeep.earliest hkeep.slots_ref hkeep.memory_ref
                hkeep.slots_len hkeep.memory_len (hkeep.others_kept hkeep.slots_len)
                (fun h5 => ⟨(hkeep.slot h5).1, (hkeep.slot h5).2.1, (hkeep.slot h5).2.2.1, (hkeep.slot h5).2.2.2, hmatch5_m h5⟩) hkeep.other_bytes
            obtain ⟨a', s', hfin_run, hfin_lim, hfin_body⟩ := v4_frag_finish_routed hinv hinv6 hns_s
              eff t heff_val hexp.now_le heff_lt link p key rfl k ⟨_, _, _, _, rfl⟩ r_new atIdx r5
              (by rw [hkeep.count]; exact hat_lt0) (hkeep.count.trans hslot_post.count)
              (hkeep.data_max.trans hslot_post.data_max) (hkeep.holding.trans hslot_post.holding)
              qr1 hmem_qr1 hqr1_other places hrinv5 (fun ssc bsc hssc hbsc => by
                rw [hkeep.slots_ref, Result.ok.injEq] at hssc; subst hssc
                rw [hkeep.memory_ref, Result.ok.injEq] at hbsc; subst hbsc
                have hsl5 := hkeep.slots_len
                have h5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hsl5; omega
                exact ⟨h5, (hkeep.slot h5).1, (hkeep.slot h5).2.2.1, by rw [hkeep.data_max]; exact hmatch5_m h5⟩)
              (hstep1_un hdisj) (hstep1_fin hdisj)
            have hrun : v4.fragment mem s_o now link p = ok (a', s') := by
              rw [hplaced_run]; dsimp only [placedCont]; simp only [hstart0, ↓reduceIte]
              exact hkeep.run a' s' (fun rx => do
                let b3 ← reasm.Reassembly.complete mem rx atIdx
                if b3 then v4.reassembled mem { s with host := host_eff, reasm := rx } eff atIdx
                else ok (.Done, { s with host := host_eff, reasm := rx })) hfin_run
            refine fin a' s' hrun ?_ hfin_lim hfin_body
            rcases hfin_body with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
          · have hmatch3 : ∀ (h3 : atIdx.val < ss3.val.length),
                SlotMatches mCfg r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'h3) k r_new := fun h3 => by
              dsimp only [k]; rw [← hkey_eq]
              exact v4_frag_nonfirst_slotMatches hrinv0.wf.dataMaxAligned hat_lt0 hsl0 hvl0 hgath0 hkey0 rfl
                hmatch0 hG0 hg_start hfirst0 hbs3l hss3_set hbs3_hd r_new rfl htot1 hreach_new
                hfrags_new hblks_new hdat_new hecn'_fold hecn'_nmix hlw_new h3
            have hrinv3 : ReasmInv mem mCfg r3 qr1 :=
              reasm_inv_update_at mCfg atIdx r0 r3 qr0 key k q_base r_new ss0 ss3 bs0 bs3 hat_lt0 hrinv0
                hsl0.slots_ref hsl0.memory_ref hvl0 hgath0 hkey0 hkey_eq hmem0' hqr1_pw
                hwf3 (hcnt3.trans (hmark.count_eq.trans hends.count_eq)) (hdm3.trans (hmark.data_max_eq.trans hends.data_max_eq))
                (hearl3.trans (hmark.earliest_eq.trans hends.earliest_eq)) hsl3.slots_ref hsl3.memory_ref
                hss3_len hbs3l (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
                (fun h3 => ⟨by simp [hss3_set, hgath0], by simp [hss3_set], by simp [hss3_set, hkey0],
                  by simp [hss3_set], hmatch3 h3⟩) hbs3_ot
            obtain ⟨a', s', hfin_run, hfin_lim, hfin_body⟩ := v4_frag_finish_routed hinv hinv6 hns_s
              eff t heff_val hexp.now_le heff_lt link p key rfl k ⟨_, _, _, _, rfl⟩ r_new atIdx r3
              (by rw [hcnt3, hmark.count_eq, hends.count_eq]; exact hat_lt0)
              (hcnt3.trans (hmark.count_eq.trans (hends.count_eq.trans hslot_post.count)))
              (hdm3.trans (hmark.data_max_eq.trans (hends.data_max_eq.trans hslot_post.data_max)))
              (hhold3.trans (hmark.holding_eq.trans (hends.holding_eq.trans hslot_post.holding)))
              qr1 hmem_qr1 hqr1_other places hrinv3 (fun ssc bsc hssc hbsc => by
                rw [hsl3.slots_ref, Result.ok.injEq] at hssc; subst hssc
                rw [hsl3.memory_ref, Result.ok.injEq] at hbsc; subst hbsc
                have h3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
                exact ⟨h3, by simp [hss3_set, hgath0], by simp [hss3_set, hkey0],
                  by rw [hdm3, hmark.data_max_eq, hends.data_max_eq]; exact hmatch3 h3⟩)
              (hstep1_un hdisj) (hstep1_fin hdisj)
            have hrun : v4.fragment mem s_o now link p = ok (a', s') := by
              rw [hplaced_run]; dsimp only [placedCont]
              by_cases hs0 : startU = 0#usize
              · simp only [hs0, ↓reduceIte, hsl3.slots_ref, bind_ok]
                have h3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
                obtain ⟨s1, hs1_op, hs1_eq⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using h3))
                rw [hs1_op, bind_ok]
                have hhd_ne : s1.head ≠ 0#usize := by
                  rw [hs1_eq]; simp only [hss3_set, List.getElem_set_self]; exact fun hh => hfirst0 ⟨hs0, hh⟩
                simp only [hhd_ne, ↓reduceIte]; exact hfin_run
              · simp only [hs0, ↓reduceIte]; exact hfin_run
            refine fin a' s' hrun ?_ hfin_lim hfin_body
            rcases hfin_body with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial
  obtain ⟨a, s', hrun, hnr, hlim, hbody⟩ := core
  exact ⟨a, s', {
    run := hrun, not_refused := hnr
    limit_last := fun no => hlim.trans (hexp.limit_last (by rw [heff_val, hkey_eq]; exact no))
    after_pre := ⟨s, q, pre, .inr hpre_ok, hexp.explained, hexp.ids, hinvT, hinv6, hexp.sent4, hexp.aged_eq, hexp.paths_eq, hexp.redir_eq, hbody⟩ }⟩


end StackGlue.Poll
