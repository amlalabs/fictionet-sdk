import IpLayer.Lemmas.V4.Arrive.V4FragmentKeepZero
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.SpecFields.StepReasm4

/-! # IP layer proofs: V4 Arrive

This file: `step_bind`, `v4_fragment_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- The state `s1`, `q0` the events `pre` (an expired reassembly of the fragment's key) leave
before the IPv4 fragment `p` arrives, and what its arrival then does, ending in `a` and `s'`. -/
structure V4FragmentAfterPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  arrival_pre : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  sent4 : q0.sent4 = q.sent4
  errors6 : q0.errors6 = q.errors6
  limit_last : s1.host.limit.last = s.host.limit.last
  body : FragBody mem c e4 e6 g4 g6 t link p s1 q0 a s'

/-- What `v4.fragment` does with the IPv4 fragment `p`: its run to the arrival `a` and state `s'`,
and the events before it and what it refines. -/
structure V4FragmentPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.fragment mem s now link p = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  after_pre : ∃ s1 q0 pre, V4FragmentAfterPre mem c e4 e6 g4 g6 s q t link p a s' s1 q0 pre

/-- A run of `v4.fragment` from `s_o` to the arrival `a` and state `s'`, keeping the limit's last
time of `s`, and what it does from `s`, `q` (`FragBody`). -/
private structure FragmentRun4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.fragment mem s_o now link p = ok (a, s')
  limit_last : s'.host.limit.last = s.host.limit.last
  body : FragBody mem c e4 e6 g4 g6 t link p s q a s'

/-- Full specification of `v4.fragment` on an addressed IPv4 fragment (`¬ Whole4`). A fragment that cannot be
kept is dropped before anything else happens. Otherwise `Ip::expire_key` first ends the reassembly of the
fragment's key when its deadline has come (`ArrivalPre`: that is one silent `expireReasm4`), and the rest is
`FragBody` from the state that remains. -/
theorem v4_fragment_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hot : v4.taken p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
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
    ∃ a s', V4FragmentPost mem c e4 e6 g4 g6 s q now t link p a s' := by
  have hstep_drop_frag : ∀ q' : Whole.State,
      FragDrop4 (hostOf c e4 e6 g4 g6) q' (wire p.val) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.recv4 (wire p.val) (castOf link) .none) q' :=
    fun q' hd =>
      ⟨⟨fun hc => hnwh hc.1.2.1, fun hc => hnwh (acceptedAcquiring4_whole hc.1)⟩,
        fun hc => hnwh hc.2.2.1, fun _ => hd, rfl⟩
  have hlen_p : (wire p.val).length = p.length := wire_length p.val
  have hhl_tl : h.header_len.val ≤ h.total_len.val := by rw [hhl, htl]; exact hwf.fields.header_le_total
  have htl_le : h.total_len.val ≤ p.length := by rw [htl, ← hlen_p]; exact hwf.fields.total_le_len
  have hfo_lt : h.fragment_offset.val < 8192 := by
    rw [hfo]; unfold v4FragmentOffset; exact Nat.mod_lt _ (by decide)
  have h65536_max : (65536 : Nat) ≤ Usize.max := by clear * -; scalar_tac
  let foU : Usize := UScalar.cast .Usize h.fragment_offset
  have hfoU_val : foU.val = h.fragment_offset.val :=
    U16.cast_Usize_val_eq h.fragment_offset
  obtain ⟨startU, hstart_op, hstart_val⟩ := ok_of_spec
    (UScalar.mul_spec (x := foU) (y := 8#usize) (by
      rw [UScalar.max_USize_eq, show (8#usize : Usize).val = 8 from rfl]; omega))
  have hstart_eq : startU.val = 8 * v4FragmentOffset (wire p.val) := by
    rw [hstart_val, hfoU_val, hfo]; change _ * 8 = _; omega
  obtain ⟨data, hdata_op, hdata_val, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := h.header_len, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice h.header_len.val h.total_len.val ∧
        sl.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨sl, h1, h2⟩; exact ⟨h1, h2⟩)
  have hdata_w : wire data.val = payload4 (wire p.val) := by
    rw [hdata_val, hhl, htl]; unfold payload4 slice v4HeaderLen; simp [List.slice, wire_take, wire_drop]
  have hpiece_finish : (piece4 (wire p.val)).finish = startU.val + data.length := by
    have h1 : (piece4 (wire p.val)).start = startU.val := hstart_eq.symm
    have h2 : (piece4 (wire p.val)).bytes = wire data.val := hdata_w.symm
    unfold Fragment.finish; rw [h1, h2, wire_length]
  have hlim4 : limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 := hinv.frozen.2.2
  obtain ⟨bmul, hbmul_op, hbmul_iff⟩ := ok_of_spec
    (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have hbmul_eq : bmul = true ↔ data.length % 8 = 0 :=
    Iff.of_eq (by simpa only [Slice.len_val, show (8#usize : Usize).val = 8 from rfl] using hbmul_iff)
  by_cases hbad_align : (h.more_fragments && (¬ bmul)) = true
  · have hrun : v4.fragment mem s now link p = ok (.Done, s) := by
      unfold v4.fragment
      refine step_bind hot ?_; simp only [lift, bind_ok]
      refine step_bind hstart_op ?_; refine step_bind hdata_op ?_
      refine step_bind hbmul_op ?_; simp only [hbad_align, ↓reduceIte]
    have hna : ¬ Aligned (piece4 (wire p.val)) := by
      intro hal
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad_align
      obtain ⟨hmt, hnb⟩ := hbad_align
      apply hnb
      have h1 : v4MF (wire p.val) = true := hmf.symm.trans hmt
      have := hal h1
      exact hbmul_eq.mpr (by
        have h2 : (payload4 (wire p.val)).length % 8 = 0 := this
        rw [← hdata_w, wire_length] at h2; exact h2)
    exact ⟨.Done, s, {
      run := hrun,
      limit_last := rfl,
      after_pre := ⟨s, q, [], {
        arrival_pre := Or.inl ⟨rfl, rfl, rfl⟩,
        inv := hinv,
        sent4 := rfl,
        errors6 := rfl,
        limit_last := rfl,
        body := Or.inl ⟨rfl, rfl, hstep_drop_frag q (Or.inl hna)⟩ }⟩ }⟩
  have hbad_align_f : (h.more_fragments && (¬ bmul)) = false := Bool.eq_false_iff.mpr hbad_align
  have haligned : Aligned (piece4 (wire p.val)) := by
    intro hmf_t
    have h1 : h.more_fragments = true := hmf.trans hmf_t
    rw [h1, Bool.true_and, decide_eq_false_iff_not, not_not] at hbad_align_f
    have := hbmul_eq.mp hbad_align_f
    show (payload4 (wire p.val)).length % 8 = 0
    rw [← hdata_w, wire_length]; exact this
  by_cases hgt_dm : Slice.len data > s.reasm.data_max
  · have hrun : v4.fragment mem s now link p = ok (.Done, s) := by
      unfold v4.fragment
      refine step_bind hot ?_; simp only [lift, bind_ok]
      refine step_bind hstart_op ?_; refine step_bind hdata_op ?_
      refine step_bind hbmul_op ?_; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
    have hfd : limit4 (hostOf c e4 e6 g4 g6) < 20 + (piece4 (wire p.val)).finish := by
      have : s.reasm.data_max.val < data.length := by
        have := hgt_dm; scalar_tac
      rw [hpiece_finish]; omega
    exact ⟨.Done, s, {
      run := hrun,
      limit_last := rfl,
      after_pre := ⟨s, q, [], {
        arrival_pre := Or.inl ⟨rfl, rfl, rfl⟩,
        inv := hinv,
        sent4 := rfl,
        errors6 := rfl,
        limit_last := rfl,
        body := Or.inl ⟨rfl, rfl, hstep_drop_frag q (Or.inr (Or.inl hfd))⟩ }⟩ }⟩
  have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
    have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac)
    omega
  obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
  by_cases hgt_rem : startU > remU
  · have hrun : v4.fragment mem s now link p = ok (.Done, s) := by
      unfold v4.fragment
      refine step_bind hot ?_; simp only [lift, bind_ok]
      refine step_bind hstart_op ?_; refine step_bind hdata_op ?_
      refine step_bind hbmul_op ?_; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
      refine step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
    have hfd : limit4 (hostOf c e4 e6 g4 g6) < 20 + (piece4 (wire p.val)).finish := by
      have : remU.val < startU.val := by have := hgt_rem; scalar_tac
      rw [hrem_val, Slice.len_val] at this
      rw [hpiece_finish]; omega
    exact ⟨.Done, s, {
      run := hrun,
      limit_last := rfl,
      after_pre := ⟨s, q, [], {
        arrival_pre := Or.inl ⟨rfl, rfl, rfl⟩,
        inv := hinv,
        sent4 := rfl,
        errors6 := rfl,
        limit_last := rfl,
        body := Or.inl ⟨rfl, rfl, hstep_drop_frag q (Or.inr (Or.inl hfd))⟩ }⟩ }⟩
  have hfit_dm_o : startU.val + data.length ≤ s.reasm.data_max.val := by
    have : ¬ (remU.val < startU.val) := fun hc => hgt_rem (by scalar_tac)
    rw [hrem_val, Slice.len_val] at this; omega
  let eff : U64 := if now > s.host.now then now else s.host.now
  have heff_ok : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_val : eff.val = t := by
    rw [ht]; dsimp only [eff]; split_ifs with hgt <;> scalar_tac
  have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val, ht]; exact Nat.le_max_right _ _
  have heff_lt : eff.val < U64.max := by rw [heff_val]; exact ht_lt
  have hdm_b := hinv.reasm.wf.dataMaxBound
  obtain ⟨endU, hend_op, hend_val⟩ := ok_of_spec
    (UScalar.add_spec (x := startU) (y := Slice.len data) (by rw [UScalar.max_USize_eq]; show startU.val + data.length ≤ _; omega))
  have hend_eq : endU.val = startU.val + data.length := hend_val
  let key : reasm.Key :=
    { source := core.convert.num.FromU128U32.from h.source,
      destination := core.convert.num.FromU128U32.from h.destination,
      id := core.convert.num.FromU32U16.from h.identification,
      version := .V4, protocol := h.protocol }
  have hks_v : key.source.val = h.source.val := by
    show (core.convert.num.FromU128U32.from h.source).val = _
    unfold core.convert.num.FromU128U32.from
    simp only [UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := u32_lt h.source; exact lt_of_lt_of_le this (by decide))
  have hkd_v : key.destination.val = h.destination.val := by
    show (core.convert.num.FromU128U32.from h.destination).val = _
    unfold core.convert.num.FromU128U32.from
    simp only [UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := u32_lt h.destination; exact lt_of_lt_of_le this (by decide))
  have hki_v : key.id.val = h.identification.val := by
    show (core.convert.num.FromU32U16.from h.identification).val = _
    unfold core.convert.num.FromU32U16.from
    simp only [UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := u16_lt h.identification; exact lt_of_lt_of_le this (by decide))
  have hcanon : KeyCanonical key := ⟨by rw [hks_v]; exact u32_lt _, by rw [hkd_v]; exact u32_lt _, by rw [hki_v]; exact u16_lt _⟩
  have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
    have h4 : (source4 (wire p.val)).length = 4 := by
      have := hwf.1; unfold source4 slice; rw [List.length_take, List.length_drop]; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
      rw [hsrc]; unfold source4 v4Src be32; rw [beNat_slice4]; rfl
    rw [hbe, Nat.mod_eq_of_lt (u32_lt _)]
  have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
    have h4 : (destination4 (wire p.val)).length = 4 := by
      have := hwf.1; unfold destination4 slice; rw [List.length_take, List.length_drop]; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32; rw [beNat_slice4]; rfl
    rw [hbe, Nat.mod_eq_of_lt (u32_lt _)]
  have hkey_eq : keyOf key = Host.key4 (wire p.val) := by
    unfold keyOf Host.key4; dsimp only [key]
    rw [hks_v, hkd_v, hki_v, ← hsrc_nb, ← hdst_nb, hpr, hid]
  have hto_eq_o : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = s.host.config.reassembly_timeout_ms.val := by
    rw [hkey_eq, hinv.cfgEq]; unfold timeout hostOf RfcFormIpReading.ipHostOf Host.key4
    have := hinv.cfgOk.reassembly_timeout_pos; dsimp only; omega
  -- `Ip::expire_key` ends the reassembly of this key when its deadline has come; from here on `s`, `q` are
  -- the state that remains.
  rename' s => s_o, q => q_o, hinv => hinv_o
  obtain ⟨s, q, pre, hexp_post⟩ :=
    expire_key4_spec mem c e4 e6 g4 g6 s_o q_o hinv_o hunf key hcanon rfl eff heff_ge heff_lt
  have hexp_op := hexp_post.run
  have hpre := hexp_post.arrival_pre
  have hinv := hexp_post.inv
  have hcntx := hexp_post.count
  have hdmx := hexp_post.data_max
  have hholdx := hexp_post.holding
  have hcfgx := hexp_post.config
  have hnowx := hexp_post.now_le
  have hlimx := hexp_post.limit_last
  have hs4x := hexp_post.sent4
  have he6x := hexp_post.errors6
  have hkey_fresh := hexp_post.unexpired
  rw [heff_val] at hpre
  have heff_ge : s.host.now.val ≤ eff.val := hnowx
  have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.count_pos
  have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hdmx]; exact hfit_dm_o
  have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = s.host.config.reassembly_timeout_ms.val := by
    rw [hcfgx]; exact hto_eq_o
  have hdm_pos : 0 < s.reasm.data_max.val := by
    have h1 := hinv.frozen.2.2
    have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := hostOf_limit4_ge hinv.cfgOk
    omega
  have fin : (∃ a s', FragmentRun4 mem c e4 e6 g4 g6 t link p s_o now s q a s') →
      ∃ a s', V4FragmentPost mem c e4 e6 g4 g6 s_o q_o now t link p a s' :=
    fun ⟨a, s', hfr⟩ => ⟨a, s', {
      run := hfr.run, limit_last := hfr.limit_last.trans hlimx,
      after_pre := ⟨s, q, pre, {
        arrival_pre := hpre, inv := hinv, sent4 := hs4x, errors6 := he6x, limit_last := hlimx,
        body := hfr.body }⟩ }⟩
  obtain ⟨atIdx, r0, hslot_post⟩ :=
    v4_slot_for_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key eff s.host.config.reassembly_timeout_ms
      hinv.reasm hcanon hinv.holdNone hdm_pos hto_eq
  have hslot_for := hslot_post.run
  have hat_le := hslot_post.idx_le
  have hcnt0 := hslot_post.count
  have hdm0 := hslot_post.data_max
  have hhold0 := hslot_post.holding
  have hfull0 := hslot_post.no_slot
  have hopen0 := hslot_post.slot
  by_cases hat_eq : atIdx = r0.count
  · obtain ⟨hr0_eq, hfull_case⟩ := hfull0 (by rw [hat_eq, hcnt0])
    have hrun : v4.fragment mem s_o now link p = ok (.Done, s) := by
      unfold v4.fragment
      refine step_bind hot ?_; simp only [lift, bind_ok]
      refine step_bind hstart_op ?_; refine step_bind hdata_op ?_
      refine step_bind hbmul_op ?_; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
      refine step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
      refine step_bind heff_ok ?_; refine step_bind hend_op ?_
      refine step_bind hexp_op ?_
      refine step_bind hslot_for ?_
      change (if atIdx = r0.count then _ else _) = _
      simp only [hat_eq, ↓reduceIte, hr0_eq]
    have hfd : FragDrop4 (hostOf c e4 e6 g4 g6) q (wire p.val) := by
      right; right
      rcases hfull_case with ⟨q_ab, hq_mem, hq_ab⟩ | ⟨habsent, hle⟩
      · exfalso
        rw [hkey_eq] at hq_mem
        exact absurd (hinv.v4Live _ _ _ _ q_ab hq_mem) (by rw [hq_ab]; decide)
      · refine ⟨fun r hr => habsent r (by rw [hkey_eq]; exact hr), ?_⟩
        rw [hinv.frozen.1]; exact hle
    exact fin ⟨.Done, s, {
      run := hrun
      limit_last := rfl
      body := Or.inl ⟨rfl, rfl, hstep_drop_frag q hfd⟩ }⟩
  · -- Active gathering slot `atIdx < r0.count`!
    have hat_lt : atIdx.val < s.reasm.count.val := by
      have : atIdx.val ≠ s.reasm.count.val := fun e => hat_eq (UScalar.eq_of_val_eq (by rw [hcnt0]; exact e))
      omega
    have hat_lt0 : atIdx.val < r0.count.val := by rw [hcnt0]; exact hat_lt
    obtain ⟨qr0, hrinv0, hqr0_cases, hslot0⟩ := hopen0 hat_lt
    obtain ⟨ss0, bs0, hsl0⟩ := hrinv0.wf.memSlices
    have hss0 := hsl0.slots_ref
    have hbs0 := hsl0.memory_ref
    have hcnt0_le := hsl0.count_le
    have hblen0 := hsl0.memory_fit
    have hheld0 := hsl0.held_iff
    have huniq0 := hsl0.keys_distinct
    obtain ⟨hvl0, q_base, hgath0, hkey0, hmem0, hmatch0⟩ := hslot0 ss0 bs0 hss0 hbs0
    let k := Host.key4 (wire p.val)
    let g := piece4 (wire p.val)
    let z0 := zeroIf4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) g
    let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
    have hg_start : g.start = startU.val := hstart_eq.symm
    have hg_bytes : g.bytes = wire data.val := hdata_w.symm
    have hg_finish : g.finish = endU.val := by
      unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, hend_eq]
    have hg_more : g.more = h.more_fragments := hmf.symm
    have hg_ecn : g.ecn = h.tos.val % 4 := by
      unfold g piece4; dsimp only; rw [htos]; rfl
    -- Build `q1` and `Whole.Step.frag4`!
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_new)] }
    have hstep1_r :
        ((∀ r0, (k, r0) ∉ q.reasm) ∧
          r_new = { first := t, fragments := [g], last := if g.more then none else some g.finish,
                    zero := z0, abandoned := false }) ∨
        ∃ r0, (k, r0) ∈ q.reasm ∧ t < r0.first + timeout (hostOf c e4 e6 g4 g6) k ∧
          r_new = { r0 with fragments := r0.fragments ++ [g],
                            last := if g.more then r0.last else some g.finish,
                            zero := match r0.zero with | some z' => some z' | none => z0 } := by
      rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
      · have hm0' : (k, q_base) ∈ q.reasm := by rwa [hkey_eq] at hmem0
        have hme' : (k, q_ex) ∈ q.reasm := by rwa [hkey_eq] at hmem_ex
        have hq_eq : q_base = q_ex := pairwise_unique_val hinv.reasm.pairwise hm0' hme'
        subst hq_eq
        refine Or.inr ⟨q_base, hm0', ?_, rfl⟩
        have hfr := hkey_fresh q_base (by rw [hkey_eq]; exact hm0')
        rw [hkey_eq, heff_val] at hfr; exact hfr
      · have hq_eq : q_base = { first := eff.val, fragments := [], last := none, zero := none, abandoned := false } := by
          rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
          rcases hmem0 with hm | hpair
          · exact absurd hm (hnot_in q_base)
          · exact (Prod.mk.inj hpair).2
        subst hq_eq
        exact Or.inl ⟨fun r_x hm => hnot_in r_x (by rwa [hkey_eq]), by simp [r_new, g, z0, heff_val]⟩
    have hstep1 : (¬ ∃ n z', Finished r_new n z') →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1 :=
      fun hunf_new => StepFrag4Facts.step (r' := r_new) {
        held_none := hinv.heldNone
        well_formed := hwf
        clean := hclean
        addressed := haddr
        not_whole := hnwh
        aligned := haligned
        entry := hstep1_r
        next_state := Or.inl ⟨hunf_new, rfl⟩ }
    have hstep1_held : (∃ n z', Finished r_new n z') →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) { q1 with held := some k } :=
      fun hfin => StepFrag4Facts.step (r' := r_new) {
        held_none := hinv.heldNone
        well_formed := hwf
        clean := hclean
        addressed := haddr
        not_whole := hnwh
        aligned := haligned
        entry := hstep1_r
        next_state := Or.inr ⟨hfin, rfl⟩ }
    -- The two events that drop the slot may follow either form of `frag4`: from `q1`, or from the held state.
    have hstep1_drop : ∃ q1x, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1x ∧
        ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) q' →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm4 k) q' := by
      by_cases hfin : ∃ n z', Finished r_new n z'
      · exact ⟨{ q1 with held := some k }, hstep1_held hfin, fun q' hs => IpLayerRuns.step_dropReasm4_held hinv.heldNone hs⟩
      · exact ⟨q1, hstep1 hfin, fun _ hs => hs⟩
    have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
    have hnot_in_rest : ∀ qx, (k, qx) ∉ qrRest := by
      intro qx hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
    have hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_append_fresh hpw_rest k r_new hnot_in_rest
    have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
      simp only [q1, List.filter_append, List.filter_cons, List.filter_nil, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp hx).2)]
    have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := ⟨_, _, _, _, rfl⟩
    -- Notice every active slot `i ≠ atIdx` in `r0` matches `qrRest`!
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
      intro heq
      have hh := (hheld0 atIdx.val hat_lt0).mpr heq.symm
      rw [hgath0] at hh; cases hh
    -- Helper: freeing `atIdx` from any `r_x` (with unchanged `slots` at `i ≠ atIdx`, unchanged `memory` at `i ≠ atIdx`) produces `IpInv` for `{ q with reasm := qrRest }`!
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
    have hinv_free_drop : ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb),
        ReasmWf mem r_x → r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
        r_x.memory = r0.memory →
        (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) →
        ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
          IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r_f } { q with reasm := qrRest } := by
      intro r_x hwfx hcntx hdmx hholdx hmemx hssx_eq
      obtain ⟨ssx, bsx, hslx⟩ := hwfx.memSlices
      have hssx := hslx.slots_ref
      have hbsx := hslx.memory_ref
      have hcntx_le := hslx.count_le
      have hblenx := hslx.memory_fit
      have hswfsx := hslx.slot_wf
      have hheldx := hslx.held_iff
      have huniqx := hslx.keys_distinct
      have hbsx_eq : bsx = bs0 := by rw [hmemx, hbs0, Result.ok.injEq] at hbsx; exact hbsx.symm
      subst bsx
      obtain ⟨hssx_len, hssx_ne⟩ := hssx_eq ssx hssx
      have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ss1 ∧
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_x.memory = ok bs1 ∧
          ∃ (hcnt1 : r_x.count.val ≤ ss1.length),
            r_x.count.val * slotBytesNat r_x.data_max.val ≤ bs1.length ∧
            (∀ (i : Nat) (hi : i < r_x.count.val),
              SlotWf r_x.data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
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
        refine ⟨ssx, bs0, hssx, hbsx, hcntx_le, hblenx, hswfsx, fun i hi _ => hheldx i hi, huniqx, ?_, ?_⟩
        · intro i hi hilen hne hact
          have hi0 : i < r0.count.val := by rw [← hcntx]; exact hi
          have hilen0 : i < ss0.val.length := by simp only [Slice.length] at hssx_len; omega
          rw [hssx_ne i hilen hne] at hact ⊢
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr0 i hi0 hilen0 hact
          have hkne : keyOf (ss0.val[i]'hilen0).key ≠ k := by
            intro heq
            have hk_eq := keyOf_inj hmt0.keyCanon hcanon (heq.trans hkey_eq.symm)
            exact huniq0 i atIdx.val hi0 hat_lt0 hne hact (by rw [hgath0]; rfl) (hk_eq.trans hkey0.symm)
          exact ⟨q0, (hmem_rest_iff _ _ hkne).mp hm0, by rw [hdmx]; exact hmt0⟩
        · intro k0 q0 hm0
          have hkne : k0 ≠ k := (List.mem_filter.mp hm0).2 |> of_decide_eq_true
          obtain ⟨i, hi, hilen0, hact, hmt0⟩ := hqr_act0 k0 q0 ((hmem_rest_iff k0 q0 hkne).mpr hm0)
          have hne : i ≠ atIdx.val := by
            intro heq; subst heq; exact hkne (hmt0.keyEq.trans (by rw [hkey0, hkey_eq]))
          have hilenx : i < ssx.val.length := by simp only [Slice.length] at hssx_len; omega
          refine ⟨i, by rw [hcntx]; exact hi, hilenx, hne, by rw [hssx_ne i hilenx hne]; exact hact,
            by rw [hssx_ne i hilenx hne, hdmx]; exact hmt0⟩
      obtain ⟨r_f, hfree_post⟩ :=
        reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) r_x qrRest atIdx hwfx.laws hwfx.dataMaxBound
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
          defaults := hinv_eff.defaults,
          frozen := hinv_eff.frozen_of rfl rfl (hcf.trans (hcntx.trans hcnt0)) rfl (hdf.trans (hdmx.trans hdm0)),
          sound := fun k0 r0 hm0 => hinv_eff.sound k0 r0 (List.mem_filter.mp hm0).1,
          v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1, pmtu := hinv_eff.pmtu,
          pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4 }⟩
    -- Prefix reduction of `v4.fragment` up to `ends`:
    have hfrag_prefix : v4.fragment mem s_o now link p = (do
        let (b1, r1) ← reasm.Reassembly.ends mem r0 atIdx endU h.more_fragments
        if b1 then
          let i9 ← lift (h.tos &&& 3#u8)
          let (b2, r2) ← reasm.Reassembly.mark_ecn mem r1 atIdx i9
          if b2 then
            let (_, r3) ← reasm.Reassembly.place mem r2 atIdx startU data reasm.Overlaps.Allowed
            if startU = 0#usize then
              let s_sl ← mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots
              let s1 ← Slice.index_usize s_sl atIdx
              if s1.head = 0#usize then
                let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
                  { «end» := h.header_len }
                let r4 ← reasm.Reassembly.keep_headers mem r3 atIdx s2
                let (s3, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r4.slots
                let (slot, index_mut_back) ← Slice.index_mut_usize s3 atIdx
                let i10 := Slice.len data
                let i11 := Slice.len data
                let qlen ← if i11 < 8#usize then ok (Slice.len data) else ok 8#usize
                let (s4, index_mut_back1) ← core.array.Array.index_mut
                  (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
                  slot.zero_quote { «end» := qlen }
                let s5 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
                  data { «end» := qlen }
                let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
                let a := index_mut_back1 s6
                let s7 := index_mut_back { slot with zero := i10, cast := link, zero_quote := a }
                let t_sl := as_mut_back s7
                let b3 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
                if b3 then v4.reassembled mem { host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                else ok (.Done, { host := host_eff, reasm := { r4 with slots := t_sl } })
              else
                let b3 ← reasm.Reassembly.complete mem r3 atIdx
                if b3 then v4.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
                else ok (.Done, { host := host_eff, reasm := r3 })
            else
              let b3 ← reasm.Reassembly.complete mem r3 atIdx
              if b3 then v4.reassembled mem { host := host_eff, reasm := r3 } eff atIdx
              else ok (.Done, { host := host_eff, reasm := r3 })
          else
            let r3 ← reasm.Reassembly.free mem r2 atIdx
            ok (.Done, { host := host_eff, reasm := r3 })
        else
          let r2 ← reasm.Reassembly.free mem r1 atIdx
          ok (.Done, { host := host_eff, reasm := r2 })) := by
      unfold v4.fragment
      refine step_bind hot ?_; simp only [lift, bind_ok]
      refine step_bind hstart_op ?_; refine step_bind hdata_op ?_
      refine step_bind hbmul_op ?_; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
      refine step_bind hrem_op ?_; simp only [hgt_rem, ↓reduceIte]
      refine step_bind heff_ok ?_; refine step_bind hend_op ?_
      refine step_bind hexp_op ?_
      refine step_bind hslot_for ?_
      change (if atIdx = r0.count then _ else _) = _
      simp only [hat_eq, ↓reduceIte]; rfl
    -- Step 1: `ends`
    have hgath_fn0 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
        ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = .Gathering := by
      intro ss hss h0; rw [hss0, Result.ok.injEq] at hss; subst hss; exact hgath0
    obtain ⟨b1, r1, hends_post⟩ :=
      reasm_ends_spec mem r0 atIdx endU h.more_fragments hrinv0.wf hat_lt0 (by rw [hdm0, hend_eq]; exact hfit_dm) hgath_fn0
    have hends := hends_post.ok_eq
    have hwf1 := hends_post.wf
    have hcnt1 := hends_post.count_eq
    have hdm1 := hends_post.data_max_eq
    have hhold1 := hends_post.holding_eq
    have hearl1 := hends_post.earliest_eq
    have hmem1 := hends_post.memory_eq
    have hss1_rel := hends_post.slots_after
    obtain ⟨ss1, bs1, hsl1⟩ := hwf1.memSlices
    have hss1 := hsl1.slots_ref
    have hbs1 := hsl1.memory_ref
    have hbs1_eq : bs1 = bs0 := by rw [hmem1, hbs0, Result.ok.injEq] at hbs1; exact hbs1.symm
    subst bs1
    obtain ⟨hss1_len, hss1_at⟩ := hss1_rel ss0 ss1 hss0 hss1
    obtain ⟨hm1_iff, hm0_iff⟩ := hss1_at hvl0
    have hG0 := hmatch0.gathering hgath0
    have htot0 := hG0.total_last
    have hreach0 := hG0.reach_eq
    have hfrags0 := hG0.fragments_ok
    have hblks0 := hG0.blocks_marked
    have hdat0 := hG0.data_held
    have hecn0 := hG0.ecn_eq
    have hhd0_0 := hG0.head_zero_iff
    have hzero0 := hG0.zero_kept
    cases b1 with
    | false =>
      have hss1_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
            ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
        intro ssx hssx; rw [hss1, Result.ok.injEq] at hssx; subst hssx
        have hv : ss1.val = ss0.val := by
          cases hm : h.more_fragments with
          | true => exact (hm1_iff hm).2
          | false => exact (hm0_iff hm).2.1 rfl
        exact ⟨hss1_len, fun i hi _ => by simp only [hv]⟩
      obtain ⟨r2, hfree2, hinv2⟩ := hinv_free_drop r1 hwf1 hcnt1 hdm1 hhold1 hmem1 hss1_eq_all
      have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) { q with reasm := qrRest } := by
        refine StepDropReasm4Facts.step_of (r := r_new) (mem := List.mem_append_right _ List.mem_cons_self)
          (key_v4 := hk_v4) (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp) ?_
        cases hm : h.more_fragments with
        | true =>
          have hcond := (hm1_iff hm).1
          simp only [Bool.false_eq_true, false_iff, not_or, not_le] at hcond
          obtain ⟨htne, hlt_end⟩ := hcond
          have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
            rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩
            · exact absurd hu htne
            · exact hl
          refine ⟨.beyondLast { fragment := g, last := (ss0.val[atIdx.val]'hvl0).total.val, fragment_mem := List.mem_append_right _ List.mem_cons_self, recorded_last := ?_, beyond_last := by rw [hg_finish]; exact hlt_end }⟩
          simp only [r_new, hg_more, hm, ↓reduceIte, hlast_eq]
        | false =>
          have hcond := (hm0_iff hm).1
          simp only [Bool.false_eq_true, false_iff] at hcond
          by_cases hreach_lt : endU.val < (ss0.val[atIdx.val]'hvl0).reach.val
          · rw [hreach0] at hreach_lt
            unfold Reassembly.reach at hreach_lt
            obtain ⟨f_old, hf_mem, hf_gt⟩ := reach_gt_exists q_base.fragments endU.val hreach_lt
            exact ⟨.pastLastFragment { last := g, last_mem := List.mem_append_right _ List.mem_cons_self, last_flag := by rw [hg_more]; exact hm, extra := f_old, extra_mem := List.mem_append_left _ hf_mem, beyond_last := by rw [hg_finish]; exact hf_gt }⟩
          · have hnot_tot : ¬ ((ss0.val[atIdx.val]'hvl0).total = reasm.UNKNOWN ∨ (ss0.val[atIdx.val]'hvl0).total = endU) := by
              intro hc; exact hcond ⟨hc, by omega⟩
            push Not at hnot_tot
            have hlast_eq : q_base.last = some (ss0.val[atIdx.val]'hvl0).total.val := by
              rcases htot0 with ⟨hu, _⟩ | ⟨_, hl⟩
              · exact absurd hu hnot_tot.1
              · exact hl
            obtain ⟨f_old, hf_mem, hf_m0, hf_fin⟩ := hmatch0.lastWitness hgath0 _ hlast_eq
            have hne_val : (ss0.val[atIdx.val]'hvl0).total.val ≠ endU.val :=
              fun e => hnot_tot.2 (UScalar.eq_of_val_eq e)
            by_cases hlt_t : (ss0.val[atIdx.val]'hvl0).total.val < endU.val
            · exact ⟨.pastLastFragment { last := f_old, last_mem := List.mem_append_left _ hf_mem, last_flag := hf_m0, extra := g, extra_mem := List.mem_append_right _ List.mem_cons_self, beyond_last := by rw [hf_fin, hg_finish]; exact hlt_t }⟩
            · exact ⟨.pastLastFragment { last := g, last_mem := List.mem_append_right _ List.mem_cons_self, last_flag := by rw [hg_more]; exact hm, extra := f_old, extra_mem := List.mem_append_left _ hf_mem, beyond_last := by rw [hg_finish, hf_fin]; omega }⟩
      have hrun : v4.fragment mem s_o now link p = ok (.Done, { host := host_eff, reasm := r2 }) := by
        rw [hfrag_prefix]; refine step_bind hends ?_; change (if false = true then _ else _) = _
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact step_bind hfree2 rfl
      obtain ⟨q1x, hstep1x, hdrop_lift⟩ := hstep1_drop
      exact fin ⟨.Done, { host := host_eff, reasm := r2 }, {
        run := hrun
        limit_last := rfl
        body := Or.inr (Or.inl ⟨rfl, heff_val, q1x, {
          step := hstep1x
          after := Or.inr ⟨.dropReasm4 k, { q with reasm := qrRest }, {
            step := hdrop_lift _ hdrop_ev
            below_nil := rfl
            above_nil := rfl
            up_nil := rfl
            down_nil := rfl
            time_ok := Or.inl rfl
            inv := hinv2
            sent4_eq := rfl
            errors6_eq := rfl }⟩ }⟩) }⟩
    | true =>
      -- `ends` succeeded! Establish slot 1 properties:
      have hss1_val_set : ∃ newTot : Usize,
          ss1.val = ss0.val.set atIdx.val { ss0.val[atIdx.val]'hvl0 with total := newTot } ∧
          ((newTot = reasm.UNKNOWN ∧ r_new.last = none) ∨ (newTot ≠ reasm.UNKNOWN ∧ r_new.last = some newTot.val)) ∧
          (newTot = reasm.UNKNOWN ∨ endU.val ≤ newTot.val) := by
        cases hm : h.more_fragments with
        | true =>
          obtain ⟨hcond, hsame⟩ := hm1_iff hm
          have hc := hcond.mp rfl
          refine ⟨(ss0.val[atIdx.val]'hvl0).total, by rw [hsame, List.set_getElem_self], ?_, hc⟩
          simp only [r_new, hg_more, hm, ↓reduceIte]; exact htot0
        | false =>
          obtain ⟨_, _, hset⟩ := hm0_iff hm
          obtain ⟨hset_val, hne_unk⟩ := hset rfl
          refine ⟨endU, hset_val, Or.inr ⟨hne_unk, by simp only [r_new, hg_more, hm, Bool.false_eq_true, ↓reduceIte, hg_finish]⟩,
            Or.inr (le_refl _)⟩
      obtain ⟨newTot, hss1_set, htot1, hend_le_tot1⟩ := hss1_val_set
      have hvl1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hss1_len; omega
      have hsl1_eq : ss1.val[atIdx.val]'hvl1 = { ss0.val[atIdx.val]'hvl0 with total := newTot } := by
        simp only [hss1_set, List.getElem_set_self]
      -- Step 2: `mark_ecn`
      let ecnU : U8 := h.tos &&& 3#u8
      have hecnU_val : ecnU.val = h.tos.val % 4 := by
        simp only [ecnU, UScalar.val_and, show (3#u8).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      obtain ⟨b2, r2, hmark_post⟩ :=
        reasm_mark_ecn_spec mem r1 atIdx ecnU hwf1 (by rw [hcnt1]; exact hat_lt0)
      have hmark := hmark_post.ok_eq
      have hwf2 := hmark_post.wf
      have hcnt2 := hmark_post.count_eq
      have hdm2 := hmark_post.data_max_eq
      have hhold2 := hmark_post.holding_eq
      have hearl2 := hmark_post.earliest_eq
      have hmem2 := hmark_post.memory_eq
      have hss2_rel := hmark_post.slots_after
      obtain ⟨ss2, bs2, hsl2⟩ := hwf2.memSlices
      have hss2 := hsl2.slots_ref
      have hbs2 := hsl2.memory_ref
      have hbs2_eq : bs2 = bs0 := by rw [hmem2, hmem1, hbs0, Result.ok.injEq] at hbs2; exact hbs2.symm
      subst bs2
      obtain ⟨hss2_len, hss2_at⟩ := hss2_rel ss1 ss2 hss1 hss2
      obtain ⟨ecn', hecn'_val, hss2_set, hb2_iff⟩ := hss2_at hvl1
      have hvl2 : atIdx.val < ss2.val.length := by simp only [Slice.length] at hss2_len; omega
      have hsl2_eq : ss2.val[atIdx.val]'hvl2 = { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn' } := by
        simp only [hss2_set, List.getElem_set_self, hsl1_eq]
      have hecn'_fold : ecn'.val = (r_new.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0 := by
        rw [hecn'_val, hsl1_eq]; dsimp only
        rw [hecn0, hecnU_val, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 4)]
        simp only [r_new, List.map_append, List.map_singleton, foldl_or_append_singleton, hg_ecn]
      cases b2 with
      | false =>
        have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∃ (hssx_len : ssx.length = ss0.length), ∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
              ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega) := by
          intro ssx hssx; rw [hss2, Result.ok.injEq] at hssx; subst hssx
          refine ⟨hss2_len.trans hss1_len, fun i hi hne => ?_⟩
          simp only [hss2_set, hss1_set, List.getElem_set_ne (Ne.symm hne)]
        obtain ⟨r3, hfree3, hinv3⟩ := hinv_free_drop r2 hwf2 (hcnt2.trans hcnt1) (hdm2.trans hdm1)
          (hhold2.trans hhold1) (hmem2.trans hmem1) hss2_eq_all
        have hmix : 0 ∈ r_new.fragments.map Fragment.ecn ∧ 3 ∈ r_new.fragments.map Fragment.ecn := by
          have h9 : ecn'.val &&& 9 = 9 := by
            by_contra hne; exact absurd (hb2_iff.mpr hne) (by decide)
          have ⟨hb0, hb3⟩ : ecn'.val.testBit 0 = true ∧ ecn'.val.testBit 3 = true := by
            by_contra hnot; exact (mark_ecn_bit_iff ecn'.val).mpr hnot h9
          rw [hecn'_fold, testBit_fold] at hb0 hb3
          simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hb0 hb3
          exact ⟨hb0, hb3⟩
        have hno_ecn : ¬ ∃ code, ReassemblyEcn r_new.fragments code := by
          rintro ⟨code, _, hce, _⟩
          exact (hce hmix.2).1 hmix.1
        have hdrop_ev : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) { q with reasm := qrRest } :=
          StepDropReasm4Facts.step_of (r := r_new) (mem := List.mem_append_right _ List.mem_cons_self)
            (key_v4 := hk_v4) (reason := ⟨.conflictingEcn hno_ecn⟩)
            (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp)
        have hrun : v4.fragment mem s_o now link p = ok (.Done, { host := host_eff, reasm := r3 }) := by
          rw [hfrag_prefix]; refine step_bind hends ?_; change (if true = true then _ else _) = _
          simp only [↓reduceIte, lift, bind_ok]
          refine step_bind hmark ?_; change (if false = true then _ else _) = _
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_bind hfree3 rfl
        obtain ⟨q1x, hstep1x, hdrop_lift⟩ := hstep1_drop
        exact fin ⟨.Done, { host := host_eff, reasm := r3 }, {
          run := hrun
          limit_last := rfl
          body := Or.inr (Or.inl ⟨rfl, heff_val, q1x, {
            step := hstep1x
            after := Or.inr ⟨.dropReasm4 k, { q with reasm := qrRest }, {
              step := hdrop_lift _ hdrop_ev
              below_nil := rfl
              above_nil := rfl
              up_nil := rfl
              down_nil := rfl
              time_ok := Or.inl rfl
              inv := hinv3
              sent4_eq := rfl
              errors6_eq := rfl }⟩ }⟩) }⟩
      | true =>
        have hecn'_nmix : (ecn'.val &&& 9) ≠ 9 := hb2_iff.mp rfl
        -- Step 3: `place` with `Overlaps.Allowed` (ALWAYS returns `.In`!)
        have hgath2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := by
          intro ssx hssx h0; rw [hss2, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; exact hgath0
        have htot_fit2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length),
              (ssx.val[atIdx.val]'h).total = reasm.UNKNOWN ∨ startU.val + data.length ≤ (ssx.val[atIdx.val]'h).total.val := by
          intro ssx hssx h0; rw [hss2, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; dsimp only
          rw [← hend_eq]; exact hend_le_tot1
        obtain ⟨placed, r3, hplace_post⟩ :=
          reasm_place_spec mem r2 atIdx startU data .Allowed hwf2 (by rw [hcnt2, hcnt1]; exact hat_lt0)
            (by rw [hdm2, hdm1, hdm0]; exact hfit_dm) hgath2 htot_fit2
        have hplace := hplace_post.ok_eq
        have hwf3 := hplace_post.wf
        have hcnt3 := hplace_post.count_eq
        have hdm3 := hplace_post.data_max_eq
        have hhold3 := hplace_post.holding_eq
        have hearl3 := hplace_post.earliest_eq
        have hdl0_pl := hplace_post.on_empty
        have hdlpos_pl := hplace_post.on_data
        obtain ⟨ss3, bs3, hsl3⟩ := hwf3.memSlices
        have hss3 := hsl3.slots_ref
        have hbs3 := hsl3.memory_ref
        have hcnt3_le := hsl3.count_le
        have hblen3 := hsl3.memory_fit
        have hstart8 : startU.val % 8 = 0 := by omega
        obtain ⟨hpl_in, hss3l, hbs3l, hss3_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ :
            placed = .In ∧ ss3.length = ss2.length ∧ bs3.length = bs0.length ∧
            (∀ (h : atIdx.val < ss2.val.length), ∃ newReach : Usize,
              newReach.val = max (ss2.val[atIdx.val]'h).reach.val (startU.val + data.length) ∧
              ss3.val = ss2.val.set atIdx.val { ss2.val[atIdx.val]'h with reach := newReach }) ∧
            (∀ p, slotBase r2.data_max.val atIdx.val ≤ p → p < slotBase r2.data_max.val atIdx.val + 128 →
              bs3.val[p]? = bs0.val[p]?) ∧
            (∀ pos < r2.data_max.val,
              bs3.val[slotBase r2.data_max.val atIdx.val + 128 + pos]? =
                if startU.val ≤ pos ∧ pos < startU.val + data.length then data.val[pos - startU.val]?
                else bs0.val[slotBase r2.data_max.val atIdx.val + 128 + pos]?) ∧
            (∀ b < r2.data_max.val / 8,
              bs3.val[slotBlocksOff r2.data_max.val atIdx.val + b]? =
                if startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length) then some 1#u8
                else bs0.val[slotBlocksOff r2.data_max.val atIdx.val + b]?) ∧
            (∀ j, j ≠ atIdx.val → ∀ p, slotBase r2.data_max.val j ≤ p →
              p < slotBase r2.data_max.val (j + 1) → bs3.val[p]? = bs0.val[p]?) := by
          by_cases hdl0 : data.length = 0
          · obtain ⟨hpl, hmem_eq, hss_rel⟩ := hdl0_pl hdl0
            have hbs3_eq : bs3 = bs0 := by
              rw [hmem_eq, hmem2, hmem1, hbs0, Result.ok.injEq] at hbs3; exact hbs3.symm
            obtain ⟨hlen_ss, hss_rel2⟩ := hss_rel ss2 ss3 hss2 hss3
            refine ⟨hpl, hlen_ss, by rw [hbs3_eq], fun h => ?_, fun p _ _ => by rw [hbs3_eq],
              fun pos _ => ?_, fun b _ => ?_, fun j _ p _ _ => by rw [hbs3_eq]⟩
            · obtain ⟨nr, hnr, hset⟩ := hss_rel2 h
              exact ⟨nr, by rw [hdl0, Nat.add_zero]; exact hnr, hset⟩
            · simp only [hbs3_eq, show ¬ (startU.val ≤ pos ∧ pos < startU.val + data.length) by omega, ↓reduceIte]
            · simp only [hbs3_eq, show ¬ (startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length)) by unfold ceilDiv8; omega, ↓reduceIte]
          · obtain ⟨hov_iff, _, hin_p⟩ := hdlpos_pl (by omega) ss2 bs0 ss3 bs3 hss2 (by rw [hmem2, hmem1]; exact hbs0) hss3 hbs3
            have hpl_in : placed = .In := by
              cases hp : placed with
              | In => rfl
              | Overlap => exact absurd (hov_iff.mp hp).1 (by intro hc; cases hc)
            exact ⟨hpl_in, hin_p hpl_in⟩
        obtain ⟨newReach, hnr_val0, hss3_set0⟩ := hss3_s hvl2
        have hss3_len : ss3.length = ss0.length := hss3l.trans (hss2_len.trans hss1_len)
        have hbs3_len : bs3.length = bs0.length := hbs3l
        have hnr_val : newReach.val = max (ss0.val[atIdx.val]'hvl0).reach.val endU.val := by
          rw [hnr_val0, hsl2_eq, hend_eq]
        have hss3_set : ss3.val = ss0.val.set atIdx.val
            { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
          rw [hss3_set0, hsl2_eq, hss2_set, hsl1_eq, hss1_set, List.set_set, List.set_set]
        have hbs3_hd : ∀ pos, slotBase r0.data_max.val atIdx.val ≤ pos → pos < slotBase r0.data_max.val atIdx.val + 128 →
            bs3.val[pos]? = bs0.val[pos]? := by simpa [hdm2, hdm1] using hbs3_hd0
        have hbs3_dt : ∀ pos < r0.data_max.val,
            bs3.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? =
              if startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
              else bs0.val[slotBase r0.data_max.val atIdx.val + 128 + pos]? := fun pos hpos => by
          simpa [hdm2, hdm1, hend_eq] using hbs3_dt0 pos (by rw [hdm2, hdm1]; exact hpos)
        have hbs3_bk : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? =
              if startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val then some 1#u8
              else bs0.val[slotBlocksOff r0.data_max.val atIdx.val + b]? := fun b hb => by
          have := hbs3_bk0 b (by rw [hdm2, hdm1]; exact hb)
          by_cases hdl0 : data.length = 0
          · have hnc : ¬ (startU.val / 8 ≤ b ∧ b < ceilDiv8 (startU.val + data.length)) := by
              unfold ceilDiv8; omega
            have hnc2 : ¬ (startU.val < endU.val ∧ startU.val / 8 ≤ b ∧ b < ceilDiv8 endU.val) := by omega
            simp only [hnc, ↓reduceIte] at this
            simp only [hnc2, ↓reduceIte]
            simpa only [hdm2, hdm1] using this
          · simpa [hdm2, hdm1, hend_eq, show startU.val < startU.val + data.length by omega] using this
        have hbs3_ot : ∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
            pos < slotBase r0.data_max.val (j + 1) → bs3.val[pos]? = bs0.val[pos]? := by
          simpa [hdm2, hdm1] using hbs3_ot0
        have hvl3 : atIdx.val < ss3.val.length := by simp only [Slice.length] at hss3_len; omega
        have hsl3_eq : ss3.val[atIdx.val]'hvl3 =
            { ss0.val[atIdx.val]'hvl0 with total := newTot, ecn := ecn', reach := newReach } := by
          simp only [hss3_set, List.getElem_set_self]
        -- Build common `SlotMatches` proof parts after `place` (used for both `start ≠ 0 ∨ head ≠ 0` and `start = 0 ∧ head = 0`)!
        have hfrags_new : ∀ f ∈ r_new.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
            (f.more = false → r_new.last = some f.finish) := by
          intro f hf
          simp only [r_new, List.mem_append, List.mem_singleton] at hf
          rcases hf with hm_o | rfl
          · obtain ⟨ha, hs8, hfin_le, he4, hm0⟩ := hfrags0 f hm_o
            refine ⟨ha, hs8, hfin_le, he4, fun hfm => ?_⟩
            have hlo := hm0 hfm
            cases hgm : g.more with
            | true => dsimp only [r_new]; simp [hgm, hlo]
            | false =>
              have hm_f : h.more_fragments = false := hg_more.symm.trans hgm
              obtain ⟨hcond0, _, _⟩ := hm0_iff hm_f
              have hc0 := hcond0.mp rfl
              rcases htot0 with ⟨_, hno⟩ | ⟨htne, hls⟩
              · rw [hlo] at hno; cases hno
              · rw [hlo] at hls
                rcases hc0.1 with hu | heq_e
                · exact absurd hu htne
                · have hf_eq : f.finish = endU.val := by
                    have := Option.some.inj hls; rw [this, heq_e]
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
            obtain ⟨f, hf, hfm, hff⟩ := hmatch0.lastWitness hgath0 n hn
            exact ⟨f, List.mem_append_left _ hf, hfm, hff⟩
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
        -- Helper: build `ReasmInv` when `r_cur` has slots `ss_c = ss0.set atIdx sl_c` (same phase/deadline as `ss0[atIdx]`)
        -- and memory `bs_c` unchanged on all `j ≠ atIdx`!
        have hmk_rinv : ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb)
            (ssc : Slice reasm.Slot) (bsc : Slice U8),
            ReasmWf mem r_cur → r_cur.count = r0.count → r_cur.data_max = r0.data_max →
            r_cur.earliest = r0.earliest →
            mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
            mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
            ∀ (hsscl : ssc.length = ss0.length), bsc.length = bs0.length →
            (∀ i (hi : i < ssc.val.length), i ≠ atIdx.val → ssc.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hsscl; omega)) →
            (∀ (h : atIdx.val < ssc.val.length),
              (ssc.val[atIdx.val]'h).phase = .Gathering ∧
              (ssc.val[atIdx.val]'h).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
              (ssc.val[atIdx.val]'h).key = key ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_new) →
            (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) →
            ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm := by
          intro r_cur ssc bsc hwfc hcntc hdmc hearlc hssc hbsc hsscl hbscl hss_ne hat_p hbs_ot
          have hvlc : atIdx.val < ssc.val.length := by simp only [Slice.length] at hsscl; omega
          obtain ⟨hgath_c, hdl_c, hkey_c, hmatch_c⟩ := hat_p hvlc
          refine { wf := hwfc, pairwise := hqr1_pw, matchSlices := fun ss' bs' hss' hbs' => ?_ }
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
            rw [hgath_c, hgath0, hdl_c]
          refine ⟨hearl_eq, ?_, ?_⟩
          · intro i hi hilen hact
            rw [hcntc] at hi
            by_cases hieq : i = atIdx.val
            · subst hieq
              refine ⟨r_new, ?_, ?_⟩
              · rw [hkey_c, hkey_eq]; exact List.mem_append_right _ List.mem_cons_self
              · rw [hdmc, hkey_c, hkey_eq]; exact hmatch_c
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
            · have hk0_eq : k0 = k := (Prod.mk.inj hpair).1
              have hq0_eq : q0 = r_new := (Prod.mk.inj hpair).2
              rw [hk0_eq, hq0_eq]
              exact ⟨atIdx.val, by rw [hcntc]; exact hat_lt0, hvlc, by rw [hgath_c]; rfl, by rw [hdmc]; exact hmatch_c⟩
        -- Branch on `startU = 0#usize ∧ (ss3[atIdx]).head = 0#usize`!
        by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
        · -- Offset-zero fragment arriving for the FIRST time (`keep_headers` + `zero`/`cast`/`zero_quote`)!
          obtain ⟨hstart0, hhd0_u⟩ := hfirst0
          have hg_start0 : g.start = 0 := by rw [hg_start, hstart0]; rfl
          have hqbase_znone : q_base.zero = none := hhd0_0.mp (by rw [hhd0_u]; rfl)
          have hrnew_z : r_new.zero = some (zero4of (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) := by
            simp only [r_new, hqbase_znone, z0, zeroIf4, hg_start0, ↓reduceIte]
          have hmf_t : h.more_fragments = true := by
            by_contra hmf_f
            have hmf_false : h.more_fragments = false := Bool.eq_false_iff.mpr hmf_f
            apply hnwh
            exact ⟨by rw [← hmf]; exact hmf_false,
              by rw [← hfo]; have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; omega⟩
          obtain ⟨r5, ss5, bs4, hkeep⟩ :=
            v4_fragment_keep_zero_spec mem c e4 e6 g4 g6 s q hinv link p h hwf haddr hhl htl hhl_tl hmf hfo hpr
              hsrc_nb hdst_nb data hdata_len hdata_w key hks_v hkd_v rfl rfl hcanon k hkey_eq q_base r_new hrnew_z
              g hg_start0 hg_more (by rw [hg_ecn, htos]; rfl) (List.mem_append_right _ List.mem_cons_self)
              (by have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; rw [hfo]; omega)
              hmf_t atIdx r0 r3 ss0 bs0 ss3 bs3
              hrinv0.wf.dataMaxAligned hss0 hbs0 hvl0 hgath0 hkey0 hhd0_u hwf3
              (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
              (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hearl3.trans (hearl2.trans hearl1))
              (hhold3.trans (hhold2.trans hhold1))
              hss3 hbs3 hss3_len hbs3_len
              newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp) hss3_set hbs3_ot
              htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new hecn'_fold hecn'_nmix
              (by rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩; exact hab; rw [hgath0] at hab; cases hab)
              hmatch0.deadlineEq hmatch0.firstEq hmatch0.timeoutEq
          have hstep_z := hkeep.run
          have hwf5 := hkeep.wf
          have hcnt5 := hkeep.count
          have hdm5 := hkeep.data_max
          have hearl5 := hkeep.earliest
          have hhold5 := hkeep.holding
          have hss5_ref := hkeep.slots_ref
          have hbs4 := hkeep.memory_ref
          have hss5_len := hkeep.slots_len
          have hbs4_len := hkeep.memory_len
          have hss5_ne := hkeep.others_kept
          have hat5 := hkeep.slot
          have hbs4_ot := hkeep.other_bytes
          have hmatch5 := hkeep.slot_matches
          have hrinv5 : ReasmInv mem (hostOf c e4 e6 g4 g6) r5 q1.reasm :=
            hmk_rinv r5 ss5 bs4 hwf5 hcnt5 hdm5 hearl5 hss5_ref hbs4 hss5_len hbs4_len (hss5_ne hss5_len)
              (fun h => ⟨(hat5 h).1, (hat5 h).2.1, (hat5 h).2.2, hmatch5 h⟩) hbs4_ot
          obtain ⟨a', s', hfinish⟩ :=
            v4_fragment_finish_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos eff t heff_val heff_ge heff_lt h key
              hks_v hkd_v rfl rfl k r_new atIdx r5 (by rw [hcnt5]; exact hat_lt0)
              (hcnt5.trans hcnt0) (hdm5.trans hdm0) (hhold5.trans hhold0)
              q1 rfl hrinv5
              (fun ssc bsc hssc hbsc => by
                rw [hss5_ref, Result.ok.injEq] at hssc; subst hssc
                rw [hbs4, Result.ok.injEq] at hbsc; subst hbsc
                have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
                exact ⟨hvl5, (hat5 hvl5).1, (hat5 hvl5).2.2, by rw [hdm5]; exact hmatch5 hvl5⟩)
          have hfin_op := hfinish.run
          have hlim' := hfinish.limit_last
          have hres' := hfinish.outcome
          have hrun_full : v4.fragment mem s_o now link p = ok (a', s') := by
            rw [hfrag_prefix]
            refine step_bind hends ?_; change (if true = true then _ else _) = _
            simp only [↓reduceIte, lift, bind_ok]
            refine step_bind hmark ?_; change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            refine step_bind hplace ?_; change (if startU = 0#usize then _ else _) = _
            simp only [hstart0, ↓reduceIte]
            exact hstep_z a' s' (fun r_fin => do
              let b3 ← reasm.Reassembly.complete mem r_fin atIdx
              if b3 then v4.reassembled mem { host := host_eff, reasm := r_fin } eff atIdx
              else ok (fictionet_core.layer.Arrival.Done, ({ host := host_eff, reasm := r_fin } : Ip M A4 A6 R4 R6 Sl Re Ms Mb))) hfin_op
          refine fin ⟨a', s', { run := hrun_full, limit_last := hlim', body := ?_ }⟩
          rcases hres' with ⟨rfl, hnow', hrest⟩ | ⟨rfl, hfh⟩
          · rcases hrest with ⟨hinv', hunf', hs4', he6'⟩ | ⟨hfin, ev2, q2, hquiet⟩
            · exact Or.inr (Or.inl ⟨rfl, hnow', q1, {
                step := hstep1 hunf'
                after := Or.inl ⟨hinv', hs4', he6'⟩ }⟩)
            · exact Or.inr (Or.inl ⟨rfl, hnow', { q1 with held := some k }, {
                step := hstep1_held hfin
                after := Or.inr ⟨ev2, q2, hquiet⟩ }⟩)
          · obtain ⟨hhd⟩ := hfh.data
            have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
            have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
              have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
            have hr_eq : hhd.r = r_new :=
              pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
            exact Or.inr (Or.inr ⟨rfl, hfh.now_eq, { q1 with held := some k }, {
              step := hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩
              data := ⟨hhd⟩
              sent4_eq := hfh.sent4_eq
              errors6_eq := hfh.errors6_eq }⟩)
        · -- Either `startU ≠ 0#usize` OR `ss0[atIdx].head ≠ 0#usize`: `r_new.zero = q_base.zero`!
          have hrnew_z : r_new.zero = q_base.zero := by
            cases hz_o : q_base.zero with
            | some z' => simp [r_new, hz_o]
            | none =>
              have hhd0_eq : (ss0.val[atIdx.val]'hvl0).head = 0#usize :=
                UScalar.eq_of_val_eq (by rw [hhd0_0.mpr hz_o]; rfl)
              have hstart_ne : startU ≠ 0#usize := fun hs => hfirst0 ⟨hs, hhd0_eq⟩
              have hg_s_ne : g.start ≠ 0 := fun h0 => hstart_ne (UScalar.eq_of_val_eq (by rw [← hg_start, h0]; rfl))
              simp [r_new, hz_o, z0, zeroIf4, hg_s_ne]
          have hmatch3 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new := by
            rw [hsl3_eq]
            refine
              { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
                keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
                phaseMatch := Or.inl ⟨hgath0, by rcases hmatch0.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩; exact hab; rw [hgath0] at hab; cases hab⟩
                deadlineEq := hmatch0.deadlineEq
                firstEq := hmatch0.firstEq
                timeoutEq := hmatch0.timeoutEq
                lastWitness := fun _ => hlw_new
                gathering := fun _ => ?_ }
            refine
              { total_last := htot1
                reach_eq := hreach_new
                fragments_ok := hfrags_new
                blocks_marked := hblks_new
                data_held := hdat_new
                ecn_eq := hecn'_fold
                ecn_no_mix := hecn'_nmix
                head_zero_iff := by rw [hrnew_z]; exact hhd0_0
                zero_kept := fun z hz => ?_ }
            rw [hrnew_z] at hz
            obtain ⟨hpos, hle128, hlg, hv4m⟩ := hzero0 z hz
            refine ⟨hpos, hle128, hlg, ?_⟩
            rw [hkey0] at hv4m ⊢; dsimp only [key] at hv4m ⊢
            obtain ⟨hsh_w, h20, h60, hinv_l, hinv_t, hzq, htr, hfoz, hmfz, hhlz, htlz, hsz, hdz, hdestz, hprz, hecnf⟩ := hv4m
            have hhead_same : slotHeadBytes bs3 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val =
                slotHeadBytes bs0 r0.data_max.val atIdx.val (ss0.val[atIdx.val]'hvl0).head.val := by
              unfold slotHeadBytes
              have hsb : slotBase r0.data_max.val atIdx.val + 128 ≤ bs0.val.length := by
                have hsb0 := Nat.le_trans (Nat.mul_le_mul_right _ hat_lt0) hblen0
                unfold slotBase slotBytesNat at hsb0 ⊢; rw [Nat.succ_mul] at hsb0
                simp only [Slice.length] at hsb0; omega
              have hsb3 : slotBase r0.data_max.val atIdx.val + 128 ≤ bs3.val.length := by
                simp only [Slice.length] at hbs3_len; omega
              apply List.ext_getElem
              · simp only [List.slice_length, hbs3_len]
              · intro j hj1 hj2
                have hj_lt : j < (ss0.val[atIdx.val]'hvl0).head.val := by
                  rw [List.slice_length] at hj1
                  have : min (slotBase r0.data_max.val atIdx.val + 128) bs3.val.length =
                      slotBase r0.data_max.val atIdx.val + 128 := Nat.min_eq_left hsb3
                  omega
                have h1 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
                  (slotBase r0.data_max.val atIdx.val + 128) j bs3.val ⟨hsb3, by omega⟩
                have h2 := List.getElem?_slice (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val)
                  (slotBase r0.data_max.val atIdx.val + 128) j bs0.val ⟨hsb, by omega⟩
                have h3 := hbs3_hd (slotBase r0.data_max.val atIdx.val + 128 - (ss0.val[atIdx.val]'hvl0).head.val + j)
                  (by omega) (by omega)
                rw [List.getElem?_eq_getElem hj1] at h1; rw [List.getElem?_eq_getElem hj2] at h2
                exact Option.some.inj (h1.trans (h3.trans h2.symm))
            refine ⟨by rw [hhead_same]; exact hsh_w, h20, h60, hinv_l, hinv_t, hzq, htr, hfoz, hmfz, hhlz, htlz,
              hsz, hdz, hdestz, hprz, ?_⟩
            simp only [r_new, List.map_append, List.mem_append]; exact Or.inl hecnf
          have hrinv3 : ReasmInv mem (hostOf c e4 e6 g4 g6) r3 q1.reasm :=
            hmk_rinv r3 ss3 bs3 hwf3 (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1))
              (hearl3.trans (hearl2.trans hearl1)) hss3 hbs3 hss3_len hbs3_len
              (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
              (fun h => ⟨by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq], by rw [hsl3_eq]; exact hkey0, hmatch3⟩)
              hbs3_ot
          obtain ⟨a', s', hfinish⟩ :=
            v4_fragment_finish_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos eff t heff_val heff_ge heff_lt h key
              hks_v hkd_v rfl rfl k r_new atIdx r3 (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
              (hcnt3.trans (hcnt2.trans (hcnt1.trans hcnt0))) (hdm3.trans (hdm2.trans (hdm1.trans hdm0)))
              (hhold3.trans (hhold2.trans (hhold1.trans hhold0)))
              q1 rfl hrinv3
              (fun ssc bsc hssc hbsc => by
                rw [hss3, Result.ok.injEq] at hssc; subst hssc
                rw [hbs3, Result.ok.injEq] at hbsc; subst hbsc
                exact ⟨hvl3, by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq]; exact hkey0,
                  by rw [hdm3, hdm2, hdm1]; exact hmatch3⟩)
          have hfin_op := hfinish.run
          have hlim' := hfinish.limit_last
          have hres' := hfinish.outcome
          have hrun_full : v4.fragment mem s_o now link p = ok (a', s') := by
            rw [hfrag_prefix]
            refine step_bind hends ?_; change (if true = true then _ else _) = _
            simp only [↓reduceIte, lift, bind_ok]
            refine step_bind hmark ?_; change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            refine step_bind hplace ?_; change (if startU = 0#usize then _ else _) = _
            by_cases hs0 : startU = 0#usize
            · have hhd_ne : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
              have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
                obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
                rw [hx, hxv]
              have hsl3_hdne : (ss3.val[atIdx.val]'hvl3).head ≠ 0#usize := by rw [hsl3_eq]; exact hhd_ne
              simp only [hs0, ↓reduceIte]
              refine step_bind hss3 ?_; refine step_bind hsl3_idx ?_
              simp only [hsl3_hdne, ↓reduceIte]; exact hfin_op
            · simp only [hs0, ↓reduceIte]; exact hfin_op
          refine fin ⟨a', s', { run := hrun_full, limit_last := hlim', body := ?_ }⟩
          rcases hres' with ⟨rfl, hnow', hrest⟩ | ⟨rfl, hfh⟩
          · rcases hrest with ⟨hinv', hunf', hs4', he6'⟩ | ⟨hfin, ev2, q2, hquiet⟩
            · exact Or.inr (Or.inl ⟨rfl, hnow', q1, {
                step := hstep1 hunf'
                after := Or.inl ⟨hinv', hs4', he6'⟩ }⟩)
            · exact Or.inr (Or.inl ⟨rfl, hnow', { q1 with held := some k }, {
                step := hstep1_held hfin
                after := Or.inr ⟨ev2, q2, hquiet⟩ }⟩)
          · obtain ⟨hhd⟩ := hfh.data
            have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
            have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
              have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
            have hr_eq : hhd.r = r_new :=
              pairwise_unique_val hqr1_pw hmem_hhd (List.mem_append_right _ List.mem_cons_self)
            exact Or.inr (Or.inr ⟨rfl, hfh.now_eq, { q1 with held := some k }, {
              step := hstep1_held ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩
              data := ⟨hhd⟩
              sent4_eq := hfh.sent4_eq
              errors6_eq := hfh.errors6_eq }⟩)

end IpLayerV4
