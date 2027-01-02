import IpLayer.Lemmas.Reassemble.Unplaced
import IpLayer.Lemmas.V4.Reasm.FragmentPlacement
import IpLayer.Lemmas.V4.Arrive.V4FragmentSlot
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Top.Fragment.Empty4
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Lemmas.ExpireKey
import IpLayer.Top.PlacesTaken
import IpLayer.Lemmas.SpecFields.FragEvent4
import Library
import IpLayer.Effect.Reasm.PlaceIpv4
import IpLayer.Effect.V4.Reassembled
import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.Reassemble.SlotSteps
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import IpLayer.Lemmas.Reassemble.OnePieceMore

/-! # IP layer proofs: V4 Arrive (`v4.fragment`)

This file: `v4_fragment_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open IpLayerExpire (ArrivalPre expire_key_spec)
open IpLayerV6 (ReasmV6Inv)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem full_none_due {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : List (Key × Reassembly)} {k : Key} {t : Nat}
    (before : ReasmInv mem cfg r q) (left : q0 ⊆ q) (distinct : q0.Pairwise fun a b => a.1 ≠ b.1)
    (none_due : (∀ e, (k, e) ∉ q) → ∀ e ∈ q0, t < e.2.deadline)
    (gone : ∀ e, (k, e) ∉ q0) (full : r.count.val ≤ q0.length) : ∀ e ∈ q0, t < e.2.deadline :=
  none_due fun e held => by
    have apart : ((k, e) :: q0).Nodup :=
      List.nodup_cons.mpr ⟨gone e, distinct.imp fun hne same => hne (congrArg Prod.fst same)⟩
    have fewer := (List.subperm_of_subset apart (List.cons_subset.mpr ⟨held, left⟩)).length_le
    rw [List.length_cons] at fewer
    have := IpLayerExpire.reasm_length_le before
    omega

/-- The invariant holds of a table that keeps some of the reassemblies, with its sizes and its holding mark. -/
private theorem inv_kept {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : IpInv mem c e4 e6 g4 g6 s q)
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : List (Key × Reassembly)}
    (table : ReasmInv mem (hostOf c e4 e6 g4 g6) r left) (count : r.count = s.reasm.count)
    (dataMax : r.data_max = s.reasm.data_max) (holding : r.holding = s.reasm.holding)
    (kept : ∀ e ∈ left, e ∈ q.reasm) :
    IpInv mem c e4 e6 g4 g6 { s with reasm := r } { q with reasm := left } :=
  IpInvFrame.inv_frame inv [.reasmMemory, .reasmSlots, .reasmHolding, .reasmEarliest] [.reasm]
    (by ip_frame_same [count, dataMax])
    (by ip_frame_same)
    (by
      ip_frame_rest
      case reasm => exact table
      case waits => exact (taken_fewer table.pairwise kept).trans inv.waits
      case reasmV4Ok => exact fun k0 r0 held => inv.reasmV4Ok k0 r0 (kept _ held)
      case sound => exact fun k0 r0 held => inv.sound k0 r0 (kept _ held)
      case v4Live => exact fun s0 d0 p0 i0 r0 held => inv.v4Live s0 d0 p0 i0 r0 (kept _ held)
      case holdNone =>
        show r.holding = r.count
        rw [holding, count]; exact inv.holdNone)

/-- Full specification of `v4.fragment` on an addressed IPv4 fragment (`¬ Whole4`). A fragment that cannot be
kept is dropped before anything else happens. Otherwise `Ip::expire_key` first ends the reassembly of the
fragment's key when its deadline has come, or every expired one when the key has none (`ArrivalPre`), and the rest is
`FragBody` from the state that remains. -/
theorem v4_fragment_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header)
    (hot : v4.taken_ingress p = ok (some h))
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
  have allowed := taken_source_route_allowed hot
  have hstep_drop_frag : ∀ q' : Whole.State,
      FragDrop4 (hostOf c e4 e6 g4 g6) q' (wire p.val) →
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q' (.recv4 (wire p.val) (castOf link) .none) q' :=
    fun q' hd =>
      ⟨Or.inl ⟨allowed,
        ⟨fun hc => hnwh hc.left.right.left, fun hc => hnwh (acceptedAcquiring4_whole hc.left)⟩,
        fun hc => hnwh hc.right.right.left, fun _ => hd⟩, rfl⟩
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
  obtain ⟨bmul, hbmul_op, hbmul_iff⟩ := ok_of_spec
    (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have hbmul_eq : bmul = true ↔ data.length % 8 = 0 :=
    Iff.of_eq (by simpa only [Slice.len_val, show (8#usize : Usize).val = 8 from rfl] using hbmul_iff)
  by_cases hbad_align : (h.more_fragments && (¬ bmul)) = true
  · have hrun : v4.fragment mem s now link p = ok (.Done, s) := by
      unfold v4.fragment
      rewrite [hot, bind_ok]; simp only [lift, bind_ok]
      rewrite [hstart_op, bind_ok]; rewrite [hdata_op, bind_ok]
      rewrite [hbmul_op, bind_ok]; simp only [hbad_align, ↓reduceIte]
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
      after_pre := ⟨s, q, [], {
        arrival_pre := .refl ..,
        inv := hinv,
        sent4 := rfl,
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
      rewrite [hot, bind_ok]; simp only [lift, bind_ok]
      rewrite [hstart_op, bind_ok]; rewrite [hdata_op, bind_ok]
      rewrite [hbmul_op, bind_ok]; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
    have hfd : BeyondReassemblyData4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 (piece4 (wire p.val)).finish := by
      unfold BeyondReassemblyData4
      rw [hinv.reassemblyData4, hpiece_finish]
      have : s.reasm.data_max.val < data.length := by
        have := hgt_dm; scalar_tac
      omega
    exact ⟨.Done, s, {
      run := hrun,
      after_pre := ⟨s, q, [], {
        arrival_pre := .refl ..,
        inv := hinv,
        sent4 := rfl,
        limit_last := rfl,
        body := Or.inl ⟨rfl, rfl, hstep_drop_frag q (.inr (.inl hfd))⟩ }⟩ }⟩
  have hdl_le_dm : data.length ≤ s.reasm.data_max.val := by
    have : ¬ (s.reasm.data_max.val < data.length) := fun hc => hgt_dm (by scalar_tac)
    omega
  obtain ⟨remU, hrem_op, hrem_val, _⟩ := ok_of_spec
    (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) hdl_le_dm)
  by_cases hgt_rem : startU > remU
  · have hrun : v4.fragment mem s now link p = ok (.Done, s) := by
      unfold v4.fragment
      rewrite [hot, bind_ok]; simp only [lift, bind_ok]
      rewrite [hstart_op, bind_ok]; rewrite [hdata_op, bind_ok]
      rewrite [hbmul_op, bind_ok]; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
      rewrite [hrem_op, bind_ok]; simp only [hgt_rem, ↓reduceIte]
    have hfd : BeyondReassemblyData4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 (piece4 (wire p.val)).finish := by
      unfold BeyondReassemblyData4
      rw [hinv.reassemblyData4, hpiece_finish]
      have : remU.val < startU.val := by have := hgt_rem; scalar_tac
      rw [hrem_val, Slice.len_val] at this
      omega
    exact ⟨.Done, s, {
      run := hrun,
      after_pre := ⟨s, q, [], {
        arrival_pre := .refl ..,
        inv := hinv,
        sent4 := rfl,
        limit_last := rfl,
        body := Or.inl ⟨rfl, rfl, hstep_drop_frag q (.inr (.inl hfd))⟩ }⟩ }⟩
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
  -- `Ip::expire_key` leaves no reassembly of this key past its deadline; from here on `s`, `q` are
  -- the state that remains.
  rename' s => s_o, q => q_o, hinv => hinv_o
  obtain ⟨s, q, pre, hexp_post⟩ :=
    expire_key_spec mem c e4 e6 g4 g6 s_o q_o hinv_o hinv6 hunf key hcanon eff heff_ge heff_lt
  have hexp_op := hexp_post.run
  have hpre := hexp_post.arrival_pre
  have hinv := hexp_post.inv
  have hcntx := hexp_post.count
  have hdmx := hexp_post.data_max
  have hcfgx := hexp_post.config
  have hnowx := hexp_post.now_le
  have hs4x := hexp_post.sent4
  have hkey_fresh := hexp_post.unexpired
  rw [heff_val] at hpre
  have heff_ge : s.host.now.val ≤ eff.val := hnowx
  have hfit_dm : startU.val + data.length ≤ s.reasm.data_max.val := by rw [hdmx]; exact hfit_dm_o
  have hto_eq : timeout (hostOf c e4 e6 g4 g6) (keyOf key) = s.host.config.reassembly_timeout_ms.val := by
    rw [hcfgx]; exact hto_eq_o
  have hdm_pos : 0 < s.reasm.data_max.val := by
    have h1 := hinv.dataRoom.1
    have h2 : 576 ≤ limit4 (hostOf c e4 e6 g4 g6) := hostOf_limit4_ge hinv.cfgOk
    omega
  have fin : (∃ a s', FragmentRun4 mem c e4 e6 g4 g6 t link p s_o now s q a s') →
      ∃ a s', V4FragmentPost mem c e4 e6 g4 g6 s_o q_o now t link p a s' :=
    fun ⟨a, s', hfr⟩ => ⟨a, s', {
      run := hfr.run,
      after_pre := ⟨s, q, pre, {
        arrival_pre := hpre, inv := hinv, sent4 := hs4x, limit_last := hfr.limit_last,
        body := hfr.body }⟩ }⟩
  -- A fragment with no data ends the reassembly of its key, and without one changes nothing.
  by_cases hno_data : data.length = 0
  · have hbytes : (piece4 (wire p.val)).bytes = [] :=
      List.eq_nil_of_length_eq_zero ((congrArg List.length hdata_w.symm).trans ((wire_length _).trans hno_data))
    rcases v4_fragment_no_data hot ⟨hwf, hclean, haddr, hnwh⟩ hbytes (hstart_eq.ge.trans (Nat.le_of_add_right_le hfit_dm_o)) heff_ok rfl
      hcanon hkey_eq hexp_op hinv.reasm hinv.heldNone hkey_fresh with
      ⟨run, dropped⟩ | ⟨r, run, ended, table, count, dataMax, holding⟩
    · exact fin ⟨.Done, s, { run := run, limit_last := rfl, body := .inl ⟨rfl, rfl, dropped⟩ }⟩
    · rw [heff_val] at ended
      exact fin ⟨.Done, _, {
        run := run
        limit_last := rfl
        body := .inr (.inr (.inr ⟨rfl, heff_val, _, {
          step := ended
          inv := inv_kept (ipInv_with_now hinv eff heff_ge heff_lt) table count dataMax holding
            fun _ held => (List.mem_filter.mp held).1
          sent4_eq := rfl, errors6_eq := rfl
          idle := IpLayerId4.hostIds_idle rfl heff_ge }⟩)) }⟩
  have hempty : core.slice.Slice.is_empty data = ok false := by
    simp only [core.slice.Slice.is_empty, hno_data, decide_false]
  have hdata_ne : (piece4 (wire p.val)).bytes ≠ [] := fun none_ =>
    hno_data ((wire_length data.val).symm.trans ((congrArg List.length hdata_w).trans (congrArg List.length none_)))
  obtain ⟨none_, asked, unplaced⟩ := unplaced_spec hinv.reasm hinv.holdNone hinv.messages hinv.ringFrozen
    hinv.slotsFrozen hcanon
  rw [hkey_eq] at unplaced
  cases none_ with
  | true =>
    refine fin ⟨.Done, s, {
      run := ?_
      limit_last := rfl
      body := .inl ⟨rfl, rfl, hstep_drop_frag _ (.inr (.inr (.inl (unplaced.mp rfl))))⟩ }⟩
    unfold v4.fragment
    rewrite [hot, bind_ok]; simp only [lift, bind_ok]
    rewrite [hstart_op, bind_ok]; rewrite [hdata_op, bind_ok]
    rewrite [hbmul_op, bind_ok]; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
    rewrite [hrem_op, bind_ok]; simp only [hgt_rem, ↓reduceIte]
    rewrite [heff_ok, bind_ok]; rewrite [hend_op, bind_ok]
    rewrite [hexp_op, bind_ok]; rewrite [hempty, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
    rewrite [asked, bind_ok]; rfl
  | false =>
  have placed : ¬ Whole.Unplaced q (Host.key4 (wire p.val)) := fun full => Bool.false_ne_true (unplaced.mpr full)
  obtain ⟨atIdx, r0, hslot_post⟩ :=
    v4_slot_for_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key eff s.host.config.reassembly_timeout_ms
      hinv.reasm hcanon hinv.holdNone hdm_pos (by rw [hinv.cfgEq]; exact hinv.timeoutHalf)
  have hslot_for := hslot_post.run
  have hat_le := hslot_post.idx_le
  have hcnt0 := hslot_post.count
  have hdm0 := hslot_post.data_max
  have hhold0 := hslot_post.holding
  have hfull0 := hslot_post.no_slot
  have hopen0 := hslot_post.slot
  by_cases hat_eq : atIdx = r0.count
  · obtain ⟨_, q_ab, hq_mem, hq_ab⟩ := hfull0 (by rw [hat_eq, hcnt0])
    rw [hkey_eq] at hq_mem
    exact absurd (hinv.v4Live _ _ _ _ q_ab hq_mem) (by rw [hq_ab]; decide)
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
    let qrRest := qr0.filter (fun e => decide (e.1 ≠ k))
    have hg_start : g.start = startU.val := hstart_eq.symm
    have hg_bytes : g.bytes = wire data.val := hdata_w.symm
    have hg_finish : g.finish = endU.val := by
      unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, hend_eq]
    have hg_more : g.more = h.more_fragments := hmf.symm
    have hg_ecn : g.ecn = h.tos.val % 4 := by
      unfold g piece4; dsimp only; rw [htos]; rfl
    let r_new : FictionetSpec.Ip.Host.Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more then q_base.last else some g.finish,
        zero := match q_base.zero with | some z' => some z' | none => z0 }
    let qr1 := qr0.map (fun e => if e.1 = k then (k, r_new) else e)
    let q1 : Whole.State := { q with reasm := qr1 }
    have hcases : Whole.SlotTable4 (hostOf c e4 e6 g4 g6) q k t qr0 := by
      have hto_k : timeout (hostOf c e4 e6 g4 g6) (Host.key4 (wire p.val)) =
          s.host.config.reassembly_timeout_ms.val := by rw [← hkey_eq]; exact hto_eq
      rcases hqr0_cases with ⟨hqr_eq, qx, hmem_qx, hab_qx⟩ | ⟨habsent, hqr_eq⟩
      · exact Or.inl ⟨hqr_eq, qx, by change (Host.key4 (wire p.val), qx) ∈ q.reasm; rw [← hkey_eq]; exact hmem_qx, hab_qx⟩
      · refine Or.inr ⟨fun qx => by change (Host.key4 (wire p.val), qx) ∉ q.reasm; rw [← hkey_eq]; exact habsent qx,
          ⟨Whole.room_of_placed placed (by rw [← hkey_eq]; exact habsent), fun hfull => ?_⟩, ?_⟩
        · have hle : s_o.reasm.count.val ≤ q.reasm.length := by
            rw [← hcntx, ← hinv.slotsFrozen]; exact hfull
          have hbefore := full_none_due hinv_o.reasm hexp_post.arrival_pre.reasm_sub hinv.reasm.pairwise
            hexp_post.none_due habsent hle
          rw [heff_val] at hbefore
          exact hbefore
        · rw [hkey_eq, heff_val, ← hto_k, ← hinv.slotsFrozen] at hqr_eq
          exact hqr_eq
    have places : q1.taken ≤ q1.slots := by
      refine taken_opened ?_ ?_ hinv.waits <;> rw [List.length_map]
      · rcases hcases with ⟨same, -⟩ | ⟨-, ⟨room, -⟩, opened⟩
        · exact .inl (congrArg List.length same).le
        · refine .inr ⟨room, ?_⟩
          rw [opened]; split_ifs <;> simp
      · rw [hinv.slotsFrozen, ← hcnt0]; exact IpLayerExpire.reasm_length_le hrinv0
    have hmem0' : (k, q_base) ∈ qr0 := by
      show (Host.key4 (wire p.val), q_base) ∈ qr0
      rw [← hkey_eq]; exact hmem0
    obtain ⟨hkeep_eq, hstep1_un, hstep1_fin, discard_overlap, hrest_sub, hrest_ne⟩ :=
      Whole.frag4_event (cfg := hostOf c e4 e6 g4 g6) (ch := ipChoices) (link := castOf link) rfl
        hinv.heldNone hwf hclean allowed haddr hnwh haligned hdata_ne qr0 q_base hmem0' hcases
        (fun qx hm => by
          have hfr := hkey_fresh qx (by rw [hkey_eq]; exact hm)
          rw [heff_val] at hfr; exact hfr)
    let ev : Whole.Ev := .frag4 t (wire p.val) (castOf link)
    have hstep1 (disjoint : ¬ g.PartialOverlap q_base.fragments) : (¬ ∃ n z', Finished r_new n z') →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q1 :=
      hstep1_un disjoint
    have hstep1_held (disjoint : ¬ g.PartialOverlap q_base.fragments) : (∃ n z', Finished r_new n z') →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev { q1 with held := some k } :=
      hstep1_fin disjoint
    -- The two events that drop the slot may follow it from `q1`, or from the held state.
    have hstep1_drop (disjoint : ¬ g.PartialOverlap q_base.fragments) : ∃ q1x,
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q ev q1x ∧
        q1x.reasm = q1.reasm ∧ ∀ q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.dropReasm4 k) q' →
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1x (.dropReasm4 k) q' := by
      by_cases hfin : ∃ n z', Finished r_new n z'
      · exact ⟨{ q1 with held := some k }, hstep1_held disjoint hfin,
          rfl, fun q' hs => IpLayerRuns.step_dropReasm4_held hinv.heldNone hs⟩
      · exact ⟨q1, hstep1 disjoint hfin, rfl, fun _ hs => hs⟩
    have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hrinv0.pairwise k
    have hmem_qr1 : (k, r_new) ∈ q1.reasm :=
      List.mem_map.mpr ⟨(k, q_base), hmem0', by simp⟩
    have hqr1_other : ∀ e ∈ q1.reasm, e ∈ q.reasm ∨ e = (k, r_new) := fun e he =>
      Whole.mem_keep (hkeep_eq ▸ he)
    have hqr1_pw : q1.reasm.Pairwise (fun a b => a.1 ≠ b.1) := by
      refine List.pairwise_map.mpr (hrinv0.pairwise.imp fun {a b} hne => ?_)
      split_ifs <;> simp_all
    have hqr1_filter : q1.reasm.filter (fun e => decide (e.1 ≠ k)) = qrRest := by
      change (qr0.map (fun e => if e.1 = k then (k, r_new) else e)).filter (fun e => decide (e.1 ≠ k)) =
        qr0.filter (fun e => decide (e.1 ≠ k))
      generalize qr0 = l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hk : hd.1 = k
        · simp only [hk, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
          exact ih
        · simp only [hk, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
          exact congrArg (hd :: ·) ih
    have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := ⟨_, _, _, _, rfl⟩
    -- Notice every active slot `i ≠ atIdx` in `r0` matches `qrRest`!
    obtain ⟨hearl0, hact_qr0, hqr_act0⟩ := hrinv0.matchSlices ss0 bs0 hss0 hbs0
    have hmem_rest_iff : ∀ k0 q0, k0 ≠ k → ((k0, q0) ∈ qr0 ↔ (k0, q0) ∈ qrRest) := by
      intro k0 q0 hkne
      simp [qrRest, hkne]
    have hhold_ne0 : r0.holding.val ≠ atIdx.val := by
      intro heq
      have hh := (hheld0 atIdx.val hat_lt0).mpr heq.symm
      rw [hgath0] at hh; cases hh
    -- Helper: freeing `atIdx` from any `r_x` (with unchanged `slots` at `i ≠ atIdx`, unchanged `memory` at `i ≠ atIdx`) produces `IpInv` for `{ q with reasm := qrRest }`!
    let host_eff : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with now := eff }
    have hinv_free_drop : ∀ (r_x : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        ReasmWf mem r_x → r_x.count = r0.count → r_x.data_max = r0.data_max → r_x.holding = r0.holding →
        r_x.memory = r0.memory →
        (∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_x.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length),
            (∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
              ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) ∧
            (∀ (h : atIdx.val < ssx.val.length),
              (ssx.val[atIdx.val]'h).key = (ss0.val[atIdx.val]'hvl0).key)) →
        ∃ r_f, reasm.Reassembly.free mem r_x atIdx = ok r_f ∧
          IpInv mem c e4 e6 g4 g6 { s with host := host_eff, reasm := r_f } { q with reasm := qrRest } :=
      v4_fragment_free_drop mem c e4 e6 g4 g6 s_o now p h heff_lt hcanon hkey_eq s q hinv
        heff_ge atIdx r0 hcnt0 hdm0 hhold0 hat_lt0 qr0 ss0 bs0 hbs0 hcnt0_le
        huniq0 hvl0 hgath0 hkey0 qrRest hrest_sub hrest_ne hpw_rest hact_qr0 hqr_act0 hmem_rest_iff
        ((hrinv0.turnOrder ss0 hss0).of_filter _) hhold_ne0
    -- Prefix reduction of `v4.fragment` up to `ends`:
    have hfrag_prefix : v4.fragment mem s_o now link p = (do
        let (b1, r1) ← reasm.Reassembly.ends mem r0 atIdx endU h.more_fragments
        if b1 then
          let i9 ← lift (h.tos &&& 3#u8)
          let (b2, r2) ← reasm.Reassembly.mark_ecn mem r1 atIdx i9
          if b2 then
            let (placed, r3) ← reasm.Reassembly.place_ipv4 mem r2 atIdx startU endU data
            let overlap ← match placed with
              | .In => ok false
              | .Overlap => ok true
            if overlap then
              let r4 ← reasm.Reassembly.free mem r3 atIdx
              ok (.Done, { s with host := host_eff, reasm := r4 })
            else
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
                  let s7 := index_mut_back { slot with zero := i10, cast := link }
                  let t_sl := as_mut_back s7
                  let b3 ← reasm.Reassembly.complete mem { r4 with slots := t_sl } atIdx
                  if b3 then v4.reassembled mem { s with host := host_eff, reasm := { r4 with slots := t_sl } } eff atIdx
                  else ok (.Done, { s with host := host_eff, reasm := { r4 with slots := t_sl } })
                else
                  let b3 ← reasm.Reassembly.complete mem r3 atIdx
                  if b3 then v4.reassembled mem { s with host := host_eff, reasm := r3 } eff atIdx
                  else ok (.Done, { s with host := host_eff, reasm := r3 })
              else
                let b3 ← reasm.Reassembly.complete mem r3 atIdx
                if b3 then v4.reassembled mem { s with host := host_eff, reasm := r3 } eff atIdx
                else ok (.Done, { s with host := host_eff, reasm := r3 })
          else
            let r3 ← reasm.Reassembly.free mem r2 atIdx
            ok (.Done, { s with host := host_eff, reasm := r3 })
        else
          let r2 ← reasm.Reassembly.free mem r1 atIdx
          ok (.Done, { s with host := host_eff, reasm := r2 })) := by
      unfold v4.fragment
      rewrite [hot, bind_ok]; simp only [lift, bind_ok]
      rewrite [hstart_op, bind_ok]; rewrite [hdata_op, bind_ok]
      rewrite [hbmul_op, bind_ok]; simp only [hbad_align_f, Bool.false_eq_true, ↓reduceIte, hgt_dm]
      rewrite [hrem_op, bind_ok]; simp only [hgt_rem, ↓reduceIte]
      rewrite [heff_ok, bind_ok]; rewrite [hend_op, bind_ok]
      rewrite [hexp_op, bind_ok]; rewrite [hempty, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rewrite [asked, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rewrite [hslot_for, bind_ok]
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
    cases b1 with
    | false =>
      exact v4_fragment_past_last_drops mem c e4 e6 g4 g6 s_o q_o now t link p h
        heff_val endU s q hinv heff_ge fin atIdx r0 ss0 bs0 hvl0 q_base hgath0 hmatch0 qrRest
        hg_finish hg_more qr1 hmem_qr1 hstep1_drop discard_overlap hqr1_filter hk_v4 hinv_free_drop
        (fun next freed ends freedRun => by
          rw [hfrag_prefix]; rewrite [ends, bind_ok]
          change (if false = true then _ else _) = _
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [freedRun, bind_ok]) r1 hwf1 hcnt1
        hdm1 hhold1 hmem1 ss1 hss1 hss1_len htot0 hreach0 hends hm1_iff hm0_iff
    | true =>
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
      have hss2_eq_all : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
          ∃ (hssx_len : ssx.length = ss0.length),
            (∀ i (hi : i < ssx.val.length), i ≠ atIdx.val →
              ssx.val[i]'hi = ss0.val[i]'(by simp only [Slice.length] at hssx_len; omega)) ∧
            (∀ (h : atIdx.val < ssx.val.length),
              (ssx.val[atIdx.val]'h).key = (ss0.val[atIdx.val]'hvl0).key) := by
        intro ssx hssx; rw [hss2, Result.ok.injEq] at hssx; subst hssx
        refine ⟨hss2_len.trans hss1_len, fun i hi hne => ?_, fun h => by rw [hsl2_eq]⟩
        simp only [hss2_set, hss1_set, List.getElem_set_ne (Ne.symm hne)]
      cases b2 with
      | false =>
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
          StepDropReasm4Facts.step_of (r := r_new) (mem := hmem_qr1)
            (key_v4 := hk_v4) (reason := ⟨.conflictingEcn hno_ecn⟩)
            (state_eq := by simp only [q1, hqr1_filter, hinv.heldNone]; simp)
        have hrun : v4.fragment mem s_o now link p = ok (.Done, { s with host := host_eff, reasm := r3 }) := by
          rw [hfrag_prefix]; rewrite [hends, bind_ok]; change (if true = true then _ else _) = _
          simp only [↓reduceIte, lift, bind_ok]
          rewrite [hmark, bind_ok]; change (if false = true then _ else _) = _
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfree3, bind_ok]
        by_cases overlap : g.PartialOverlap q_base.fragments
        · exact fin ⟨.Done, { s with host := host_eff, reasm := r3 }, {
            run := hrun
            limit_last := rfl
            body := Or.inr (Or.inr (Or.inr ⟨rfl, heff_val, { q with reasm := qrRest }, {
              step := discard_overlap overlap, inv := hinv3, sent4_eq := rfl, errors6_eq := rfl
              idle := IpLayerId4.hostIds_idle rfl heff_ge }⟩)) }⟩
        · obtain ⟨q1x, hstep1x, hreasm, hdrop_lift⟩ := hstep1_drop overlap
          have hin : (k, r_new) ∈ q1x.reasm := by rw [hreasm]; exact hmem_qr1
          exact fin ⟨.Done, { s with host := host_eff, reasm := r3 }, {
            run := hrun
            limit_last := rfl
            body := Or.inr (Or.inl ⟨rfl, heff_val, q1x, IpLayerId4.hostIds host_eff, {
              step := hstep1x
              idle := IpLayerId4.hostIds_idle rfl heff_ge
              after := Or.inr ⟨[], _, .dropReasm4 k, { q with reasm := qrRest },
                .nil (IpLayerFrontFitting.not_ringRefuses_drop4 hin hk_v4 fun _ => ⟨.conflictingEcn hno_ecn⟩), {
                step := .inl (hdrop_lift _ hdrop_ev)
                ids := .still rfl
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
        have hgath2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase = .Gathering := by
          intro ssx hssx h0; rw [hss2, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; exact hgath0
        have htot_fit2 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r2.slots = ok ssx →
            ∀ (h : atIdx.val < ssx.val.length),
              (ssx.val[atIdx.val]'h).total = reasm.UNKNOWN ∨ endU.val ≤ (ssx.val[atIdx.val]'h).total.val := by
          intro ssx hssx h0; rw [hss2, Result.ok.injEq] at hssx; subst hssx; rw [hsl2_eq]; exact hend_le_tot1
        have hfit0 : g.finish ≤ r0.data_max.val := by rw [hg_finish, hend_eq, hdm0]; exact hfit_dm
        have halign0 := hrinv0.wf.dataMaxAligned
        have hwithin : ∀ n, q_base.last = some n → g.finish ≤ n := by
          intro n hn
          rcases htot0 with ⟨_, empty⟩ | ⟨known, total⟩
          · rw [empty] at hn; cases hn
          rw [hn] at total
          cases total
          rw [hg_finish]
          cases hm : h.more_fragments with
          | true => exact ((hm1_iff hm).1.mp rfl).resolve_left known
          | false => rw [((hm0_iff hm).1.mp rfl).1.resolve_left known]
        obtain ⟨placed, r3, hplace_post⟩ :=
          place_ipv4_spec mem r2 atIdx startU endU data bs0 hwf2
            (by rw [hcnt2, hcnt1]; exact hat_lt0) hend_eq
            (by rw [hdm2, hdm1, ← hg_finish]; exact hfit0) hbs2 hgath2 htot_fit2
        have hstart8 : startU.val % 8 = 0 := by omega
        by_cases rejected : placed = .Overlap
        · have branch := hplace_post.branch
          rw [rejected] at branch
          obtain ⟨overlap, same⟩ := fragment_placement_overlap branch (hdm2.trans hdm1) hend_eq
            hg_start hg_finish hfit0 halign0 hstart8 hwithin hG0 hss2 hbs2
          obtain ⟨r4, hfree4, hinv4⟩ := hinv_free_drop r2 hwf2 (hcnt2.trans hcnt1) (hdm2.trans hdm1)
            (hhold2.trans hhold1) (hmem2.trans hmem1) hss2_eq_all
          have hrun : v4.fragment mem s_o now link p = ok (.Done, { s with host := host_eff, reasm := r4 }) := by
            rw [hfrag_prefix]; rewrite [hends, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte, lift, bind_ok]
            rewrite [hmark, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            have run := hplace_post.run
            rw [rejected, same] at run
            rewrite [run, bind_ok]
            refine Library.bind_eq_ok.mpr ⟨true, rfl, ?_⟩
            simp only [↓reduceIte]
            rw [hfree4, bind_ok]
          exact fin ⟨.Done, { s with host := host_eff, reasm := r4 }, {
            run := hrun, limit_last := rfl
            body := Or.inr (Or.inr (Or.inr ⟨rfl, heff_val, { q with reasm := qrRest }, {
              step := discard_overlap overlap, inv := hinv4, sent4_eq := rfl, errors6_eq := rfl
              idle := IpLayerId4.hostIds_idle rfl heff_ge }⟩)) }⟩
        have hp : placed = .In := by
          cases placed with
          | In => rfl
          | Overlap => exact (rejected rfl).elim
        have hplace := hplace_post.run
        have hbranch := hplace_post.branch
        have ⟨hwf3, hcnt3, hdm3, hhold3, hearl3⟩ :
            ReasmWf mem r3 ∧ r3.count = r2.count ∧ r3.data_max = r2.data_max ∧
              r3.holding = r2.holding ∧ r3.earliest = r2.earliest := by
          cases hbranch with
          | repeated => exact ⟨hwf2, rfl, rfl, rfl, rfl⟩
          | tried _ post => exact ⟨post.wf, post.count_eq, post.data_max_eq, post.holding_eq, post.earliest_eq⟩
        obtain ⟨ss3, bs3, hsl3⟩ := hwf3.memSlices
        have hss3 := hsl3.slots_ref
        have hbs3 := hsl3.memory_ref
        obtain ⟨writes, hno_overlap, hkept, hss3l, hbs3l, hss3_s, hbs3_hd0, hbs3_dt0, hbs3_bk0, hbs3_ot0⟩ :=
          fragment_placement_in hbranch hp (hdm2.trans hdm1) hend_eq hg_start hg_finish hfit0 halign0
            hstart8 hwithin hG0 (fun h => by rw [hsl2_eq, hreach0]) hss2 hbs2 hss3 hbs3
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
              if writes = true ∧ startU.val ≤ pos ∧ pos < endU.val then data.val[pos - startU.val]?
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
            (f.more = false → r_new.last = some f.finish) :=
          v4_fragment_new_fragments c e4 e6 g4 g6 link p h startU hstart_eq data haligned
            endU hend_eq s hfit_dm atIdx r0 hdm0 ss0 hvl0 q_base hg_start hg_finish hg_more
            hg_ecn ss1 htot0 hfrags0 hm0_iff
        have hreach_new : newReach.val = r_new.reach := by
          rw [hnr_val, hreach0, ← hg_finish]; unfold Reassembly.reach; simp only [r_new, reach_append_singleton]
        have hlw_new : ∀ n, r_new.last = some n → ∃ f ∈ r_new.fragments, f.more = false ∧ f.finish = n :=
          piece_last (hmatch0.lastWitness hgath0) rfl rfl
        have hblks_new : ∀ b < r0.data_max.val / 8,
            bs3.val[slotBlocksOff r0.data_max.val atIdx.val + b]? = some 1#u8 ↔
              ∃ f ∈ r_new.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish :=
          piece_blocks rfl hg_start hg_finish hblks0 hbs3_bk
        have hdat_new : HoldsFirst bs3 (slotBase r0.data_max.val atIdx.val + 128) r_new.fragments :=
          piece_data hdat0 rfl hg_start hg_finish hg_bytes (fun f hf => (hfrags_new f hf).2.2.1) hkept hbs3_dt
        -- Helper: build `ReasmInv` when `r_cur` has slots `ss_c = ss0.set atIdx sl_c` (same phase/deadline as `ss0[atIdx]`)
        -- and memory `bs_c` unchanged on all `j ≠ atIdx`!
        have hmk_rinv : ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
              (ssc.val[atIdx.val]'h).turn = (ss0.val[atIdx.val]'hvl0).turn ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h) k r_new) →
            (∀ j, j ≠ atIdx.val → ∀ pos, slotBase r0.data_max.val j ≤ pos →
              pos < slotBase r0.data_max.val (j + 1) → bsc.val[pos]? = bs0.val[pos]?) →
            ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur q1.reasm :=
          v4_fragment_reasm_inv mem c e4 e6 g4 g6 link p h hcanon hkey_eq q atIdx r0 hat_lt0
            qr0 hrinv0 ss0 bs0 hss0 hcnt0_le (Nat.le_of_add_right_le hblen0) huniq0 hvl0 q_base hgath0 hkey0 hmem0' hqr1_pw hearl0
                hact_qr0
            hqr_act0
        -- Branch on `startU = 0#usize ∧ (ss3[atIdx]).head = 0#usize`!
        by_cases hfirst0 : startU = 0#usize ∧ (ss0.val[atIdx.val]'hvl0).head = 0#usize
        · -- Offset-zero fragment arriving for the FIRST time (`keep_headers` + `zero`/`cast`)!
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
            v4_fragment_keep_zero_spec mem c e4 e6 g4 g6 link p h hwf allowed haddr hhl htl hhl_tl hmf hfo hpr
              hsrc_nb hdst_nb data hdata_len hdata_w key hks_v hkd_v rfl rfl k hkey_eq r_new hrnew_z
              g (by rw [hg_ecn, htos]; rfl) (List.mem_append_right _ List.mem_cons_self)
              (by have := hstart_eq; rw [hstart0] at this; change 0 = 8 * _ at this; rw [hfo]; omega)
              hmf_t atIdx r0 r3 ss0 bs0 ss3 bs3
              hrinv0.wf.dataMaxAligned hvl0 hgath0 hkey0 hhd0_u hwf3
              (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
              (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1)) (hearl3.trans (hearl2.trans hearl1))
              (hhold3.trans (hhold2.trans hhold1))
              hss3 hbs3 hss3_len hbs3_len
              newTot ecn' newReach (by rw [hnr_val, hend_eq, hstart0]; simp) hss3_set hbs3_ot
              htot1 hreach_new hfrags_new hlw_new hblks_new hdat_new
              (piece_first (hG0.headless hqbase_znone) rfl hg_start0 hg_finish hg_bytes
                (fun pos _ => hkept pos (by rw [hstart0]; exact Nat.zero_le _))) hecn'_fold hecn'_nmix
              q_base hmatch0 (fun p hp => by cases p <;> first | exact rfl | (exfalso; revert hp; decide))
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
              (fun h => ⟨(hat5 h).1, (hat5 h).2.1, (hat5 h).2.2.1, (hat5 h).2.2.2, hmatch5 h⟩) hbs4_ot
          obtain ⟨a', s', hfinish⟩ :=
            v4_fragment_finish_spec mem c e4 e6 g4 g6 s q hinv eff t heff_val heff_ge heff_lt h key
              hks_v hkd_v rfl rfl k r_new atIdx r5 (by rw [hcnt5]; exact hat_lt0)
              (hcnt5.trans hcnt0) (hdm5.trans hdm0) (hhold5.trans hhold0)
              q1 hmem_qr1 hqr1_other rfl places hrinv5
              (fun ssc bsc hssc hbsc => by
                rw [hss5_ref, Result.ok.injEq] at hssc; subst hssc
                rw [hbs4, Result.ok.injEq] at hbsc; subst hbsc
                have hvl5 : atIdx.val < ss5.val.length := by simp only [Slice.length] at hss5_len; omega
                exact ⟨hvl5, (hat5 hvl5).1, (hat5 hvl5).2.2.1, by rw [hdm5]; exact hmatch5 hvl5⟩)
          have hfin_op := hfinish.run
          have hlim' := hfinish.limit_last
          have hres' := hfinish.outcome
          have hrun_full : v4.fragment mem s_o now link p = ok (a', s') := by
            rw [hfrag_prefix]
            rewrite [hends, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte, lift, bind_ok]
            rewrite [hmark, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            rewrite [hplace, bind_ok]
            rw [hp]
            refine Library.bind_eq_ok.mpr ⟨false, rfl, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [hstart0, ↓reduceIte]
            exact hstep_z a' s' (fun r_fin => do
              let b3 ← reasm.Reassembly.complete mem r_fin atIdx
              if b3 then v4.reassembled mem { s with host := host_eff, reasm := r_fin } eff atIdx
              else ok (fictionet_core.layer.Arrival.Done, ({ s with host := host_eff, reasm := r_fin } : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) hfin_op
          refine fin ⟨a', s', { run := hrun_full, limit_last := hlim', body := ?_ }⟩
          rcases hres' with ⟨rfl, hnow', hrest⟩ | ⟨rfl, hfh⟩
          · rcases hrest with ⟨hinv', hunf', hs4', he6', hidle⟩ | ⟨hfin, ag, qa, ev2, q2, aged, hquiet⟩
            · exact Or.inr (Or.inl ⟨rfl, hnow', q1, _, {
                step := hstep1 hno_overlap hunf'
                idle := hidle
                after := Or.inl ⟨hinv', hs4', he6', rfl⟩ }⟩)
            · exact Or.inr (Or.inl ⟨rfl, hnow', { q1 with held := some k }, _, {
                step := hstep1_held hno_overlap hfin
                idle := IpLayerId4.hostIds_idle (host' := host_eff) rfl heff_ge
                after := Or.inr ⟨ag, qa, ev2, q2, aged, hquiet⟩ }⟩)
          · obtain ⟨hhd⟩ := hfh.data
            have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
            have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
              have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
            have hr_eq : hhd.r = r_new :=
              pairwise_unique_val hqr1_pw hmem_hhd hmem_qr1
            exact Or.inr (Or.inr (Or.inl ⟨rfl, hfh.now_eq, { q1 with held := some k }, {
              step := hstep1_held hno_overlap ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩
              data := ⟨hhd⟩
              sent4_eq := hfh.sent4_eq
              errors6_eq := hfh.errors6_eq
              idle := hfh.idle }⟩))
        · -- Either `startU ≠ 0#usize` OR `ss0[atIdx].head ≠ 0#usize`: `r_new.zero = q_base.zero`!
          have hmatch3 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs3 atIdx.val (ss3.val[atIdx.val]'hvl3) k r_new :=
            .placed_nonfirst4 hrinv0.wf.dataMaxAligned hat_lt0 hsl0 hvl0 hgath0 hkey0 rfl
              ((show keyOf key = k from hkey_eq) ▸ hmatch0) hG0 hg_start hfirst0 hbs3_len hss3_set hbs3_hd r_new rfl htot1
              hreach_new hfrags_new hblks_new hdat_new
              hecn'_fold hecn'_nmix hlw_new hvl3
          have hrinv3 : ReasmInv mem (hostOf c e4 e6 g4 g6) r3 q1.reasm :=
            hmk_rinv r3 ss3 bs3 hwf3 (hcnt3.trans (hcnt2.trans hcnt1)) (hdm3.trans (hdm2.trans hdm1))
              (hearl3.trans (hearl2.trans hearl1)) hss3 hbs3 hss3_len hbs3_len
              (fun i hi hne => by simp only [hss3_set, List.getElem_set_ne (Ne.symm hne)])
              (fun h => ⟨by rw [hsl3_eq]; exact hgath0, by rw [hsl3_eq], by rw [hsl3_eq]; exact hkey0,
                by rw [hsl3_eq], hmatch3⟩)
              hbs3_ot
          obtain ⟨a', s', hfinish⟩ :=
            v4_fragment_finish_spec mem c e4 e6 g4 g6 s q hinv eff t heff_val heff_ge heff_lt h key
              hks_v hkd_v rfl rfl k r_new atIdx r3 (by rw [hcnt3, hcnt2, hcnt1]; exact hat_lt0)
              (hcnt3.trans (hcnt2.trans (hcnt1.trans hcnt0))) (hdm3.trans (hdm2.trans (hdm1.trans hdm0)))
              (hhold3.trans (hhold2.trans (hhold1.trans hhold0)))
              q1 hmem_qr1 hqr1_other rfl places hrinv3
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
            rewrite [hends, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte, lift, bind_ok]
            rewrite [hmark, bind_ok]; change (if true = true then _ else _) = _
            simp only [↓reduceIte]
            rewrite [hplace, bind_ok]
            rw [hp]
            refine Library.bind_eq_ok.mpr ⟨false, rfl, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hs0 : startU = 0#usize
            · have hhd_ne : (ss0.val[atIdx.val]'hvl0).head ≠ 0#usize := fun hh => hfirst0 ⟨hs0, hh⟩
              have hsl3_idx : Slice.index_usize ss3 atIdx = ok (ss3.val[atIdx.val]'hvl3) := by
                obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss3 atIdx (by simpa [Slice.length] using hvl3))
                rw [hx, hxv]
              have hsl3_hdne : (ss3.val[atIdx.val]'hvl3).head ≠ 0#usize := by rw [hsl3_eq]; exact hhd_ne
              simp only [hs0, ↓reduceIte]
              rewrite [hss3, bind_ok]; rewrite [hsl3_idx, bind_ok]
              simp only [hsl3_hdne, ↓reduceIte]; exact hfin_op
            · simp only [hs0, ↓reduceIte]; exact hfin_op
          refine fin ⟨a', s', { run := hrun_full, limit_last := hlim', body := ?_ }⟩
          rcases hres' with ⟨rfl, hnow', hrest⟩ | ⟨rfl, hfh⟩
          · rcases hrest with ⟨hinv', hunf', hs4', he6', hidle⟩ | ⟨hfin, ag, qa, ev2, q2, aged, hquiet⟩
            · exact Or.inr (Or.inl ⟨rfl, hnow', q1, _, {
                step := hstep1 hno_overlap hunf'
                idle := hidle
                after := Or.inl ⟨hinv', hs4', he6', rfl⟩ }⟩)
            · exact Or.inr (Or.inl ⟨rfl, hnow', { q1 with held := some k }, _, {
                step := hstep1_held hno_overlap hfin
                idle := IpLayerId4.hostIds_idle (host' := host_eff) rfl heff_ge
                after := Or.inr ⟨ag, qa, ev2, q2, aged, hquiet⟩ }⟩)
          · obtain ⟨hhd⟩ := hfh.data
            have hk_eq : hhd.k = k := (Option.some.inj hhd.heldEq).symm
            have hmem_hhd : (k, hhd.r) ∈ q1.reasm := by
              have hm := hhd.memQ; dsimp only at hm; rw [hk_eq] at hm; exact hm
            have hr_eq : hhd.r = r_new :=
              pairwise_unique_val hqr1_pw hmem_hhd hmem_qr1
            exact Or.inr (Or.inr (Or.inl ⟨rfl, hfh.now_eq, { q1 with held := some k }, {
              step := hstep1_held hno_overlap ⟨hhd.n, hhd.z, by rw [← hr_eq]; exact hhd.finished⟩
              data := ⟨hhd⟩
              sent4_eq := hfh.sent4_eq
              errors6_eq := hfh.errors6_eq
              idle := hfh.idle }⟩))

end IpLayerV4
