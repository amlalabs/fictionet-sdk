import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Icmp
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4IcmpEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragReasm
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

/-! Exact native IPv4 Redirect delivery after fragmented reassembly. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedReassembledV4Redirect

variable {R MB : Usize}

theorem IpNativeRoutedInv.with_reasm_eq {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig} (hto : ∀ k, timeout rCfg k = timeout (hostOf c e4 e6 g4 g6) k)
    (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly)) (hrinv : ReasmInv (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max) (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hto, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

/-- Outcome of `v4.reassembled` completing a fragmented IPv4 Redirect on `IpNativeRoutedInv`. -/
structure RoutedReassembledRedirectPost (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (t : Nat)
    (atIdx : Usize) (k : Key) (s' : StackDriven.IpState R MB) : Prop where
  run : v4.reassembled (ipMem R MB) s now atIdx = ok (.Done, s')
  state_fields : s' = { s with host := s'.host, reasm := s'.reasm }
  limit_last : s'.host.limit.last = s.host.limit.last
  now_kept : s'.host.now = s.host.now
  outcome :
    (∃ w link, s'.host = s.host ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k }
        (.completeReasm4 k w link .none) { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } ∧
      (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths → r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths)) ∨
    (∃ w link sender msg act st' owed' sgQuoted,
      RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with reasm := s'.reasm }
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } t w link sender msg s'.host act st' owed' sgQuoted ∧
      (q.owed = [] → Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sgQuoted none) ipChoices
        { q with held := some k } (.completeReasmIcmp4 t k w link .none act [])
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }) ∧
      (r4 = [] → sgQuoted = none ∧ Whole.Step (hostOf c e4 e6 g4 g6) ipChoices
        { q with held := some k } (.completeReasmIcmp4 t k w link .none act [])
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }))

/-- Packet and slot witnesses read from the actual accepted native reassembly. -/
def RoutedReassembledRedirectPacket (cfg : HostConfig) (q : Whole.State) (k : Key)
    (w : List UInt8) (link : StackBoundary.LinkCast) (sg : Option U32) : Prop :=
  ∃ r n z body code,
    (k, r) ∈ q.reasm ∧ (∃ src dst protocol id, k = .v4 src dst protocol id) ∧
    Finished r n z ∧ FitsReassembly4 cfg q.reassembly_data4 z.header.length n ∧
    Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
    w = reassembledEcn4 z.header n code ++ body ∧ (link != .unicast) = z.linkGroup ∧
    v4Protocol w = 1 ∧ Accepted4 (hostConfigWithStatic cfg sg none) w link ipChoices.timestampOption ∧
    RecvIcmp4 (hostConfigWithStatic cfg sg none) w link .none ipChoices.timestampOption

/-- Exact silent completion or the packet and handler witnesses for the
reassembled Redirect's active branch. -/
def RoutedReassembledRedirectEvidence (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (k : Key)
    (s' : StackDriven.IpState R MB) : Prop :=
  (∃ w link, s'.host = s.host ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k }
      (.completeReasm4 k w link .none) { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }) ∨
  ∃ w link sender msg act paths owed sg,
    RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with reasm := s'.reasm }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } t w link sender msg s'.host act paths owed sg ∧
    RoutedReassembledRedirectPacket (hostOf c e4 e6 g4 g6) q k w link sg

/-- Native completion preserves packet witnesses independently of the legacy
step's conditions on installed routes and owed frames. -/
theorem native_v4_reassembled_redirect_routed_with_packet {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig} (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (now : U64) (t : Nat) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4) (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm) (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN) (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (hredir_full : ∀ ecnVal,
      let body0 := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      let full := reassembledEcn4 z.header body0.length ecnVal ++ body0
      v4Protocol full = 1 ∧ 8 ≤ (payload4 full).length ∧ ChecksumVerifies (payload4 full) ∧ byteAt (payload4 full) 0 = 5) :
    ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' ∧
      RoutedReassembledRedirectEvidence c e4 e6 r4 r6 g4 g6 s q t k s' := by
  let mem := ipMem R MB; let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hinv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hreasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl; rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 _; rw [hss, Result.ok.injEq] at hss0; subst hss0; change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, hmut_post⟩ := reasm_unit_mut_spec mem s.reasm atIdx hreasm.wf hat hnf_sl ss bs hss hbs
  have hu_val := hmut_post.val_eq; have hu_len := hmut_post.len_eq
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl; rw [hsl1] at hu_val hu_len
  simp only [show sl.total ≠ reasm.UNKNOWN from htot_ne, ↓reduceIte] at hu_val hu_len
  have hk_v4 : ∃ sv dv pr i, k = .v4 sv dv pr i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv4] at hk; exact ⟨_, _, _, _, hk⟩
  have hG := hmatch.gathering hgath
  obtain ⟨_, _, hlg_eq, hv4_m⟩ := hG.zero_kept z hfin.2.2; rw [hv4] at hv4_m
  obtain ⟨hsh_w, h20, h60, _, _, _, _, _, _, _, _, _, _, _, _, hecn_first⟩ := hv4_m
  change 20 ≤ sl.head.val at h20; change sl.head.val ≤ 60 at h60
  have hwf_s := hreasm.wf; obtain ⟨ss0, bs0, hsl0⟩ := hwf_s.memSlices
  have hss0 := hsl0.slots_ref; have hbs0 := hsl0.memory_ref
  rw [hss, Result.ok.injEq] at hss0; subst hss0; rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := fun heq => by
    have hh := (hsl0.held_iff atIdx.val hat).mpr heq.symm; change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hreasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hreasm.pairwise k
  have htot_le : sl.total.val ≤ s.reasm.data_max.val :=
    ((hsl0.slot_wf atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)).resolve_left htot_ne |>.2
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hsl0.memory_fit
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  have hunit_app : wire unit.val = z.header ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs, wire_append, hsh_w]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hsh_w; rw [wire_length] at this; unfold slotHeadBytes at this; rw [List.slice_length] at this
    change min (bs.val.length - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val))
      (slotBase s.reasm.data_max.val atIdx.val + 128 - (slotBase s.reasm.data_max.val atIdx.val + 128 - sl.head.val)) = z.header.length at this; omega
  have hbody_len : body.length = sl.total.val := hreasm_body.1
  have hwire_len : z.header.length + sl.total.val ≤ 65535 := by have := hwf_s.dataMaxBound; omega
  obtain ⟨b1, hb1, hb1v⟩ := slice_idx_ok unit 1#usize 1 rfl (by omega)
  have hfirst_in : b1.val % 4 ∈ r.fragments.map Fragment.ecn := by
    have h1 : byteAt (wire unit.val) 1 = b1.val := by
      rw [hb1v]; unfold byteAt wire; simp [List.getElem?_eq_getElem (show 1 < unit.val.length by show 1 < unit.length; omega)]
    rw [hunit_app] at h1; unfold byteAt at h1; rw [List.getElem?_append_left (by omega)] at h1; rw [← h1]; exact hecn_first
  obtain ⟨ecn, hecn_op, hecn_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn b1 hG.ecn_eq hfirst_in (fun ⟨h0, h3⟩ => by
    have hbit0 : sl.ecn.val.testBit 0 = true := by rw [hG.ecn_eq, testBit_fold]; simp [h0]
    have hbit3 : sl.ecn.val.testBit 3 = true := by rw [hG.ecn_eq, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.testBit_and]; rcases j with _ | _ | _ | _ | j
      · simp [hbit0]
      · simp [show (9 : Nat).testBit 1 = false by decide]
      · simp [show (9 : Nat).testBit 2 = false by decide]
      · simp [hbit3]
      · have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
    exact hG.ecn_no_mix h9)
  obtain ⟨unit1, hrejoin⟩ := ipv4_rejoin_eq_reassembledEcn4 unit sl.head ecn z.header body hunit_app hzh_len h20 h60 (by omega) hecn_rfc.1
  have hfull_eq := hrejoin.bytes; rw [hbody_len] at hfull_eq
  have hrf := hredir_full ecn.val; dsimp only at hrf; rw [← hrejoin.bytes] at hrf
  obtain ⟨hp1v, h8, hcv, ht5⟩ := hrf
  have hfit_lim : FitsReassembly4 (hostOf c e4 e6 g4 g6) q.reassembly_data4 z.header.length sl.total.val := by
    unfold FitsReassembly4; rw [hinv.reassemblyData4]; exact ⟨htot_le, hwire_len⟩
  let r_mut := backU unit1
  obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ :=
    hmut_post.write_back unit1 hrejoin.length_eq
  obtain ⟨ou, hheld_op, hheld_post⟩ := v4_held_native_spec c e4 e6 g4 g6 s.host hinv.cfgEq hinv.cfgOk hinv.anyIpOff
    s4 hs4 hs4le hs4eq hinv.groups4Len hinv.groups4Take sl.cast unit1 hrejoin.whole
  have hprefix := IpEffect.reassembled_eq mem s now atIdx hslot hmut_post.ok_eq hb1 hecn_op hrejoin.run (r_mut := r_mut) rfl hunit_m hheld_op
  have hou_none : ou = none := by
    cases ou with | none => rfl | some u =>
      exfalso; rcases hheld_post.handed_up with ⟨hne, _⟩ | herr; · exact hne hp1v
      · obtain ⟨_, hrecv, ⟨_, _, rfl, _⟩, _⟩ := herr.error; obtain ⟨hf⟩ := hrecv.error_fields
        have heq4 := hf.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
  subst hou_none
  obtain ⟨ss', bs'0, hsl'⟩ := hwf_m.memSlices
  have hss'_eq : ss' = ss := Result.ok_injective (hsl'.slots_ref.symm.trans (by rw [hslots_m]; exact hss))
  have hbs'_eq : bs'0 = bs_m := Result.ok_injective (hsl'.memory_ref.symm.trans hbs_m); subst ss'; subst bs'0
  obtain ⟨r1, hfree_post⟩ := reasm_free_other_spec mem rCfg r_mut qrRest atIdx hwf_m.laws
    hwf_m.dataMaxBound hwf_m.dataMaxAligned hwf_m.holdingBound (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hpw_rest
    ⟨ss, bs_m, by rw [hslots_m]; exact hss, hbs_m, hsl'.count_le, hsl'.memory_fit, hsl'.slot_wf,
      fun i hi _ => hsl'.held_iff i hi, hsl'.keys_distinct,
      fun i hi hilen hne hact => by
        rw [hcnt_m] at hi; obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := fun heq =>
          hsl0.keys_distinct i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
            (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm_m]; have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0,
      fun k0 q0 hm0 => by
        simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
        refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm_m]; have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          have := hsl0.memory_fit; simp only [Slice.length] at this; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) this
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0⟩
  have hc1 : r1.count = s.reasm.count := hfree_post.count_eq.trans hcnt_m
  have hd1 : r1.data_max = s.reasm.data_max := hfree_post.data_max_eq.trans hdm_m
  have hh1 : r1.holding = r1.count := by rw [hfree_post.holding_eq, hhold_m, hc1]; exact hinv.holdNone
  have hinv_drop : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } :=
    hinv.with_reasm_eq hto r1 qrRest hfree_post.inv hc1 hd1 (by rw [hh1, hc1, ← hinv.holdNone])
      (fun k0 r0 hm => hinv.sound k0 r0 (List.mem_filter.mp hm).1)
      (fun a b c d r0 hm => hinv.v4Live a b c d r0 (List.mem_filter.mp hm).1)
  have hfree := hfree_post.ok_eq
  have hdrop_none : ¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) →
      v4.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) →
      ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' ∧
        RoutedReassembledRedirectEvidence c e4 e6 r4 r6 g4 g6 s q t k s' := fun hna hrun => by
    have hstep_n : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.completeReasm4 k (wire unit1.val) (castOf sl.cast) .none) { q with reasm := qrRest } :=
      StepCompleteReasm4Facts.step {
        r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
        finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
        link_group := hlg_eq.symm, recv := fun h => hna h.1, not_accepted_icmp := fun h => hna h.2
        state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn] }
    exact ⟨{ s with reasm := r1 }, {
      run := hrun, state_fields := rfl, limit_last := rfl, now_kept := rfl
      outcome := Or.inl ⟨wire unit1.val, castOf sl.cast, rfl,
        IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_n, hinv_drop, id⟩ },
      Or.inl ⟨wire unit1.val, castOf sl.cast, rfl, IpLayerRuns.step_completeReasm4_held hinv.heldNone hstep_n⟩⟩
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit1)
  cases ot with
  | none =>
    exact hdrop_none (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)
      (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hot, bind_ok, r_mut, hfree])
  | some h1 =>
    have htk1 : TakenPost _ _ := htaken
    have hwf1 := htk1.well_formed; have hclean1 := htk1.clean; have hmean1_ex := htk1.meaning
    have hhl1 := htk1.header_len_eq; have htl1 := htk1.total_len_eq
    have hpr1 := htk1.protocol_eq; have hsrc1 := htk1.source_eq; have hdst1 := htk1.destination_eq
    have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    have hp1 : h1.protocol = 1#u8 := UScalar.eq_of_val_eq (hpr1.trans hp1v)
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c1280 e4 e6 g4 g6 hok1280 s.host s4 hs4 hs4le hs4eq
        hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq])
        h1.source h1.destination sl.cast)
    have haddr_iff := addressed4_iff_spec c1280 e4 e6 g4 g6 hok1280 (wire unit1.val) hwf1.1
      h1.source h1.destination hsrc1 hdst1 sl.cast
    rw [← hac_eq] at haddr_iff
    have hmtu_addr := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 g4 g6 (wire unit1.val) (castOf sl.cast)
    by_cases hac_not : ac = .Not
    · exact hdrop_none (fun hacc => haddr_iff.1.mpr (hmtu_addr.mpr hacc.2.2.1) hac_not)
        (by rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hot, bind_ok, hicmp_n, hp1, hac, hac_not, IpEffect.castNot, r_mut, hfree])
    · have haddr1 : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := hmtu_addr.mp (haddr_iff.1.mp hac_not)
      have hacc1 : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit1.val) (castOf sl.cast) := ⟨hwf1, hrejoin.whole, haddr1, hclean1⟩
      have hhl_tl1 : h1.header_len.val ≤ h1.total_len.val := by rw [hhl1, htl1]; exact hwf1.fields.header_le_total
      have htl_le1 : h1.total_len.val ≤ unit1.length := by have := hwf1.fields.total_le_len; rw [wire_length] at this; rw [htl1]; exact this
      obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit1
            { start := h1.header_len, «end» := h1.total_len } ⦃ sl0 =>
            sl0.val = unit1.val.slice h1.header_len.val h1.total_len.val ∧
            sl0.length = h1.total_len.val - h1.header_len.val ⦄ by step as ⟨sl0, h1s, h2s⟩; exact ⟨h1s, h2s⟩)
      have hmsg_w : wire msg.val = payload4 (wire unit1.val) := by
        rw [hmsg_eq, hhl1, htl1]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
      have hmsg_wlen : (payload4 (wire unit1.val)).length = msg.length := by rw [← hmsg_w, wire_length]
      have h8m : 8 ≤ msg.length := by omega
      obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
      have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit1.val)) := by rw [← hmsg_w]; exact hcsum_iff
      have hcsum0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
      have hmatch_not : IpEffect.castNot ac = ok false := by cases ac <;> first | exact absurd rfl hac_not | rfl
      have hok_mc_t : ((Slice.len msg >= 8#usize) && (csum = 0#u16)) = true := by
        simp [show Slice.len msg >= 8#usize from by show 8 ≤ msg.length; omega, hcsum0]
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      obtain ⟨code, hcode_op, _⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire unit1.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      have hk5 : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
      have hb3_eval : IpEffect.castOurs ac = ok (decide (ac = .Ours)) := by cases ac <;> simp [IpEffect.castOurs]
      have hcond8_f : (((kind = 8#u8) && (code = 0#u8)) && decide (ac = .Ours)) = false := by simp [hk5]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean1_ex
      obtain ⟨h', act, st', owed', sg4, hred⟩ :=
        native_v4_handle_redirect_routed hinv_drop hns (wire unit1.val) hwf1 hrejoin.whole hclean1 hp1v
          (castOf sl.cast) haddr1 d_m hdm hdm_pay h1.source hsrc1 msg hmsg_w h8m hcv ht5 t
      have hrun_red : v4.reassembled mem s now atIdx = ok (.Done, { s with host := h', reasm := r1 }) := by
        have hrr : v4.handle_redirect mem s.host h1.source msg = ok h' := hred.run
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hot, bind_ok, hicmp_n, hp1, hac, hmatch_not, hmsg_op, hcsum_op, hok_mc_t,
          hkind_op, hcode_op, hb3_eval, hcond8_f]
        simp only [hk5, ↓reduceIte, bind_ok, r_mut, hfree]; rw [hrr, bind_ok]
      have hri_none : ∀ sg0, RecvIcmp4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) (wire unit1.val) (castOf sl.cast) .none :=
        fun _ => RecvIcmp4QuotedFields.none_of fun hq => by
          have heq4 := hq.error_quote; rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
      have hstep_mk : ∀ sg0, Whole.Rerouted (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) st' q.owed owed' →
          Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) ipChoices t q.paths (wire unit1.val) (castOf sl.cast) act [] st' →
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg0 none) ipChoices { q with held := some k }
            (.completeReasmIcmp4 t k (wire unit1.val) (castOf sl.cast) .none act [])
            { q with paths := st', owed := owed', reasm := qrRest } := fun sg0 hrer hans =>
        IpLayerRuns.step_completeReasmIcmp4_held hinv.heldNone (StepCompleteReasmIcmp4Facts.step {
          r := r, n := sl.total.val, z := z, body := body, code := ecn.val, mem := hmem, key_v4 := hk_v4
          finished := hfin, fits := hfit_lim, reassembles := hreasm_body, ecn := hecn_rfc, full_eq := hfull_eq
          link_group := hlg_eq.symm, icmp_protocol := hp1v, accepted := hacc1, recv_icmp := hri_none sg0
          paths := st', owed' := owed', answer := hans, rerouted := hrer
          state_eq := by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn, RfcFormIpReading.ipHostChoices] })
      exact ⟨{ s with host := h', reasm := r1 }, {
        run := hrun_red, state_fields := rfl, limit_last := hred.limit_last, now_kept := hred.now_kept
        outcome := Or.inr ⟨wire unit1.val, castOf sl.cast, h1.source, msg, act, st', owed', sg4, hred,
          fun hq => hstep_mk sg4 (hred.rerouted_empty_owed hq).2 hred.answer,
          fun hr4 => by obtain ⟨hsg, hrer⟩ := hred.rerouted_empty_r4 hr4; subst hsg; exact ⟨rfl, hstep_mk none hrer hred.answer⟩⟩ },
        Or.inr ⟨wire unit1.val, castOf sl.cast, h1.source, msg, act, st', owed', sg4, hred,
          r, sl.total.val, z, body, ecn.val, hmem, hk_v4, hfin, hfit_lim, hreasm_body, hecn_rfc,
          hfull_eq, hlg_eq.symm, hp1v, hacc1, hri_none sg4⟩⟩

/-- Native `v4.reassembled` completing a fragmented IPv4 Redirect on `IpNativeRoutedInv`
without `redirGw4` or `noRedir4`, supporting nonempty `q.owed` and eviction rerouting. -/
theorem native_v4_reassembled_redirect_routed {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig} (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (now : U64) (t : Nat) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4) (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm) (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN) (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (hredir_full : ∀ ecnVal,
      let body0 := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      let full := reassembledEcn4 z.header body0.length ecnVal ++ body0
      v4Protocol full = 1 ∧ 8 ≤ (payload4 full).length ∧ ChecksumVerifies (payload4 full) ∧ byteAt (payload4 full) 0 = 5) :
    ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' := by
  obtain ⟨s', post, _⟩ := native_v4_reassembled_redirect_routed_with_packet
    hinv hns hto hreasm now t atIdx hat ss bs hss hbs hvl hgath hv4 k r z hmem hmatch
    htot_ne hfin hreasm_body hredir_full
  exact ⟨s', post⟩

/-- Empty-route (`r4 = []`) projection recovering `V4ReassembledNativePost`. -/
theorem RoutedReassembledRedirectPost.toNative_of_empty_r4 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState R MB}
    {q : Whole.State} {now : U64} {t : Nat} {atIdx : Usize} {k : Key} {s' : StackDriven.IpState R MB}
    (post : RoutedReassembledRedirectPost c e4 e6 [] r6 g4 g6 s q now t atIdx k s') :
    V4ReassembledNativePost c e4 e6 [] r6 g4 g6 s q now t atIdx k .Done s' where
  run := post.run; limit_last := post.limit_last; now_kept := post.now_kept
  outcome := Or.inr ⟨rfl, by
    rcases post.outcome with ⟨w, link, _, hstep, hinv, hns⟩ | ⟨w, link, _, _, act, st', owed', sg, hred, _, hr4⟩
    · exact ⟨.completeReasm4 k w link .none, none, { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) },
        { not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := (fun _ h => by cases h), step := hstep
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inl ⟨rfl, rfl⟩
          inv := hinv.toNative_of_empty_r4, no_stale := hns, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl }⟩
    · obtain ⟨hsg, hstep⟩ := hr4 rfl; subst hsg
      exact ⟨.completeReasmIcmp4 t k w link .none act [], none,
        { q with paths := st', owed := owed', reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) },
        { not_reconfig := by simp [Whole.Ev.Reconfig], route_ok := (fun _ h => by cases h), step := hstep
          below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_ok := Or.inr rfl
          inv := by have hi := hred.inv.toNative_of_empty_r4; simpa only [← post.state_fields] using hi, no_stale := hred.no_stale, sent4_eq := rfl, errors6_eq := rfl, reasm_eq := rfl }⟩⟩

end RoutedReassembledV4Redirect

#print axioms IpNativeRoutedInv.with_reasm_eq
#print axioms native_v4_reassembled_redirect_routed_with_packet
#print axioms native_v4_reassembled_redirect_routed
#print axioms RoutedReassembledRedirectPost.toNative_of_empty_r4

end StackGlue.Poll
