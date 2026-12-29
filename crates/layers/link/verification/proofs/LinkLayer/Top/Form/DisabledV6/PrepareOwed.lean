import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.Arrive
import LinkLayer.Top.Form.FirstSolicit

/-! # `prepare` on Ethernet under MTU 1280, with a frame held back or an ARP reply owed -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.prepare` postcondition shape for `DisabledV6EthConfigRel c₀`. -/
abbrev DisabledV6EthConfigPreparePost (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) (now : U64) : Prop :=
  ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
    DisabledV6EthConfigRel c₀ s' (l ++ es) h ∧
    (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
    (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
      hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
      (∀ f : fictionet_interface_datagrams.SendRefusal,
        ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
      (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
        Machines.Calls.DeferredThen (linkConfigRfc c₀) _root_.Link.Calls.linkReading
          (DisabledV6EthConfigRel c₀) s'' (l ++ es) es' h hd.requested now ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting)) ∧
    (o = none →
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
      ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
        (∀ w : U64, lm.layer.wake s' = ok w → (linkConfigRfc c₀).clock l now < w.val →
          ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l now)) ∧
        ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
          (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
          (linkConfigRfc c₀).Finished (l ++ es))) ∧
    ∀ e ∈ es, ¬ e.IsSetting

/-- Held-deferral (`deferredAt s1.deferred s1.now = true`) branch of `MeetsRfc.prepare`. -/
theorem disabledV6EthConfigRel_prepare_held {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs : LinkConfigState} {now : U64}
    {es_t : List _root_.Link.Calls.Ev} {q1 : _root_.Link.Calls.State}
    (body : DisabledV6EthConfigRelBody c₀ s l h cs)
    (now1 : U64) (s1 : lm.State)
    (hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (hrun_t : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_t q1)
    (hsil_t : ∀ e ∈ es_t,
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down e = [] ∧
      ((_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
        (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some now1.val))
    (inv1 : DisabledV6EthInv (effectiveConfig c₀ cs) s1 q1)
    (hsettle : LinkEffect.PrepareSettle lm.mem s now s1 s1 s1)
    (hnot_due : ¬ (s1.now ≥ s1.due))
    (hheld : LinkEffect.deferredAt s1.deferred s1.now = true) :
    DisabledV6EthConfigPreparePost c₀ s l h now := by
  let c := effectiveConfig c₀ cs
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs body.inv now
  have hprep : lm.layer.prepare s now = ok (none, s1) :=
    (LinkEffect.prepare_effect lm.mem s now _ s1).mpr (.held hsettle hheld (by
      by_cases hz : s1.owed_len = 0#usize
      · exact .idle hz hnot_due
      · exact .owed hz))
  have body1 : DisabledV6EthConfigRelBody c₀ s1 (l ++ es_t.map LinkConfigEv.normal) h { cs with state := q1 } := by
    simpa only [List.append_nil] using body.extend_normal hrun_t (xs := [])
      (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
      (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
      (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
      (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1) inv1
  have hat1 : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) (es_t.map LinkConfigEv.normal) :=
    disabledV6EthConfig_at_map_normal fun e he t' ht' => by
      rw [hclk_eq, ← hnow1_val]
      have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
      rcases (hsil_t e he).2.2.2.2 with hnone | hsome
      · rw [hnone] at ht0; cases ht0
      · rw [hsome] at ht0; exact Option.some.inj ht0.symm
  refine ⟨none, s1, es_t.map LinkConfigEv.normal, hprep, ⟨{ cs with state := q1 }, body1⟩, hat1,
    (fun _ hc => by cases hc), ?_, linkConfigKept_quiet_no_setting body.kept body1.kept (by simp)⟩
  intro _
  refine ⟨disabledV6EthConfig_onTime body1.runs body1.inv _ _,
    fun _ => ⟨fun _ _ _ => linkConfig_not_due_without_ipv6 body1.runs body1.inv,
          fun w hw hw_max _ => ?_⟩⟩
  have hw_eq := LinkEffect.wake_max_plain lm.mem hw hw_max
  unfold LinkEffect.plainWake at hw_eq
  have hup0 : s1.owed_up_len = 0#usize := by
    by_contra hne
    have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
    simp only [decide_eq_true hpos, Bool.or_true, ↓reduceIte] at hw_eq
    have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
  have h0_1 : s1.owed_len = 0#usize := by
    by_contra hne
    have hpos : s1.owed_len > 0#usize := by have : s1.owed_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
    simp only [decide_eq_true hpos, Bool.true_or, ↓reduceIte] at hw_eq
    have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
  have hq_owed_nil : q1.arp.owed = [] := by
    have hrel_a := inv1.shadow.owed_arp_rel
    rw [show (shadowLink s1).owed_len = 0#usize from h0_1] at hrel_a
    simp [ringElems, owedArps] at hrel_a; exact hrel_a
  have hq_up_nil : q1.nd.owedUp = [] := by
    change (shadowState q1).nd.owedUp = []
    rw [inv1.shadow.owed_up_eq, show (shadowLink s1).owed_up_len = 0#usize from hup0]
    simp [ringElems]
  exact ⟨{ cs with state := q1 }, body1.runs, ⟨⟨hq_owed_nil, inv1.fresh⟩, hq_up_nil, inv1.q_missed_false,
    fun hc => by rw [inv1.q_ipv6_disabled] at hc; cases hc⟩⟩

/-- Non-empty ARP reply queue (`s1.owed_len ≠ 0#usize`) branch of `MeetsRfc.prepare`. -/
theorem disabledV6EthConfigRel_prepare_owed {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    {cs : LinkConfigState} {now : U64}
    {es_t : List _root_.Link.Calls.Ev} {q1 : _root_.Link.Calls.State}
    (body : DisabledV6EthConfigRelBody c₀ s l h cs)
    (now1 : U64) (s1 : lm.State)
    (hs1_now : s1.now = now1)
    (hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (hlt_max : now1.val < U64.max)
    (hrun_t : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_t q1)
    (hsil_t : ∀ e ∈ es_t,
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up e = [] ∧
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down e = [] ∧
      ((_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
        (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some now1.val))
    (inv1 : DisabledV6EthInv (effectiveConfig c₀ cs) s1 q1)
    (hsettle : LinkEffect.PrepareSettle lm.mem s now s1 s1 s1)
    (hdef : LinkEffect.deferredAt s1.deferred s1.now = false)
    (h0 : s1.owed_len ≠ 0#usize) :
    DisabledV6EthConfigPreparePost c₀ s l h now := by
  let c := effectiveConfig c₀ cs
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs body.inv now
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have hpos : 0 < s1.owed_len.val := by have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
  let idx := s1.owed_start
  have idxBelowCapacity : idx.val < 8 := inv1.shadow.owed_start_lt
  obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
    (Slice.index_usize_spec s1.owed.to_slice idx
      (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using idxBelowCapacity))
  have hidxv : idx.val = (s1.owed_start.val + 0) % 8 := by simp [idx, Nat.mod_eq_of_lt idxBelowCapacity]
  have hitem_mem := ring_at_mem (k := 0#usize) hpos hidxv hitem
  cases hitem_c : item with
  | Nd out_nd => rw [hitem_c] at hitem_mem; exact absurd hitem_mem (inv1.nd_empty.owed_no_nd out_nd)
  | Arp arp =>
    obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) (.Arp arp)
    have hn60 : n_len = MIN_FRAME := UScalar.eq_of_val_eq (by rw [post_len.arp_len arp rfl, h60])
    subst hn60
    have hprep : lm.layer.prepare s now = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s1) :=
      (LinkEffect.prepare_effect lm.mem s now _ s1).mpr
        (.owed hsettle hdef h0 (mem_owed_ref s1.owed) (by rw [← hitem_c]; exact hitem) post_len.run)
    have body1 : DisabledV6EthConfigRelBody c₀ s1 (l ++ es_t.map LinkConfigEv.normal) h { cs with state := q1 } := by
      simpa only [List.append_nil] using body.extend_normal hrun_t (xs := [])
        (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
        (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
        (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
        (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1) inv1
    have hat1 : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) (es_t.map LinkConfigEv.normal) :=
      disabledV6EthConfig_at_map_normal fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
        · rw [hnone] at ht0; cases ht0
        · rw [hsome] at ht0; exact Option.some.inj ht0.symm
    obtain ⟨item_p, s2, post_pop⟩ := pop_owed_spec s1 0#usize inv1.shadow.owed_start_lt inv1.shadow.owed_len_le hpos
    have hring_cons_p : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
        item_p :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := by
      have hsp := post_pop.split; have hrg := post_pop.ring
      simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append] at hsp hrg
      rw [hrg]; exact hsp
    have hitem_p_eq : item_p = .Arp arp := by
      have hlt8 : (s1.owed_start.val + 0) % 8 < s1.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
      have hidx_eq : idx.val = (s1.owed_start.val + 0) % 8 := by simpa using hidxv
      have hget : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[0]? = some (.Arp arp) := by
        simp only [ringElems, List.getElem?_map, List.getElem?_range hpos, Option.map_some, List.getD_eq_getElem _ _ hlt8]
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
        rw [ok.injEq] at hitem; rw [hitem, hitem_c]
      rw [hring_cons_p] at hget; simp at hget; exact hget
    subst hitem_p_eq
    have hring_cons : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
        Owed.Arp arp :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := hring_cons_p
    have hno_nd2 : ∀ out, Owed.Nd out ∉ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := fun out hout =>
      inv1.nd_empty.owed_no_nd out (by rw [hring_cons]; exact List.mem_cons_of_mem _ hout)
    have hrel_arp : List.Forall₂ (ArpOwedRel (s1.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) q1.arp.owed :=
      inv1.shadow.owed_arp_rel
    rw [show owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
        arp :: owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) by rw [hring_cons]; rfl] at hrel_arp
    cases hq_ow : q1.arp.owed with
    | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
    | cons o_arp rest_arp =>
      rw [hq_ow] at hrel_arp
      cases hrel_arp with
      | cons hrel_o hrel_rest =>
        let q2 : _root_.Link.Calls.State := { q1 with arp := { q1.arp with owed := rest_arp } }
        have hs2_f := post_pop.frame
        have hsh2_f : shadowLink s2 = { shadowLink s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } := by
          rw [hs2_f]; rfl
        have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
          rw [hsh2_f]
          have hnds2 : owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) = [] := by
            unfold owedNds; rw [List.filterMap_eq_nil_iff]
            intro it hm; cases it with | Arp _ => rfl | Nd o => exact absurd hm (hno_nd2 o)
          exact LinkStateFrame.inv_frame inv1.shadow [.owed, .owedStart, .owedLen] [.arpOwed]
            (by frame_same) (by frame_same)
            (by
              state_frame_rest
              case owedStartLt => exact post_pop.owed_start_lt
              case owedLenLe =>
                dsimp only; have h1 := post_pop.owed_len_dec
                have h2 : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le; omega
              case owedArpRel => exact hrel_rest
              case owedNdRel =>
                exact ⟨[], [], by simp [q2, shadowState, inv1.nd_empty.q_owedNa_nil], by simp, by
                  change List.Forall₂ _ (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) []
                  rw [hnds2]; exact .nil⟩
              case deferredNowFresh =>
                refine deferredNowFresh_of_sublist inv1.shadow.deferred_now_fresh rfl rfl rfl fun out hout => ?_
                change out ∈ owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) at hout
                rw [hnds2] at hout; cases hout)
        have hcap2 : ResolutionCapacity (shadowLink s2) :=
          inv1.cap.frame (by rw [hsh2_f]) (by rw [hsh2_f]) (by rw [hsh2_f]) (by rw [hsh2_f])
        have inv2 : DisabledV6EthInv c s2 q2 :=
          mk_disabled_inv inv1 (by rw [hs2_f]) (by rw [hs2_f]) (by rw [hs2_f])
            (by rw [hs2_f, hs1_now]; exact hlt_max) hno_nd2
            inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
            inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
            inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
            inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil hsh_inv2 hcap2 inv1.fresh
        have hnot_gt : ¬ (callNow now > s1.now) := by
          intro hgt; have hlt : s1.now.val < (callNow now).val := hgt; rw [hs1_now, callNow_val] at hlt; omega
        have hno_adv : Link.advance lm.mem s1 now = ok s1 := by rw [advance_spec, ite_eq_right hnot_gt]
        have hemit_any : ∀ (out : Slice U8), out.length = 60 →
            ∃ out' r, ArpReplyStepPost (shadowLink s1) arp o_arp out out' r ∧
              lm.layer.emit s1 now out = ok (s2, out') := by
          intro out hout60
          obtain ⟨out', r, post_rep⟩ := arp_reply_step inv1.shadow arp o_arp hrel_o out hout60
          refine ⟨out', r, post_rep, ?_⟩
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s1 now out = _
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          rw [hno_adv, Std.bind_ok, ite_eq_right h0, post_pop.run, Std.bind_ok]
          simp only [uncurry_apply_pair]
          have hwr_eq : Link.write_arp lm.mem s2 arp out = Link.write_arp lm.mem (shadowLink s1) arp out := by rw [hs2_f]; rfl
          rw [hwr_eq, post_rep.run, Std.bind_ok]
        refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s1, es_t.map LinkConfigEv.normal, hprep,
          ⟨{ cs with state := q1 }, body1⟩, hat1, ?_, (fun hc => by cases hc), linkConfigKept_quiet_no_setting body.kept body1.kept (by simp)⟩
        intro hd hhd; cases hhd
        refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabledV6EthConfig_onTime body1.runs body1.inv _ _, ?_, ?_,
          disabledV6EthConfigRel_deferred _ (by rw [hs1_now]; exact hnow_le_now1) ⟨{ cs with state := q1 }, body1⟩⟩
        · intro out hout_len
          obtain ⟨out', r, post_rep, hemit_real⟩ := hemit_any out (by rw [h60] at hout_len; exact hout_len)
          have hst_rep : _root_.Link.Calls.Step c q1 (.station (.reply r (out'.val.map _root_.Link.ofWire))) q2 :=
            LinkStep.station_iff.mpr ⟨q2.arp, q1.nd.missedDeadline,
              { station := ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
          have body2 := body1.extend_normal (runs_single hst_rep) (xs := [.down (.unit () out'.val)])
            (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading]) inv2
            (.inr (by simp [PlainFrame]))
          exact ⟨s2, out', [.normal (.station (.reply r (out'.val.map _root_.Link.ofWire)))], hemit_real,
            by dsimp only; rw [h60]; exact post_rep.out_len, ⟨{ cs with state := q2 }, body2⟩,
            (fun e he t' ht' => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht'),
            disabledV6EthConfig_onTime body2.runs body2.inv _ _, linkConfigKept_logs_no_setting body1.kept body2.kept (by simp) (by simp)⟩
        · intro f
          obtain ⟨s_scr, _, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; omega)
          obtain ⟨out', r, post_rep, hemit_scr⟩ := hemit_any s_scr (by rw [hscr_len, h60])
          have hemit_s1_now : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s1 s1.now s_scr = ok (s2, out') := by
            change lm.layer.emit s1 s1.now s_scr = ok (s2, out')
            rw [LinkLayerTop.emit_eq_at_now s1 now (by rw [hs1_now]; exact hnow_le_now1) s_scr]; exact hemit_scr
          have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
            have hsz : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
              simp [Slice.len, Array.val_to_slice, Array.repeat_val]
            change MIN_FRAME.val ≤ (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val; omega
          have huns_real : lm.layer.unsent s1 now f = ok s2 := by
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s1 now f = _
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
            rw [hno_adv, Std.bind_ok, ite_eq_right h0]
            unfold Link.drop_unsent
            rw [ite_eq_right h0, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c, post_len.run, Std.bind_ok]
            simp only [lift, Std.bind_ok, ite_eq_left hle_scr, hscr, uncurry_apply_pair, hemit_s1_now]
          let ev := _root_.Link.Calls.Ev.deviceRefusedOwn (readSendRefusal f) (.reply r (out'.val.map _root_.Link.ofWire))
          have hst_drop : _root_.Link.Calls.Step c q1 ev q2 :=
            ⟨q2.arp, q1.nd.missedDeadline, ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, rfl, by cases q1; rfl, inv1.shadow.bareIp_false⟩
          have body2 := body1.extend_normal (runs_single hst_drop) (xs := [.down (.request ()), .unsent f])
            (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading]; cases f <;> rfl)
            (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading]) inv2
          exact ⟨s2, [.normal ev], huns_real, ⟨{ cs with state := q2 }, body2⟩,
            (fun e he t' ht' => by simp at he; subst he; simp [ev, linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.OwnRefused.time] at ht'),
            disabledV6EthConfig_onTime body2.runs body2.inv _ _, linkConfigKept_logs_no_setting body1.kept body2.kept (by simp) (by simp)⟩

end LinkLayerForm
