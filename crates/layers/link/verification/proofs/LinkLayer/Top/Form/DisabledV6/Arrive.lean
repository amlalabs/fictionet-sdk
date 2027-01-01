import LinkLayer.Top.Form.Leaves
import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Step.DisabledV6Eth.Arrive
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.Calls

/-! # `arrive` and `deferred` on Ethernet under MTU 1280 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Ethernet with IPv6 disabled keeps both ARP facts in the receive log it chooses. -/
theorem disabledV6EthConfigRel_arrive_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : DisabledV6EthConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, (a ≠ .Held → DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
          (fun _ _ => True) (DisabledV6EthConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          (∀ e ∈ es', ¬ e.IsSetting) ∧
          (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es'))) ∧
        (∀ e ∈ es, ¬ e.IsSetting) ∧
        (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es))) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
        (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkLeaves c₀ (l ++ es) (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ e ∈ es, ¬ e.IsSetting) ∧
        (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)))) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : DisabledV6EthInv c s cs.state := body.inv
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, timeOnly⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs inv now
  have hlim : ¬ Slice.len below.bytes > s.receive_limit := Nat.not_lt.mpr fits
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := .Ethernet } = s := by cases s; simp only at hm_eth; subst hm_eth; rfl
  obtain ⟨tickTable, tickAsked, _, _⟩ := LinkLayerState.OnlyTime.arp_record timeOnly.1 hrun_t
  have tickTableHeld (pairs : LinkArpTableHeld c₀ s l) :
      ∀ entry ∈ q1.arp.table, ArpEntryHasRow s1 entry := by
    have covered := inv.shadow.arp_table_held_of_fresh_sublist
      (recorded := pairs.read body.runs) (returned := inv1.shadow) rfl rfl tickTable inv1.fresh hlt_max
    exact covered
  have tickRequests (requests : LinkArpRequestsRecorded c₀ s l) : ArpRequestsRecorded s1 q1 := by
    intro row member at_ stamp
    rw [tickAsked]
    exact requests.read body.runs row member at_ stamp
  have tickRecord {suffix : List LinkConfigEv}
      (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ suffix) { cs with state := q1 })
      (record : LinkArpRecord c₀ s l) : LinkArpRecord c₀ s1 (l ++ suffix) :=
    ⟨⟨_, runs, tickTableHeld record.1⟩, ⟨_, runs, tickRequests record.2⟩⟩
  let raw := below.bytes.val.map _root_.Link.ofWire
  have hfinish_same : ∀ (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device)
      (ev : _root_.Link.Calls.Ev),
      lm.takes.arrive s now below = ok (a, s1) →
      (a = .Done ∨ ∃ x, a = .Up x) →
      _root_.Link.Calls.Step c q1 ev q1 →
      (_root_.Link.Calls.rfc c).below ev = [.frame raw] →
      (_root_.Link.Calls.rfc c).above ev = [] →
      List.Forall₂ _root_.Link.Calls.linkReading.up (match a with | .Up x => [Machines.Calls.Told.record x] | _ => []) ((_root_.Link.Calls.rfc c).up ev) →
      (_root_.Link.Calls.rfc c).down ev = [] →
      ((_root_.Link.Calls.rfc c).time ev = none ∨ (_root_.Link.Calls.rfc c).time ev = some now1.val) →
      PlainFrame ev →
      ∃ a' s', lm.takes.arrive s now below = ok (a', s') ∧
        Machines.Calls.Hands (fun _ _ => True) below a' ∧
        ((∃ es, (a' ≠ .Held → DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (a' = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
            (fun _ _ => True) (DisabledV6EthConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
          (∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
            DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            (∀ e ∈ es', ¬ e.IsSetting) ∧
            (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es'))) ∧
          (∀ e ∈ es, ¬ e.IsSetting) ∧
          (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es))) ∨
         (a' = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
          (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          ∃ es, LinkLeaves c₀ (l ++ es) (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) l es
            ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
          (∀ e ∈ es, ¬ e.IsSetting) ∧
          (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)))) := by
    intro a ev harr ha_cases hst hbe hae hue hde hte typed
    have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
    have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
    have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
    have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
    have body2 := body.extend_normal (.snoc hrun_t hst)
      (xs := .below below :: Machines.Calls.answer a)
      (by rw [List.flatMap_append, ht_b, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe]
          rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by rw [List.flatMap_append, ht_a, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hae]
          rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact hue)
      (by rw [List.flatMap_append, ht_d, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hde]
          rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact .nil) inv1
      (.inr fun e there => (List.mem_append.mp there).elim (fun first => plainFrame_of_silent (hsil_t e first).1 (hsil_t e first).2.2.2.1)
        fun last => List.mem_singleton.mp last ▸ typed)
    refine ⟨a, s1, harr, by cases a <;> trivial, Or.inl ⟨(es_t ++ [ev]).map LinkConfigEv.normal,
      (fun _ => ⟨{ cs with state := q1 }, body2⟩),
      (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht0; cases ht0
          · rw [hsome] at ht0; exact Option.some.inj ht0.symm
        · simp at h2; subst h2
          rcases hte with hnone | hsome
          · rw [hnone] at ht0; cases ht0
          · rw [hsome] at ht0; exact Option.some.inj ht0.symm),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _,
      (fun hheld => by rcases ha_cases with h' | ⟨_, h'⟩ <;> rw [h'] at hheld <;> cases hheld),
      (fun x ha_up why _ => by
        subst ha_up
        obtain ⟨next, tail, run, there, at_, time, ordinary, table, requests⟩ :=
          disabledV6EthConfigRel_refused_with_arp_record now why ⟨{ cs with state := q1 }, body2⟩
        exact ⟨next, tail, run, there, at_, time, ordinary, fun record => ⟨table record.1, requests record.2⟩⟩), linkConfigKept_logs_no_setting body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩) (linkUncalled_arrived below a), tickRecord body2.runs⟩⟩
  obtain ⟨_, hlong⟩ := LinkEffect.longestAt_ok lm.mem s1 below.bytes
    (by have := inv.device_mtu_lt; show s.device_mtu.val ≤ 65535; omega)
  have hadv_c : Link.advance lm.mem { s with medium := .Ethernet } (callNow now) = ok s1 := by
    rw [hs_eth, advance_spec, callNow_callNow]
  obtain ⟨decOut, hdisp, hdec_rfc, hbounds⟩ :=
    LinkLayerNdBridge.arrive_decoded s s1 now (callNow now) below
      (LinkLayerState.call_time_eq now) hm_eth hadv_c hlim hlong
  obtain ⟨E, hE⟩ : ∃ E, lm.takes.arrive s now below = E := ⟨_, rfl⟩
  rw [hE] at hdisp
  cases decOut with
  | Err err =>
    have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
      cases hdisp; exact hE
    let err' : _root_.Link.Eth.Error :=
      match err with
      | .TooShort => .tooShort | .TooLong => .tooLong
      | .UndefinedLengthType => .undefinedLengthType | .LengthMismatch => .lengthMismatch
      | .ReservedVid => .reservedVid
    have hrec_err : _root_.Link.Eth.Receives raw (.error err') := by cases err <;> exact hdec_rfc
    have hst : _root_.Link.Calls.Step c q1 (.station (.bad raw err')) q1 :=
      LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
        { station := ⟨hrec_err, rfl⟩, missed := rfl, next := by cases q1; rfl,
          ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
    exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
  | Ok frame =>
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination, src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hf_rec : _root_.Link.Eth.Receives raw (.ok f) := hdec_rfc
    have hdone_drop :
        lm.takes.arrive s now below = ok (.Done, s1) →
        _root_.Link.Eth.HandsUp c.station.recog f none →
        (∀ x, _root_.Link.Arp.ofFrame f = some x → ¬ c.station.recog.Recognizes f.dst) →
        ∃ a' s', lm.takes.arrive s now below = ok (a', s') ∧
          Machines.Calls.Hands (fun _ _ => True) below a' ∧
          ((∃ es, (a' ≠ .Held → DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            (a' = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
              (fun _ _ => True) (DisabledV6EthConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
            (∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
              DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
              (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
                ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
              (∀ e ∈ es', ¬ e.IsSetting) ∧
              (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es'))) ∧
            (∀ e ∈ es, ¬ e.IsSetting) ∧
            (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es))) ∨
           (a' = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
            (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
            ∃ es, LinkLeaves c₀ (l ++ es) (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
            DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) l es
              ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
            (∀ e ∈ es, ¬ e.IsSetting) ∧
            (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)))) := by
      intro harr hhands_none harp_not_rec
      by_cases hv6 : ∃ data, f.payload = .typed etherTypeIPv6 data
      · have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
          ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
        exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
      · cases hof : _root_.Link.Arp.ofFrame f with
        | some x =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, ⟨x, hof⟩, Or.inl (harp_not_rec x hof), rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
        | none =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, hof, hhands_none, rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ heq => by
                  cases heq; exact ⟨fun ⟨_, _, _, _, _, d, hfd, _⟩ => hv6 ⟨d, hfd⟩, Or.inr hv6⟩),
                medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
    by_cases htag_some : LinkEthDecode.onVlan frame.tag = true
    · have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
        cases hdisp with
        | typed untagged => rw [untagged] at htag_some; cases htag_some
        | _ => exact hE
      have hftag_ne : ¬ f.NoVlan := fun off => by
        rw [LinkEthDecode.noVlan_iff.mp off] at htag_some; cases htag_some
      exact hdone_drop harr (by unfold _root_.Link.Eth.HandsUp; simp [hftag_ne])
        (fun x hof => by simp [_root_.Link.Arp.ofFrame, hftag_ne] at hof)
    · have hftag0 : f.NoVlan := LinkEthDecode.noVlan_iff.mpr (Bool.eq_false_iff.mpr htag_some)
      obtain ⟨cast, cast_of_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
      have hcast_ok := cast_of_post.run; have hcast_eq := cast_of_post.read_cast; have huni_iff := cast_of_post.unicast_iff
      by_cases hother : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hother
        have hcast_u : cast = .Unicast := by cases hcg : cast <;> simp [hcg, LinkLayerEthArrive.isGroupCast] at hother ⊢
        have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
          cases hdisp with
          | typed _ casting mine =>
            rw [hcast_ok, ok.injEq] at casting
            subst casting
            exact absurd (by rw [mine hcast_u]) hother.2
          | _ => exact hE
        have hnot_grp : _root_.Link.Eth.isGroup (macOf frame.destination) = false := huni_iff.mp hcast_u
        have hnot_rec : ¬ c.station.recog.Recognizes f.dst := by
          intro hrec
          rcases (LinkLayerEthArrive.recognizes_iff_of_stateInv inv1.shadow frame.destination).mp hrec with hg | heq
          · rw [hnot_grp] at hg; cases hg
          · exact hother.2 heq
        exact hdone_drop harr (LinkLayerEthArrive.handsUp_unrecognized hnot_rec) (fun _ _ => hnot_rec)
      · have hother_f : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = false :=
          Bool.eq_false_iff.mpr hother
        have hnot_other : ∀ {r}, cast_of frame.destination = ok .Unicast →
            frame.destination ≠ s1.address → lm.takes.arrive s now below = r := by
          intro r unicast away
          rw [hcast_ok, ok.injEq] at unicast
          subst unicast
          have differ : frame.destination.val ≠ s1.address.val := fun h => away (Std.Array.ext _ _ h)
          exact (hother (by simp [LinkLayerEthArrive.isGroupCast, differ])).elim
        have hrecog : c.station.recog.Recognizes f.dst := by
          apply (LinkLayerEthArrive.recognizes_iff_of_stateInv inv1.shadow frame.destination).mpr
          cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
          | true => exact Or.inl rfl
          | false =>
            right; by_contra hne; apply hother
            simp only [huni_iff.mpr hg, LinkLayerEthArrive.isGroupCast, Bool.not_false, Bool.true_and, decide_eq_true_eq]
            exact hne
        cases hpl : frame.payload with
        | Llc sp =>
          have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
            cases hdisp with
            | typed _ _ _ typed => rw [hpl] at typed; cases typed
            | _ => exact hE
          have hf_llc : f.payload = .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by simp [f, hpl]
          cases harpf : _root_.Link.Arp.ofFrame f with
          | none =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, harpf, LinkLayerEthArrive.handsUp_llc_none hf_llc, rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ heq => by
                    cases heq; exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_llc hf_llc hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_llc] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
          | some x =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
        | Typed kind span =>
          obtain ⟨hb1_le, hb2_le⟩ := hbounds frame kind span rfl hpl
          obtain ⟨sub, hsub_ok, hsub_val⟩ := LinkLayerEthArrive.eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
          have hf_pay' : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by simp [f, hpl, hsub_val]
          have harr_client : lm.takes.arrive s now below = Link.client lm.mem s1 frame.source kind cast sub := by
            cases hdisp with
            | tagged tag => exact absurd tag htag_some
            | other _ unicast away => exact hnot_other unicast away
            | llc _ _ _ llc => rw [hpl] at llc; cases llc
            | typed _ casting _ typed =>
              rw [hcast_ok, ok.injEq] at casting
              subst casting
              rw [hpl] at typed
              cases typed
              rw [hE, hsub_ok, Std.bind_tc_ok]
          obtain ⟨own, hown_ok, hown_iff⟩ := LinkLayerEthArrive.sent_here_spec s1 frame.source kind cast
          by_cases hown_t : own = true
          · have hsent := hown_iff.mp hown_t
            have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
              rw [harr_client]; unfold Link.client; rw [hown_ok, Std.bind_ok, hown_t]; simp only [↓reduceIte]
            have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
              rw [hf_pay', hsent.2.1, LinkLayerEthArrive.ipv4_val]
            have hownf : _root_.Link.Eth.OwnMulticast c.station.recog f :=
              (LinkLayerEthArrive.ownMulticast_iff inv1.shadow rfl rfl hcast_eq hf_pay').mpr hsent
            have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_v4 (by decide),
                    LinkLayerEthArrive.handsUp_own hownf, rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ heq => by
                    cases heq; exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
          · have hown_f : own = false := Bool.eq_false_iff.mpr hown_t
            have hnot_own : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f := fun ho =>
              hown_t (hown_iff.mpr ((LinkLayerEthArrive.ownMulticast_iff inv1.shadow rfl rfl hcast_eq hf_pay').mp ho))
            obtain ⟨o_in, input_of_post⟩ := LinkLayerEthArrive.input_of_spec kind cast sub
            have ho_in := input_of_post.run; have ho4 := input_of_post.ipv4
            have ho6 := input_of_post.ipv6; have ho_none := input_of_post.other
            by_cases hk4 : kind = IPV4
            · have hne6 : kind ≠ IPV6 := fun h => by have := hk4.symm.trans h; simp [IPV4, IPV6] at this
              have harr : lm.takes.arrive s now below = ok (.Up (.Packet (.Ipv4 sub cast)), s1) := by
                rw [harr_client]; unfold Link.client
                rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho4 hk4]
                simp only [Bool.false_eq_true, hne6, ↓reduceIte]
              have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by
                rw [hf_pay', hk4, LinkLayerEthArrive.ipv4_val]
              have hst : _root_.Link.Calls.Step c q1
                  (.station (.ip raw f (some (LinkLayerState.readIpInput (.Ipv4 sub cast))))) q1 :=
                LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                  { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_v4 (by decide),
                      LinkLayerEthArrive.handsUp_typed_ipv4 hrecog hftag0 hnot_own hf_v4 hcast_eq, rfl⟩,
                    missed := rfl, next := by cases q1; rfl,
                    ip_not_nd := (fun _ _ _ heq => by
                      cases heq; exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                        Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                    medium := Or.inr inv1.shadow.bareIp_false }⟩
              exact hfinish_same (.Up (.Packet (.Ipv4 sub cast))) _ harr (Or.inr ⟨_, rfl⟩) hst rfl rfl
                (.cons (by cases cast <;> rfl) .nil) rfl (Or.inl rfl) hf_v4
            · by_cases hk6 : kind = IPV6
              · have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
                  rw [harr_client]; unfold Link.client
                  rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho6 hk6]
                  simp only [Bool.false_eq_true, hk6, ↓reduceIte]; rw [inv1.ipv6_disabled_true, Std.bind_ok]
                  simp only [↓reduceIte]
                have hv6 : ∃ d, f.payload = .typed etherTypeIPv6 d :=
                  ⟨sub.val.map _root_.Link.ofWire, by rw [hf_pay', hk6, LinkLayerEthArrive.ipv6_val]⟩
                have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
                  ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
                exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial
              · by_cases hka : kind = ARP
                · have hf_pay_arp : f.payload = .typed etherTypeArp (sub.val.map _root_.Link.ofWire) := by
                    rw [hf_pay', hka, LinkLayerEthArrive.arp_val]
                  have hnot_due : ¬ (s1.now ≥ s1.due) := by
                    change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
                    intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; have hlt' : now1.val < U64.max := hlt_max; rw [u64_max_val] at hge'; omega
                  -- Pruning leaves the ARP queue as it is.
                  have hpr : discovery.Link.prune_owed lm.mem s1 s1.now = ok s1 :=
                    prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd
                  have settle : LinkEffect.arpSettle s1 = ok s1 := by
                    simp only [LinkEffect.arpSettle, ite_eq_right hnot_due, Std.bind_ok, hpr, ite_self]
                  by_cases unread : LinkEffect.ArpUnread s1 sub
                  · have queueFull : s1.owed_len = 8#usize := unread.1
                    have hfull : s1.owed_len.val = 8 := congrArg UScalar.val queueFull
                    have hpos_o : s1.owed_len > 0#usize := by change (0 : Nat) < s1.owed_len.val; omega
                    have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte, LinkEffect.arp_frame_unread settle unread, Std.bind_ok]
                    have howes : Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now := by
                      have startBelowCapacity : s1.owed_start.val < 8 := inv1.shadow.owed_start_lt
                      obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
                        (Slice.index_usize_spec s1.owed.to_slice s1.owed_start
                          (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using startBelowCapacity))
                      obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) item
                      have hsettle : LinkEffect.PrepareSettle lm.mem s now s1 s1 s1 :=
                        { advance := hadv, timers := .early hnot_due, prune := .owed hpos_o hpr }
                      have notEmpty : s1.owed_len ≠ 0#usize := by rw [queueFull]; decide
                      by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
                      · exact Or.inr (LinkLayerNdBridge.heldBack_of_settle hsettle (by omega) startBelowCapacity)
                      have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
                      exact Or.inl ⟨{ len := n_len, requested := (), least := 0#usize }, s1,
                        (LinkEffect.prepare_effect lm.mem s now _ s1).mpr
                          (.owed hsettle hdef notEmpty (mem_owed_ref s1.owed) hitem post_len.run)⟩
                    have hctrl : (linkConfigRfc c₀).controlOnly l
                        (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) :=
                      Or.inl ⟨f, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩
                    have body1 := body.extend_normal hrun_t (xs := [.offered below])
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1]; exact .nil)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1]; exact .nil) inv1
                    have noPlace := LinkLayerAsks.noPlaceFor inv1.shadow
                      (LinkLayerAsks.asks_of_asked_by inv1.shadow hf_rec hftag0 hf_pay_arp unread.2)
                    exact ⟨.Done, s1, harr, trivial, Or.inr ⟨rfl, howes, hctrl, es_t.map LinkConfigEv.normal,
                      .of_runs body1.runs (fun _ => inv1.nd_empty.q_owedNa_nil)
                        (hfull ▸ noPlace),
                      ⟨{ cs with state := q1 }, body1⟩,
                      (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
                        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
                        · rw [hnone] at ht0; cases ht0
                        · rw [hsome] at ht0; exact Option.some.inj ht0.symm),
                      disabledV6EthConfig_onTime body1.runs body1.inv _ _, linkConfigKept_logs_no_setting body.kept body1.kept (by simp) (by simp), tickRecord body1.runs⟩⟩
                  · obtain ⟨s2_sh, observed, mid, forgot, q2_sh, beforeForget, post_arp,
                        suffix, heldPairs, removed, _⟩ :=
                      arp_spec_kept inv1.shadow raw f sub hf_rec hrecog hftag0 hf_pay_arp unread
                    let s2 : lm.State := withMtu s.device_mtu s2_sh
                    obtain ⟨harp_real, hd2, hnd2, hdue2, hnow2, hou2, hous2, houl2, hno_nd2⟩ :=
                      arp_withMtu s.device_mtu (shadowLink s1) s1.now sub s2_sh post_arp.run
                    rw [withMtu_withMtu, withMtu_self inv1.s_link_mtu] at harp_real
                    have hsh_s2 : shadowLink s2 = s2_sh := by
                      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
                      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
                    have midNotice : mid.nd.owedUp = q1.nd.owedUp := by
                      change mid.nd.owedUp = (shadowState q1).nd.owedUp
                      rw [beforeForget.inv.owed_up_eq, inv1.shadow.owed_up_eq, hou2, hous2, houl2]
                    obtain ⟨realObserved, hrun_arp, realBelow, realAbove, realUp, realDown, ht_arp'⟩ :=
                      project_arp_runs_with_forget (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
                        beforeForget.above_out beforeForget.up_out
                        (fun e he => by
                          by_cases hbe : (_root_.Link.Calls.rfc (shadowCfg c)).below e = []
                          · exact Or.inl hbe
                          · right
                            have hmem_e : ∀ b0 ∈ (_root_.Link.Calls.rfc (shadowCfg c)).below e, b0 = .frame raw := by
                              intro b0 hb0
                              have h1 : b0 ∈ observed.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below := List.mem_flatMap.mpr ⟨e, he, hb0⟩
                              rw [beforeForget.below_out, List.mem_singleton] at h1; exact h1
                            have hlen_le1 : ((_root_.Link.Calls.rfc (shadowCfg c)).below e).length ≤ 1 := by
                              cases e
                              case station se => cases se <;> exact Nat.le_of_ble_eq_true rfl
                              all_goals exact Nat.le_of_ble_eq_true rfl
                            cases hbl : (_root_.Link.Calls.rfc (shadowCfg c)).below e with
                            | nil => exact absurd hbl hbe
                            | cons b0 rest =>
                              have hrest : rest = [] := by rw [hbl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                              subst hrest; have hb0 := hmem_e b0 (by rw [hbl]; exact List.mem_cons_self); subst hb0
                              exact ⟨raw, f, rfl, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩)
                        (fun e he => Or.inl (List.flatMap_eq_nil_iff.mp beforeForget.down_out e he))
                        (by rw [midNotice, List.drop_length]; simp) beforeForget.runs suffix
                        (fun e member => by
                          obtain ⟨entry, _, _, same⟩ := removed e member
                          exact ⟨entry.1, entry.2, same⟩)
                    let es_arp' := realObserved ++ forgot
                    have hb_arp' : es_arp'.flatMap (_root_.Link.Calls.rfc c).below =
                        (observed ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below := realBelow
                    have ha_arp' : es_arp'.flatMap (_root_.Link.Calls.rfc c).above = [] := realAbove
                    have hu_arp' : es_arp'.flatMap (_root_.Link.Calls.rfc c).up = [] := realUp
                    have hd_arp' : es_arp'.flatMap (_root_.Link.Calls.rfc c).down =
                        (observed ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down := realDown
                    let q2 : _root_.Link.Calls.State := { q2_sh with nd := { q1.nd with owedUp := q2_sh.nd.owedUp } }
                    have hne2 : NdEmpty s2 q2 :=
                      { due_max := by dsimp only [s2, withMtu]; rw [hdue2]; exact inv1.nd_empty.due_max
                        own_len_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.own_len_zero
                        cache_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.cache_empty
                        routers_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.routers_empty
                        router_told_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.router_told_zero
                        router_next_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.router_next_zero
                        enabled_no := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.enabled_no
                        solicit_at_max := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.solicit_at_max
                        owed_no_nd := hno_nd2 inv1.nd_empty.owed_no_nd inv1.shadow.owed_start_lt inv1.shadow.owed_len_le
                        q_own_nil := inv1.nd_empty.q_own_nil
                        q_dups_nil := by
                          cases hd : q2_sh.dups with
                          | nil => rfl
                          | cons x _ =>
                            exfalso
                            obtain ⟨o, ho, -⟩ := (post_arp.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                            have h0 : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
                            simp [h0] at ho
                        q_cache_none := inv1.nd_empty.q_cache_none, q_routers_none := inv1.nd_empty.q_routers_none
                        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil, q_owedNs_nil := inv1.nd_empty.q_owedNs_nil
                        q_enabled_none := inv1.nd_empty.q_enabled_none, q_rs_nil := inv1.nd_empty.q_rs_nil }
                    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
                      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
                      rw [hsh_s2, hq2_eq]
                      exact stateInv_replace_nd inv1.shadow post_arp.inv hnd2 hnow2
                        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
                        (LinkLayerProgress.runs_keeps_deferrals post_arp.runs
                          (LinkLayerProgress.no_deferred_of_flatMap_below post_arp.below_out (by simp)))
                    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, hclk_fl, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl, -⟩ :=
                      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
                    have hcap2 : ResolutionCapacity (shadowLink s2) := by
                      rw [hsh_s2]
                      exact (LinkLayerResCap.arp_preserves_resCapInv
                        ⟨inv1.cap, inv1.shadow.cache_nodup, inv1.shadow.notice_places.room⟩ post_arp.run).1
                    have hs2_nd_arp : s2.nd = s1.nd := by
                      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
                      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
                      rw [h1, hnd2, h2]; have hlm := inv.s_link_mtu; dsimp only [s1]
                      generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
                    have inv2 : DisabledV6EthInv c s2 q2_fl :=
                      mk_disabled_inv inv1 rfl hs2_nd_arp hdue2 (by dsimp only [s2, withMtu]; rw [hnow2]; exact hlt_max)
                        hne2.owed_no_nd (by rw [hnd2_fl]; exact inv1.q_link_mtu)
                        (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled) (by rw [hnd2_fl]; exact inv1.q_missed_false)
                        (by rw [hnd2_fl]; exact hne2.q_own_nil) (by rw [hdups2_fl]; exact hne2.q_dups_nil)
                        (by rw [hnd2_fl]; exact hne2.q_cache_none) (by rw [hnd2_fl]; exact hne2.q_routers_none)
                        (by rw [hnd2_fl]; exact hne2.q_owedNa_nil) (by rw [hnd2_fl]; exact hne2.q_owedNs_nil)
                        (by rw [hnd2_fl]; exact hne2.q_enabled_none) (by rw [hnd2_fl]; exact hne2.q_rs_nil)
                        inv2_sh' hcap2 hfresh_fl
                    have harr : lm.takes.arrive s now below = ok (.Done, s2) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte]
                      rw [LinkEffect.arp_frame_read settle (asked_by_total inv1.shadow sub) unread, harp_real, Std.bind_ok]
                    have hrun_es := runs_append (runs_append hrun_t hrun_arp) hrun_fl
                    have body2 := body.extend_normal hrun_es (xs := .below below :: Machines.Calls.answer .Done)
                      (by
                        have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
                        have hf_b : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
                        change ((es_t ++ es_arp') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).below = _
                        simp only [List.flatMap_append, ht_b, hb_arp', hf_b, post_arp.below_out, List.nil_append, List.append_nil]
                        rfl)
                      (by
                        have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
                        have hf_a : es_fl.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).above_nil
                        change ((es_t ++ es_arp') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).above = _
                        simp only [List.flatMap_append, ht_a, ha_arp', hf_a, List.append_nil]
                        rfl)
                      (by
                        have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
                        have hf_u : es_fl.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).up_nil
                        change List.Forall₂ _ _ (((es_t ++ es_arp') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).up)
                        simp only [List.flatMap_append, ht_u, hu_arp', hf_u, List.append_nil]
                        exact .nil)
                      (by
                        have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
                        have hf_d : es_fl.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil
                        change List.Forall₂ _ _ (((es_t ++ es_arp') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).down)
                        simp only [List.flatMap_append, ht_d, hd_arp', hf_d, post_arp.down_out, List.append_nil]
                        exact .nil) inv2
                      (.inr (plainFrame_of_frame hf_rec hf_pay_arp hrun_es (fun x took => by
                        have silent_t : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
                        have silent_fl : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
                        rw [List.flatMap_append, List.flatMap_append, silent_t, hb_arp', silent_fl, post_arp.below_out] at took
                        simpa using took) (by
                        rw [List.flatMap_append, List.flatMap_append, hd_arp', post_arp.down_out,
                          List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1,
                          List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil]; rfl)))
                    obtain ⟨_, flushAsked, flushTable⟩ := LinkNoHangs.runs_arp_record hrun_fl
                      (fun event member =>
                        let quiet := hsil_fl event member
                        ⟨quiet.below_nil, quiet.above_nil, quiet.up_nil, quiet.down_nil, .inr quiet.time_eq⟩)
                    have recordAfter (record : LinkArpRecord c₀ s l) :
                        LinkArpRecord c₀ s2 (l ++ (es_t ++ es_arp' ++ es_fl).map .normal) := by
                      refine ⟨⟨_, body2.runs, fun entry member => heldPairs entry (flushTable.subset member)⟩,
                        ⟨_, body2.runs, fun row member at_ stamp => ?_⟩⟩
                      rw [flushAsked]
                      exact post_arp.requests_recorded (tickRequests record.2) row member at_ stamp
                    refine ⟨.Done, s2, harr, trivial, Or.inl ⟨(es_t ++ es_arp' ++ es_fl).map LinkConfigEv.normal,
                      (fun _ => ⟨{ cs with state := q2_fl }, body2⟩),
                      (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
                        rcases List.mem_append.mp he with h1 | h3
                        · rcases List.mem_append.mp h1 with h1a | h2
                          · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
                            · rw [hnone] at ht0; cases ht0
                            · rw [hsome] at ht0; exact Option.some.inj ht0.symm
                          · obtain ⟨e0, he0, hte0, -⟩ := ht_arp' e h2
                            rw [hte0] at ht0
                            rcases post_arp.time_ok e0 he0 with hnone | hsome
                            · rw [hnone] at ht0; cases ht0
                            · rw [hsome] at ht0; exact Option.some.inj ht0.symm
                        · have ht_fl := (hsil_fl e h3).time_eq
                          rw [ht_fl] at ht0
                          have hclk2 : q2.arp.clock = now1.val := by
                            have hce := hsh_inv2.clock_eq; change q2.arp.clock = s2.now.val at hce
                            rw [hce]; dsimp only [s2, withMtu]; rw [hnow2]; rfl
                          rw [hclk2] at ht0; exact Option.some.inj ht0.symm),
                      disabledV6EthConfig_onTime body2.runs body2.inv _ _,
                      (fun hc => by cases hc), (fun _ hc => by cases hc), linkConfigKept_logs_no_setting body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩) (linkUncalled_arrived below .Done), recordAfter⟩⟩
                · have harr : lm.takes.arrive s now below = ok (.Done, s1) := by
                    rw [harr_client]; unfold Link.client
                    rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]; simp [hka]
                  have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h => hk4 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv4_val]))
                  have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h => hk6 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv6_val]))
                  have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h => hka (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.arp_val]))
                  have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
                    LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                      { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_pay' hnearp_v,
                          LinkLayerEthArrive.handsUp_typed_other hf_pay' hne4_v hne6_v, rfl⟩,
                        missed := rfl, next := by cases q1; rfl,
                        ip_not_nd := (fun _ _ _ heq => by
                          cases heq; exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_pay' hne6_v hnd,
                            Or.inr (fun ⟨_, hd⟩ => hne6_v (by rw [hf_pay'] at hd; exact (Payload.typed.inj hd).1))⟩),
                        medium := Or.inr inv1.shadow.bareIp_false }⟩
                  exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl) trivial

/-- `MeetsRfc.arrive` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_arrive {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : DisabledV6EthConfigRel c₀ s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', lm.takes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, (a ≠ .Held → DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen lm.takes (linkConfigRfc c₀)
          (fun _ _ => True) (DisabledV6EthConfigRel c₀) s' (l ++ es) (h ++ [.below below]) now) ∧
        (∀ x, a = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
        ∀ e ∈ es, ¬ e.IsSetting) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now) ∧
        (linkConfigRfc c₀).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, LinkLeaves c₀ (l ++ es) (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.offered below]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        ∀ e ∈ es, ¬ e.IsSetting)) := by
  obtain ⟨answer, returned, run, hands, took | left⟩ :=
    disabledV6EthConfigRel_arrive_with_arp_record now below hrel fits
  · obtain ⟨events, rel, at_, time, held, refuses, ordinary, _⟩ := took
    exact ⟨answer, returned, run, hands, .inl ⟨events, rel, at_, time, held, fun x up why any => by
      obtain ⟨next, tail, ran, there, timed, on, normal, _⟩ := refuses x up why any
      exact ⟨next, tail, ran, there, timed, on, normal⟩, ordinary⟩⟩
  · obtain ⟨answerEq, waiting, permitted, events, leaves, rel, at_, time, ordinary, _⟩ := left
    exact ⟨answer, returned, run, hands, .inr ⟨answerEq, waiting, permitted,
      events, leaves, rel, at_, time, ordinary⟩⟩

/-- The log takes a deferral at the link's time. `s'` is the link with it, told of it or not. -/
theorem DisabledV6EthConfigRelBody.deferral {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} {cs : LinkConfigState} (body : DisabledV6EthConfigRelBody c₀ s l h cs)
    (inv : ∀ src, DisabledV6EthInv (effectiveConfig c₀ cs) s'
      { cs.state with nd := { cs.state.nd.withDeferral s.now.val src with missedDeadline := false } }) (now : U64) :
    ∃ cs', DisabledV6EthConfigRelBody c₀ s' (l ++ [.normal (.deferred s.now.val)])
      (h ++ [.deferred (callTime now)]) cs' := by
  classical
  let q := cs.state
  let src : Bool := decide (∃ a, q.nd.assignedUnicast a = true)
  have clock : q.arp.clock = s.now.val := body.inv.shadow.clock_eq
  have missed : _root_.Link.Calls.missedAt (effectiveConfig c₀ cs) q.nd s.now.val false := by
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rcases h with h | h
    · rw [body.inv.q_missed_false] at h; cases h
    · have := h.1; rw [body.inv.q_ipv6_disabled] at this; cases this
  have at_ : q.at s.now.val = q := by
    show ({ q with arp := { q.arp with clock := s.now.val } } : _root_.Link.Calls.State) = q
    rw [← clock]
  have step : _root_.Link.Calls.Step (effectiveConfig c₀ cs) q (.deferred s.now.val)
      { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := false } } :=
    ⟨le_of_eq clock, false, missed, src, by simp [src], by rw [at_]⟩
  exact ⟨_, body.extend_normal (runs_single step)
    (by simp [tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
    (by simp [tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]) (inv src)
    (.inr fun e member => by obtain rfl := List.mem_singleton.mp member; trivial)⟩

/-- `deferred` transition for `DisabledV6EthConfigRel c₀` (`DeferredThen`, second branch). -/
theorem disabledV6EthConfigRel_deferred {c₀ : _root_.Link.Calls.Config}
    {s_p : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    {now : U64} (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s_p.now.val) (hrel : DisabledV6EthConfigRel c₀ s_p l h) :
    ∃ s'' es', lm.layer.deferred s_p now = ok s'' ∧
      Machines.Calls.DeferredThen (linkConfigRfc c₀) _root_.Link.Calls.linkReading
        (DisabledV6EthConfigRel c₀) s'' l es' h rq now ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es', ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  have hnot : ¬ (callNow now > s_p.now) := by
    intro hgt; have hlt : s_p.now.val < (callNow now).val := hgt; rw [callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s_p now = s_p := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (linkConfigRfc c₀).clock l now = s_p.now.val := by
    rw [disabledV6EthConfig_clock_eq_max body.runs body.inv now]; omega
  let N := s_p.now.val
  obtain ⟨_, body''⟩ := body.deferral body.inv.markDeferred now
  refine ⟨LinkEffect.markDeferred s_p, [.normal (.deferred N)], ?_,
    ⟨⟨_, body''⟩,
      Or.inr ⟨.normal (.deferred N), rfl, ⟨N, rfl⟩, by rw [hclk]; rfl, ?_⟩⟩,
    disabledV6EthConfig_at_map_normal (es := [.deferred N]) fun e he t' ht' => by
      simp only [List.mem_singleton] at he; subst he
      have : t' = N := Option.some.inj ht'.symm
      rw [this, hclk],
    disabledV6EthConfig_onTime body''.runs body''.inv _ _, by simp⟩
  · change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s_p now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    cases e with
    | normal e0 =>
      have hw0 : (_root_.Link.Calls.rfc c₀).Waits (.deferred N) e0 := hw
      cases e0 <;> simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw0 <;>
        exact ⟨by simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho
            rw [← LinkLayerState.linkReading_eq_core]
            exact LinkLayerTop.asks_frame rq _⟩
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ => cases hw

end LinkLayerForm
