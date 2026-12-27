import LinkLayer.Step.DisabledV6Eth.Request
import LinkLayer.Inv.State.RecordDeferral
import LinkLayer.Lemmas.Eth.ArriveDecode
import LinkLayer.Effect.Constants


/-! # Disabled Ethernet proof: Arrive -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

/-- Forgetting an ARP entry depends only on the station and its timed table. -/
theorem copy_forget_runs {c c' : _root_.Link.Calls.Config} {q begin done : _root_.Link.Calls.State}
    {events : List _root_.Link.Calls.Ev} (medium : c.bareIp = false)
    (sameArp : q.arp = begin.arp)
    (ran : Machines.Rfc.Runs (· = begin) (_root_.Link.Calls.Step c') events done)
    (forgetOnly : ∀ e ∈ events, ∃ entry time, e = .station (.forget entry time)) :
    ∃ table, done = { begin with arp := { begin.arp with table } } ∧
      Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) events { q with arp := { q.arp with table } } := by
  induction ran with
  | nil same =>
    subst same
    exact ⟨q.arp.table, by rw [sameArp], .nil rfl⟩
  | @snoc earlier before after ev previous step ih =>
    obtain ⟨entry, time, rfl⟩ := forgetOnly ev (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨table, rfl, real⟩ := ih (fun e member => forgetOnly e (List.mem_append_left _ member))
    obtain ⟨arp, missed, shown⟩ := LinkStep.station_iff.mp step
    obtain ⟨member, shape⟩ : (entry, time) ∈ table ∧
        arp = { begin.arp with table := table.erase (entry, time) } := shown.station
    have same : missed = begin.nd.missedDeadline := shown.missed
    subst arp
    subst missed
    refine ⟨table.erase (entry, time), ?_, real.snoc (LinkStep.station_iff.mpr
      ⟨{ q.arp with table := table.erase (entry, time) }, q.nd.missedDeadline, ?_⟩)⟩
    · rw [shown.next]
    · refine { station := ⟨member, rfl⟩, missed := rfl, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h),
               medium := Or.inr medium }
      cases q with
      | mk _ _ _ nd _ => cases nd; rfl

/-- Removing ARP entries is identical on the real and shadow states. -/
theorem project_forget_runs {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {events : List _root_.Link.Calls.Ev} (medium : c.bareIp = false)
    (ran : Machines.Rfc.Runs (· = shadowState q) (_root_.Link.Calls.Step (shadowCfg c)) events q')
    (forgetOnly : ∀ e ∈ events, ∃ entry time, e = .station (.forget entry time)) :
    ∃ table, q' = { shadowState q with arp := { q.arp with table } } ∧
      Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) events { q with arp := { q.arp with table } } :=
  copy_forget_runs (q := q) (begin := shadowState q) medium rfl ran forgetOnly

/-- Project the receive first, then replay its exact untimed forget events in their original order. -/
theorem project_arp_runs_with_forget {c : _root_.Link.Calls.Config}
    {q mid out : _root_.Link.Calls.State} {observed forgot : List _root_.Link.Calls.Ev}
    (ethernet : c.bareIp = false) (disabled : q.nd.ipv6Disabled = true) (clock : q.nd.missedDeadline = false)
    (above : observed.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [])
    (up : observed.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [])
    (below : ∀ e ∈ observed, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [] ∨
      ∃ b f, (_root_.Link.Calls.rfc (shadowCfg c)).below e = [.frame b] ∧
        _root_.Link.Eth.Receives b (.ok f) ∧ (_root_.Link.Arp.ofFrame f).isSome)
    (down : ∀ e ∈ observed, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [] ∨
      ∃ w, (_root_.Link.Calls.rfc (shadowCfg c)).down e = [.frame w] ∧ w.length = 60)
    (notices : ∀ u ∈ mid.nd.owedUp.drop q.nd.owedUp.length,
      ∃ nh, u = .unreachable nh ∧ nh.length = 4)
    (received : Machines.Rfc.Runs (· = shadowState q) (_root_.Link.Calls.Step (shadowCfg c)) observed mid)
    (suffix : Machines.Rfc.Runs (· = mid) (_root_.Link.Calls.Step (shadowCfg c)) forgot out)
    (onlyForget : ∀ ev ∈ forgot, ∃ entry time, ev = .station (.forget entry time)) :
    ∃ projected,
      Machines.Rfc.Runs (· = q) (_root_.Link.Calls.Step c) (projected ++ forgot)
        { out with nd := { q.nd with owedUp := out.nd.owedUp } } ∧
      (projected ++ forgot).flatMap (_root_.Link.Calls.rfc c).below =
        (observed ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below ∧
      (projected ++ forgot).flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      (projected ++ forgot).flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      (projected ++ forgot).flatMap (_root_.Link.Calls.rfc c).down =
        (observed ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down ∧
      (∀ ev ∈ projected ++ forgot, ∃ e ∈ observed ++ forgot,
        (_root_.Link.Calls.rfc c).time ev = (_root_.Link.Calls.rfc (shadowCfg c)).time e ∧
          (ev = e ∨ ∃ t, ev = .tick t)) := by
  obtain ⟨projected, projectedRun, seen, answered, handed, sent, stamped⟩ :=
    project_arp_runs ethernet disabled clock above up below down notices received
  obtain ⟨table, returned, forgotRun⟩ :=
    copy_forget_runs (q := { mid with nd := { q.nd with owedUp := mid.nd.owedUp } })
      (begin := mid) ethernet rfl suffix onlyForget
  have silent : ∀ ev ∈ forgot, LinkSilentUntimed c ev := by
    intro ev member
    obtain ⟨entry, time, rfl⟩ := onlyForget ev member
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have shadowSilent : ∀ ev ∈ forgot, LinkSilentUntimed (shadowCfg c) ev := by
    intro ev member
    obtain ⟨entry, time, rfl⟩ := onlyForget ev member
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨projected, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [returned]
    exact runs_append projectedRun forgotRun
  · rw [List.flatMap_append, List.flatMap_append, seen,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (silent ev member).below_nil),
      List.flatMap_eq_nil_iff.mpr (fun ev member => (shadowSilent ev member).below_nil)]
  · rw [List.flatMap_append, answered, List.flatMap_eq_nil_iff.mpr (fun ev member => (silent ev member).above_nil),
      List.append_nil]
  · rw [List.flatMap_append, handed, List.flatMap_eq_nil_iff.mpr (fun ev member => (silent ev member).up_nil),
      List.append_nil]
  · rw [List.flatMap_append, List.flatMap_append, sent,
      List.flatMap_eq_nil_iff.mpr (fun ev member => (silent ev member).down_nil),
      List.flatMap_eq_nil_iff.mpr (fun ev member => (shadowSilent ev member).down_nil)]
  · intro ev member
    rcases List.mem_append.mp member with initial | last
    · obtain ⟨e, original, time, same⟩ := stamped ev initial
      exact ⟨e, List.mem_append_left _ original, time, same⟩
    · obtain ⟨entry, time, rfl⟩ := onlyForget ev last
      exact ⟨_, List.mem_append_right _ last, rfl, .inl rfl⟩


/-- `MeetsRfc.arrive` for `DisabledV6EthRel`. -/
theorem disabled_arrive {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : DisabledV6EthRel c s l h)
    (fits : below.bytes.length ≤ s.receive_limit.val) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, (a ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a)) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
        (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hlim : ¬ Slice.len below.bytes > s.receive_limit := Nat.not_lt.mpr fits
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := .Ethernet } = s := by cases s; simp only at hm_eth; subst hm_eth; rfl
  let raw := below.bytes.val.map _root_.Link.ofWire
  -- Helper for finishing a 1-step arrival outcome that keeps `s1` and `q1` unchanged
  have hfinish_same : ∀ (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device)
      (ev : _root_.Link.Calls.Ev),
      linkTakes.arrive s now below = ok (a, s1) →
      (a = .Done ∨ ∃ x, a = .Up x) →
      _root_.Link.Calls.Step c q1 ev q1 →
      (_root_.Link.Calls.rfc c).below ev = [.frame raw] →
      (_root_.Link.Calls.rfc c).above ev = [] →
      List.Forall₂ _root_.Link.Calls.linkReading.up (match a with | .Up x => [Machines.Calls.Told.record x] | _ => []) ((_root_.Link.Calls.rfc c).up ev) →
      (_root_.Link.Calls.rfc c).down ev = [] →
      ((_root_.Link.Calls.rfc c).time ev = none ∨ (_root_.Link.Calls.rfc c).time ev = some now1.val) →
      ∃ a' s', linkTakes.arrive s now below = ok (a', s') ∧
        Machines.Calls.Hands (fun _ _ => True) below a' ∧
        ((∃ es, (a' ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
          (a' = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
            (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
          ∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
         (a' = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
          (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
          ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
    intro a ev harr ha_cases hst hbe hae hue hde hte
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ [ev]) q1 := .snoc hrun_t hst
    have hrun2 := runs_append hrun hrun_es
    have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
    have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
    have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
    have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := .below below :: Machines.Calls.answer a)
      (by
        rw [List.flatMap_append, ht_b, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hae]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact hue)
      (by
        rw [List.flatMap_append, ht_d, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hde]
        rcases ha_cases with rfl | ⟨x, rfl⟩ <;> exact List.Forall₂.nil)
    refine ⟨a, s1, harr, by cases a <;> trivial, Or.inl ⟨es_t ++ [ev], (fun _ => ⟨q1, hrun2, hkept2, inv1⟩),
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          rcases hte with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm),
      disabled_onTime hrun2 inv1 _ _,
      (fun hheld => by rcases ha_cases with h' | ⟨_, h'⟩ <;> rw [h'] at hheld <;> cases hheld),
      (fun x ha_up why _ => by
        subst ha_up
        exact disabled_refused now why ⟨q1, hrun2, hkept2, inv1⟩)⟩⟩
  obtain ⟨_, hlong, _⟩ := LinkEffect.longest_frame_ok Mem s1
    (by have := inv.device_mtu_lt; show s.device_mtu.val ≤ 65535; omega)
  have hlng := LinkEffect.longest_frame_envelope Mem s1 hlong
  have hadv_c : Link.advance Mem { s with medium := .Ethernet } (callNow now) = ok s1 := by
    rw [hs_eth, advance_spec, callNow_callNow]
  obtain ⟨decOut, hdisp, hdec_rfc, hbounds⟩ :=
    LinkLayerNdBridge.arrive_decoded s s1 now (callNow now) below
      (LinkLayerState.call_time_eq now) hm_eth hadv_c hlim hlong hlng
  obtain ⟨E, hE⟩ : ∃ E, linkTakes.arrive s now below = E := ⟨_, rfl⟩
  rw [hE] at hdisp
  cases decOut with
  | Err err =>
    have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
      cases hdisp; exact hE
    let err' : _root_.Link.Eth.Error :=
      match err with
      | .TooShort => .tooShort
      | .TooLong => .tooLong
      | .UndefinedLengthType => .undefinedLengthType
      | .LengthMismatch => .lengthMismatch
      | .ReservedVid => .reservedVid
    have hrec_err : _root_.Link.Eth.Receives raw (.error err') := by cases err <;> exact hdec_rfc
    have hst : _root_.Link.Calls.Step c q1 (.station (.bad raw err')) q1 :=
      LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
        { station := ⟨hrec_err, rfl⟩, missed := rfl, next := by cases q1; rfl,
          ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
    exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
  | Ok frame =>
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination
        src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hf_rec : _root_.Link.Eth.Receives raw (.ok f) := hdec_rfc
    have hdone_drop :
        linkTakes.arrive s now below = ok (.Done, s1) →
        _root_.Link.Eth.HandsUp c.station.recog f none →
        (∀ x, _root_.Link.Arp.ofFrame f = some x → ¬ c.station.recog.Recognizes f.dst) →
        ∃ a' s', linkTakes.arrive s now below = ok (a', s') ∧
          Machines.Calls.Hands (fun _ _ => True) below a' ∧
          ((∃ es, (a' ≠ .Held → DisabledV6EthRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a')) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            (a' = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
              (fun _ _ => True) (DisabledV6EthRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
            ∀ x, a' = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
              DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a' ++ [.above (.refusal why)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
           (a' = .Done ∧ (Machines.Calls.OwesPrepare linkTakes s now ∨ Machines.Calls.HeldBack linkTakes s now) ∧
            (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
            ∃ es, DisabledV6EthRel c s' (l ++ es) (h ++ [.offered below]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
      intro harr hhands_none harp_not_rec
      by_cases hv6 : ∃ data, f.payload = .typed etherTypeIPv6 data
      · have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
          ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
        exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
      · cases hof : _root_.Link.Arp.ofFrame f with
        | some x =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, ⟨x, hof⟩, Or.inl (harp_not_rec x hof), rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
        | none =>
          have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
            LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
              { station := ⟨hf_rec, hof, hhands_none, rfl⟩,
                missed := rfl, next := by cases q1; rfl,
                ip_not_nd := (fun _ _ _ heq => by
                  cases heq
                  exact ⟨fun ⟨_, ip, icmp, _, _, d, hfd, _⟩ => hv6 ⟨d, hfd⟩, Or.inr hv6⟩),
                medium := Or.inr inv1.shadow.bareIp_false }⟩
          exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
    by_cases htag_some : frame.tag.isSome = true
    · have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
        cases hdisp with
        | typed untagged => rw [untagged] at htag_some; cases htag_some
        | _ => exact hE
      have hftag_ne : f.tag ≠ none := by intro h; simp [f] at h; simp [h] at htag_some
      exact hdone_drop harr (by unfold _root_.Link.Eth.HandsUp; simp [hftag_ne])
        (fun x hof => by simp [_root_.Link.Arp.ofFrame, hftag_ne] at hof)
    · have hftag0 : f.tag = none := by
        cases h : frame.tag with
        | none => simp [f, h]
        | some v => simp [h] at htag_some
      obtain ⟨cast, cast_of_post⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
      have hcast_ok := cast_of_post.run
      have hcast_eq := cast_of_post.read_cast
      have huni_iff := cast_of_post.unicast_iff
      by_cases hother : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hother
        have hcast_u : cast = .Unicast := by
          cases hcg : cast <;> simp [hcg, LinkLayerEthArrive.isGroupCast] at hother ⊢
        have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
          cases hdisp with
          | typed _ casting mine =>
            rw [hcast_ok, ok.injEq] at casting
            subst casting
            exact absurd (by rw [mine hcast_u]) hother.2
          | _ => exact hE
        have hnot_grp : _root_.Link.Eth.isGroup (macOf frame.destination) = false := huni_iff.mp hcast_u
        have hnot_rec : ¬ c.station.recog.Recognizes f.dst := by
          intro hrec
          have hr := (LinkLayerEthArrive.recognizes_iff_of_stateInv inv1.shadow frame.destination).mp hrec
          rcases hr with hg | heq
          · rw [hnot_grp] at hg; cases hg
          · exact hother.2 heq
        exact hdone_drop harr (LinkLayerEthArrive.handsUp_unrecognized hnot_rec) (fun _ _ => hnot_rec)
      · have hother_f : ((!LinkLayerEthArrive.isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)) = false :=
          Bool.eq_false_iff.mpr hother
        have hnot_other : ∀ {r}, cast_of frame.destination = ok .Unicast →
            frame.destination ≠ s1.address → linkTakes.arrive s now below = r := by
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
            right
            by_contra hne
            apply hother
            simp only [huni_iff.mpr hg, LinkLayerEthArrive.isGroupCast, Bool.not_false, Bool.true_and, decide_eq_true_eq]
            exact hne
        cases hpl : frame.payload with
        | Llc sp =>
          have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
            cases hdisp with
            | typed _ _ _ typed => rw [hpl] at typed; cases typed
            | _ => exact hE
          have hf_llc : f.payload = .llc
              (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by
            simp [f, hpl]
          cases harpf : _root_.Link.Arp.ofFrame f with
          | none =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, harpf, LinkLayerEthArrive.handsUp_llc_none hf_llc, rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ heq => by
                    cases heq
                    exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_llc hf_llc hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_llc] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
          | some x =>
            have hst : _root_.Link.Calls.Step c q1 (.station (.arpIgnored raw f)) q1 :=
              LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                { station := ⟨hf_rec, ⟨x, harpf⟩, Or.inr (Or.inl ⟨_, hf_llc⟩), rfl⟩,
                  missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
        | Typed kind span =>
          obtain ⟨hb1_le, hb2_le⟩ := hbounds frame kind span rfl hpl
          obtain ⟨sub, hsub_ok, hsub_val⟩ := LinkLayerEthArrive.eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
          have hf_pay' : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by
            simp [f, hpl, hsub_val]
          have harr_client : linkTakes.arrive s now below = Link.client Mem s1 frame.source kind cast sub := by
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
            have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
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
                    cases heq
                    exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                      Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                  medium := Or.inr inv1.shadow.bareIp_false }⟩
            exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
          · have hown_f : own = false := Bool.eq_false_iff.mpr hown_t
            have hnot_own : ¬ _root_.Link.Eth.OwnMulticast c.station.recog f := by
              intro ho
              have ht := (LinkLayerEthArrive.ownMulticast_iff inv1.shadow rfl rfl hcast_eq hf_pay').mp ho
              exact hown_t (hown_iff.mpr ht)
            obtain ⟨o_in, input_of_post⟩ := LinkLayerEthArrive.input_of_spec kind cast sub
            have ho_in := input_of_post.run
            have ho4 := input_of_post.ipv4
            have ho6 := input_of_post.ipv6
            have ho_none := input_of_post.other
            by_cases hk4 : kind = IPV4
            · have hne6 : kind ≠ IPV6 := fun h => by
                have := hk4.symm.trans h; simp [LinkEffect.ipv4_eq, LinkEffect.ipv6_eq] at this
              have harr : linkTakes.arrive s now below = ok (.Up (.Packet (.Ipv4 sub cast)), s1) := by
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
                      cases heq
                      exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_v4 (by decide) hnd,
                        Or.inr (fun ⟨_, hd⟩ => by rw [hf_v4] at hd; cases hd)⟩),
                    medium := Or.inr inv1.shadow.bareIp_false }⟩
              exact hfinish_same (.Up (.Packet (.Ipv4 sub cast))) _ harr (Or.inr ⟨_, rfl⟩) hst rfl rfl
                (.cons (by cases cast <;> rfl) .nil) rfl (Or.inl rfl)
            · by_cases hk6 : kind = IPV6
              · have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                  rw [harr_client]; unfold Link.client
                  rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho6 hk6]
                  simp only [Bool.false_eq_true, hk6, ↓reduceIte]
                  rw [inv1.ipv6_disabled_true, Std.bind_ok]
                  simp only [↓reduceIte]
                have hv6 : ∃ d, f.payload = .typed etherTypeIPv6 d :=
                  ⟨sub.val.map _root_.Link.ofWire, by rw [hf_pay', hk6, LinkLayerEthArrive.ipv6_val]⟩
                have hst : _root_.Link.Calls.Step c q1 (.ipv6DisabledDrop raw f) q1 :=
                  ⟨inv1.shadow.bareIp_false, inv1.q_ipv6_disabled, hf_rec, hv6, rfl⟩
                exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)
              · by_cases hka : kind = ARP
                · have hf_pay_arp : f.payload = .typed etherTypeArp (sub.val.map _root_.Link.ofWire) := by
                    rw [hf_pay', hka, LinkLayerEthArrive.arp_val]
                  by_cases hfull : s1.owed_len.val = 8
                  · -- Pruning leaves the full ARP queue intact.
                    have hnot_due : ¬ (s1.now ≥ s1.due) := by
                      change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
                      intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; rw [u64_max_val] at hge'
                      have hnow1_lt : now1.val < U64.max := hlt_max
                      omega
                    have hpos_o : s1.owed_len > 0#usize := by change (0 : Nat) < s1.owed_len.val; omega
                    have hpr : discovery.Link.prune_owed Mem s1 s1.now = ok s1 :=
                      prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd
                    have queueFull : s1.owed_len = 8#usize := UScalar.eq_of_val_eq hfull
                    have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte]
                      simp only [LinkEffect.arp_frame_eq, queueFull, ↓reduceIte,
                        ite_eq_right hnot_due, Std.bind_ok, hpr]
                    have howes : Machines.Calls.OwesPrepare linkTakes s now ∨
                        Machines.Calls.HeldBack linkTakes s now := by
                      have startBelowCapacity : s1.owed_start.val < 8 := inv1.shadow.owed_start_lt
                      obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
                        (Slice.index_usize_spec s1.owed.to_slice s1.owed_start
                          (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using startBelowCapacity))
                      obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec item
                      have hsettle : LinkEffect.PrepareSettle Mem s now s1 s1 s1 :=
                        { advance := hadv, timers := .early hnot_due, prune := .owed hpos_o hpr }
                      have notEmpty : s1.owed_len ≠ 0#usize := by
                        rw [queueFull]; decide
                      by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
                      · -- The owed queue is full and its front frame was deferred at the
                        -- link's time: `prepare` answers none, and after `unblocked` it offers
                        -- that frame.
                        exact Or.inr (LinkLayerNdBridge.heldBack_of_settle hsettle (by omega) startBelowCapacity)
                      have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
                      refine Or.inl ⟨{ len := n_len, requested := (), least := 0#usize }, s1, ?_⟩
                      exact (LinkEffect.prepare_effect Mem s now _ s1).mpr
                        (.owed hsettle hdef notEmpty (mem_owed_ref s1.owed) hitem post_len.run)
                    have hctrl : (_root_.Link.Calls.rfc c).controlOnly l
                        (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) :=
                      Or.inl ⟨f, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩
                    have hrun1 := runs_append hrun hrun_t
                    have hkept1 := disabled_kept_extend hrun hrun_t hkept (xs := [.offered below])
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1]; rfl)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1]; exact .nil)
                      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1]; exact .nil)
                    exact ⟨.Done, s1, harr, trivial, Or.inr ⟨rfl, howes, hctrl, es_t, ⟨q1, hrun1, hkept1, inv1⟩,
                      (fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
                        · rw [hnone] at ht'; cases ht'
                        · rw [hsome] at ht'; exact Option.some.inj ht'.symm),
                      disabled_onTime hrun1 inv1 _ _⟩⟩
                  · -- `s1.owed_len < 8`: run `arp_spec` on `inv1.shadow` and project back to `c`!
                    have howed_lt : s1.owed_len.val < 8 := by have hle8 : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le; omega
                    obtain ⟨s2_sh, observed, mid, forgot, q2_sh, beforeForget, post_arp,
                        suffix, _, removed, _⟩ :=
                      arp_spec_kept inv1.shadow raw f sub hf_rec hrecog hftag0 hf_pay_arp howed_lt
                    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
                    obtain ⟨harp_real, hd2, hnd2, hdue2, hnow2, hou2, hous2, houl2, hno_nd2⟩ :=
                      arp_withMtu s.device_mtu (shadowLink s1) s1.now sub s2_sh post_arp.run
                    have hs1_eq_arp : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
                    rw [hs1_eq_arp] at harp_real
                    have hsh_s2 : shadowLink s2 = s2_sh := by
                      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
                      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
                    have midNotice : mid.nd.owedUp = q1.nd.owedUp := by
                      change mid.nd.owedUp = (shadowState q1).nd.owedUp
                      rw [beforeForget.inv.owed_up_eq, inv1.shadow.owed_up_eq]
                      rw [hou2, hous2, houl2]
                    obtain ⟨realObserved, hrun_arp, realBelow, realAbove, realUp, realDown, ht_arp'⟩ :=
                      project_arp_runs_with_forget (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
                        beforeForget.above_out beforeForget.up_out
                        (fun e he => by
                          by_cases hbe : (_root_.Link.Calls.rfc (shadowCfg c)).below e = []
                          · exact Or.inl hbe
                          · right
                            have hmem_e : ∀ b0 ∈ (_root_.Link.Calls.rfc (shadowCfg c)).below e, b0 = .frame raw := by
                              intro b0 hb0
                              have h1 : b0 ∈ observed.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below :=
                                List.mem_flatMap.mpr ⟨e, he, hb0⟩
                              rw [beforeForget.below_out, List.mem_singleton] at h1; exact h1
                            have hlen_le1 : ((_root_.Link.Calls.rfc (shadowCfg c)).below e).length ≤ 1 := by
                              cases e
                              case station se => cases se <;> exact Nat.le_of_ble_eq_true rfl
                              all_goals exact Nat.le_of_ble_eq_true rfl
                            cases hbl : (_root_.Link.Calls.rfc (shadowCfg c)).below e with
                            | nil => exact absurd hbl hbe
                            | cons b0 rest =>
                              have hrest : rest = [] := by
                                rw [hbl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                              subst hrest
                              have hb0 := hmem_e b0 (by rw [hbl]; exact List.mem_cons_self)
                              subst hb0
                              exact ⟨raw, f, rfl, hf_rec, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hftag0, hf_pay_arp]⟩)
                        (fun e he => Or.inl (List.flatMap_eq_nil_iff.mp beforeForget.down_out e he))
                        (by rw [midNotice, List.drop_length]; simp)
                        beforeForget.runs suffix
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
                        q_own_nil := inv1.nd_empty.q_own_nil,
                        q_dups_nil := by
                          cases hd : q2_sh.dups with
                          | nil => rfl
                          | cons x _ =>
                            exfalso
                            obtain ⟨o, ho, -⟩ := (post_arp.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                            have h0 : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
                            simp [h0] at ho,
                        q_cache_none := inv1.nd_empty.q_cache_none,
                        q_routers_none := inv1.nd_empty.q_routers_none,
                        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil,
                        q_owedNs_nil := inv1.nd_empty.q_owedNs_nil,
                        q_enabled_none := inv1.nd_empty.q_enabled_none,
                        q_rs_nil := inv1.nd_empty.q_rs_nil }
                    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
                      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
                      rw [hsh_s2, hq2_eq]
                      exact stateInv_replace_nd inv1.shadow post_arp.inv hnd2 hnow2
                        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
                        (LinkLayerProgress.runs_keeps_deferrals post_arp.runs
                          (LinkLayerProgress.no_deferred_of_flatMap_below post_arp.below_out (by simp)))
                    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, hclk_fl, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl, -⟩ :=
                      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
                    have room : s1.owed_len ≠ 8#usize := fun eq => hfull (congrArg (·.val) eq)
                    have harp_frame_sh : Link.arp_frame Mem (shadowLink s1) sub = ok s2_sh := by
                      have roomShadow : (shadowLink s1).owed_len ≠ 8#usize := room
                      rw [LinkEffect.arp_frame_eq, ite_eq_right roomShadow, Std.bind_ok, ite_eq_right roomShadow]
                      exact post_arp.run
                    have hcap2 : ResolutionCapacity (shadowLink s2) := by
                      rw [hsh_s2]
                      exact (LinkLayerResCap.arp_frame_preserves_resCapInv
                        ⟨inv1.cap, inv1.shadow.cache_nodup, inv1.shadow.upward_notices_le⟩ harp_frame_sh).1
                    have hs2_nd_arp : s2.nd = s1.nd := by
                      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
                      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
                      rw [h1, hnd2, h2]
                      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
                      dsimp only [s1]; generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
                    have inv2 : DisabledV6EthInv c s2 q2_fl :=
                      mk_disabled_inv inv1 rfl hs2_nd_arp
                        hdue2 (by dsimp only [s2, withMtu]; rw [hnow2]; exact hlt_max) hne2.owed_no_nd
                        (by rw [hnd2_fl]; exact inv1.q_link_mtu)
                        (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled)
                        (by rw [hnd2_fl]; exact inv1.q_missed_false)
                        (by rw [hnd2_fl]; exact hne2.q_own_nil) (by rw [hdups2_fl]; exact hne2.q_dups_nil)
                        (by rw [hnd2_fl]; exact hne2.q_cache_none) (by rw [hnd2_fl]; exact hne2.q_routers_none)
                        (by rw [hnd2_fl]; exact hne2.q_owedNa_nil) (by rw [hnd2_fl]; exact hne2.q_owedNs_nil)
                        (by rw [hnd2_fl]; exact hne2.q_enabled_none) (by rw [hnd2_fl]; exact hne2.q_rs_nil)
                        inv2_sh' hcap2 hfresh_fl
                    have harr : linkTakes.arrive s now below = ok (.Done, s2) := by
                      rw [harr_client]; unfold Link.client
                      rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                      simp only [Bool.false_eq_true, hka, ↓reduceIte]
                      rw [LinkEffect.arp_frame_eq, ite_eq_right room, Std.bind_ok, ite_eq_right room,
                        harp_real, Std.bind_ok]
                    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ es_arp' ++ es_fl) q2_fl :=
                      runs_append (runs_append hrun_t hrun_arp) hrun_fl
                    have hrun2 := runs_append hrun hrun_es
                    have hkept2 := disabled_kept_extend hrun hrun_es hkept
                      (xs := .below below :: Machines.Calls.answer .Done)
                      (by
                        have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
                        have hf_b : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
                        simp [Machines.Calls.answer, Machines.Calls.tookBelow, ht_b, hf_b, hb_arp', _root_.Link.Calls.linkReading]
                        simpa only [List.flatMap_append] using post_arp.below_out)
                      (by
                        have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
                        have hf_a : es_fl.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).above_nil
                        simp [Machines.Calls.answer, Machines.Calls.tookAbove, ht_a, hf_a, ha_arp'])
                      (by
                        have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
                        have hf_u : es_fl.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).up_nil
                        simp [Machines.Calls.answer, Machines.Calls.ups, ht_u, hf_u, hu_arp'])
                      (by
                        have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
                        have hf_d : es_fl.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil
                        simp [Machines.Calls.answer, Machines.Calls.downs, ht_d, hf_d, hd_arp', post_arp.down_out])
                    refine ⟨.Done, s2, harr, trivial, Or.inl ⟨es_t ++ es_arp' ++ es_fl, (fun _ => ⟨q2_fl, hrun2, hkept2, inv2⟩),
                      (fun e he t' ht' => by
                        rw [hclk_eq, ← hnow1_val]
                        rcases List.mem_append.mp he with h1 | h3
                        · rcases List.mem_append.mp h1 with h1a | h2
                          · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
                            · rw [hnone] at ht'; cases ht'
                            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
                          · obtain ⟨e0, he0, hte0, -⟩ := ht_arp' e h2
                            rw [hte0] at ht'
                            rcases post_arp.time_ok e0 he0 with hnone | hsome
                            · rw [hnone] at ht'; cases ht'
                            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
                        · have ht_fl := (hsil_fl e h3).time_eq
                          rw [ht_fl] at ht'
                          have hclk2 : q2.arp.clock = now1.val := by
                            have hce := hsh_inv2.clock_eq
                            change q2.arp.clock = s2.now.val at hce
                            rw [hce]; dsimp only [s2, withMtu]; rw [hnow2]; rfl
                          rw [hclk2] at ht'; exact Option.some.inj ht'.symm),
                      disabled_onTime hrun2 inv2 _ _,
                      (fun hc => by cases hc), (fun _ hc => by cases hc)⟩⟩
                · -- Other EtherType (`kind ∉ {IPV4, IPV6, ARP}`)
                  have harr : linkTakes.arrive s now below = ok (.Done, s1) := by
                    rw [harr_client]; unfold Link.client
                    rw [hown_ok, Std.bind_ok, hown_f, ho_in, Std.bind_ok, ho_none hk4 hk6]
                    simp [hka]
                  have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h =>
                    hk4 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv4_val]))
                  have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h =>
                    hk6 (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.ipv6_val]))
                  have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h =>
                    hka (UScalar.eq_of_val_eq (by rw [h, LinkLayerEthArrive.arp_val]))
                  have hst : _root_.Link.Calls.Step c q1 (.station (.ip raw f none)) q1 :=
                    LinkStep.station_iff.mpr ⟨q1.arp, q1.nd.missedDeadline,
                      { station := ⟨hf_rec, LinkLayerEthArrive.arp_ofFrame_typed_ne_arp hf_pay' hnearp_v,
                          LinkLayerEthArrive.handsUp_typed_other hf_pay' hne4_v hne6_v, rfl⟩,
                        missed := rfl, next := by cases q1; rfl,
                        ip_not_nd := (fun _ _ _ heq => by
                          cases heq
                          exact ⟨fun ⟨_, hnd⟩ => LinkLayerEthArrive.not_carriesNd_of_typed_ne_ipv6 hf_pay' hne6_v hnd,
                            Or.inr (fun ⟨_, hd⟩ => hne6_v (by rw [hf_pay'] at hd; exact (Payload.typed.inj hd).1))⟩),
                        medium := Or.inr inv1.shadow.bareIp_false }⟩
                  exact hfinish_same .Done _ harr (Or.inl rfl) hst rfl rfl .nil rfl (Or.inl rfl)

/-- An empty Neighbor Discovery state is overdue at no time. -/
theorem not_overdue_of_ndEmpty {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (hne : NdEmpty s q) (t : Nat) : ¬ q.nd.Overdue c t := by
  rintro ⟨-, h⟩
  rcases h with ⟨a, d, ht, -⟩ | ⟨a, en, hc, -⟩ | ⟨a, act, hm, -⟩ | ⟨x, hx, -⟩ | ⟨a, d, hr, -⟩
  · simp [_root_.Link.Calls.NdState.test, hne.q_own_nil] at ht
  · rw [hne.q_cache_none] at hc; cases hc
  · rw [hne.q_owedNs_nil] at hm; cases hm
  · rw [hne.q_owedNa_nil] at hx; cases hx
  · rw [hne.q_routers_none] at hr; cases hr

/-- No deadline of the shadow is missed: its Neighbor Discovery state is empty. -/
private theorem DisabledV6EthInv.none_missed {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) {m : Bool} :
    (shadowState q).nd.missedDeadline = true ∨ (shadowState q).nd.Overdue (shadowCfg c) (shadowLink s).now.val →
      m = true := by
  rintro (missed | overdue)
  · change q.nd.missedDeadline = true at missed
    rw [inv.q_missed_false] at missed; cases missed
  · exact absurd overdue (not_overdue_of_ndEmpty (c := shadowCfg c) (s := shadowLink s) (q := shadowState q)
      { inv.nd_empty with } _)

/-- The link with IPv6 disabled holds no advertisement. -/
private theorem DisabledV6EthInv.no_nd_owed {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) :
    ∀ out, out ∉ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
  intro out owed
  obtain ⟨o, held, is⟩ := List.mem_filterMap.mp owed
  cases o with
  | Arp _ => cases is
  | Nd _ => cases is; exact inv.nd_empty.owed_no_nd _ held

/-- The disabled invariant after the layer below answered "later": the
shadow's deferral fields move as the link's (`StateInv.markDeferred`); no
deadline is missed, the ND state being empty. -/
theorem DisabledV6EthInv.markDeferred {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (src : Bool) :
    DisabledV6EthInv c (LinkEffect.markDeferred s)
      { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := false } } :=
  { inv with
    q_missed_false := rfl
    nd_empty := { inv.nd_empty with }
    shadow := inv.shadow.markDeferred src false inv.none_missed fun out owed => absurd owed (inv.no_nd_owed out)
    cap := inv.cap.frame rfl rfl (le_refl _) }

/-- The same for the record alone, of a link that was not told (`StateInv.record_deferral`). -/
theorem DisabledV6EthInv.record_deferral {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (src : Bool) :
    DisabledV6EthInv c s { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := false } } :=
  { inv with
    q_missed_false := rfl
    nd_empty := { inv.nd_empty with }
    shadow := inv.shadow.record_deferral src false inv.none_missed fun out owed => absurd owed (inv.no_nd_owed out) }

/-- The `deferred` call with IPv6 disabled logs the deferral (`DeferredThen`,
second branch). -/
theorem disabled_deferred {c : _root_.Link.Calls.Config} {s_p : ArrayLink}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s_p.now.val) (hrel : DisabledV6EthRel c s_p l h) :
    ∃ s'' es', linkLayer.deferred s_p now = ok s'' ∧
      Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
        (DisabledV6EthRel c) s'' l es' h rq now ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es'
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  classical
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have hnot : ¬ (callNow now > s_p.now) := by
    intro hgt; have hlt : s_p.now.val < (callNow now).val := hgt; rw [callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s_p now = s_p := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (_root_.Link.Calls.rfc c).clock l now = s_p.now.val := by
    rw [disabled_clock_eq_max hrun inv now]; omega
  have hqclk : q.arp.clock = s_p.now.val := inv.shadow.clock_eq
  let N := s_p.now.val
  let src : Bool := decide (∃ a, q.nd.assigned a = true)
  have hm : _root_.Link.Calls.missedAt c q.nd N false := by
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    rcases h with h | h
    · rw [inv.q_missed_false] at h; cases h
    · have := h.1; rw [inv.q_ipv6_disabled] at this; cases this
  have hat : q.at N = q := by
    show ({ q with arp := { q.arp with clock := s_p.now.val } } : _root_.Link.Calls.State) = q
    rw [← hqclk]
  let q'' : _root_.Link.Calls.State :=
    { q with nd := { q.nd.withDeferral N src with missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.deferred N) q'' :=
    ⟨le_of_eq hqclk, false, hm, src, by simp [src], by rw [hat]⟩
  have hkept' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) LinkLayerState.linkReading l h := by
    rw [LinkLayerState.linkReading_eq_core]; exact hkept
  have hkept'' := LinkLayerTop.kept_extend hrun (LinkLayerTop.runs_single hstep) hkept'
    (xs := [.deferred (Machines.callTime now)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps,
      LinkLayerState.linkReading])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  rw [LinkLayerState.linkReading_eq_core] at hkept''
  have inv'' : DisabledV6EthInv c (LinkEffect.markDeferred s_p) q'' := inv.markDeferred src
  refine ⟨LinkEffect.markDeferred s_p, [.deferred N], ?_,
    ⟨⟨q'', runs_append hrun (LinkLayerTop.runs_single hstep), hkept'', inv''⟩,
      Or.inr ⟨.deferred N, rfl, ⟨N, rfl⟩, by rw [hclk]; rfl, ?_⟩⟩,
    LinkLayerTop.at_of_time_eq (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact Or.inr (by rw [hclk]; rfl)),
    disabled_onTime (runs_append hrun (LinkLayerTop.runs_single hstep)) inv'' _ _⟩
  · change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem s_p now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    rw [← LinkLayerState.linkReading_eq_core]
    cases e <;> simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw <;>
      exact ⟨by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho
            exact LinkLayerTop.asks_frame rq _⟩


end LinkLayerDisabledV6Eth
