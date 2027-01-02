import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.CallFinish
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.Later
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for a host's link

This file: `link_header_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open LinkLayerNdBridge (HasActiveOrTentative)
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.header` for `lm.State` (both IPv4 and IPv6, `Now`, `Later`, and `Never`). -/
private theorem link_header_answer_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h) :
    ∃ o, LinkEffect.headerAnswer lm.mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, lm.layer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal lm.layer s hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, TopRel c s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', lm.layer.want s now rq = ok s' →
        ((∃ s₀, lm.layer.prepare s₀ now = ok (none, s)) ∨ LinkEffect.headerAnswer lm.mem s' rq = ok .Later) →
        Machines.Calls.Busy lm.takes s' now ∧
        ∀ s'', lm.layer.prepare s' now = ok (none, s'') →
          ∃ w, lm.layer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        TopRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, rel⟩ := hrel
  have ⟨hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := rel
  have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
  have hnow_devref : ∀ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
      ∃ es, TopRel c s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    intro hd now f
    obtain ⟨hst, hbe, hae, hue, hde, hte, -⟩ := header_now_device_refused_spec inv rq f
    let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
      runs_single hst
    have hkept' := kept_extend hrun hrun_es hkept
      (xs := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)])
      (by simp [Machines.Calls.tookBelow, ev, hbe, linkReading])
      (by simp [Machines.Calls.tookAbove, ev, hae, linkReading])
      (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, hue, linkReading])
      (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, hde, linkReading])
    have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
      rw [clock_eq_max hrun inv now]
      exact onTime_of_cleanAt hrun hrun_es inv inv hquiet (le_max_left _ _)
        (by rw [inv.clock_eq]; exact le_max_left _ _) id
    exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
      at_of_time_eq (by simp [ev, hte]), hon⟩
  cases hhop : rq.next_hop with
  | V4 a =>
    obtain ⟨o, header_v4_post⟩ := header_v4_spec inv rq a hhop
    have ho := header_v4_post.run
    have hnow := header_v4_post.now_case
    have hlater := header_v4_post.later_case
    have hnever := header_v4_post.never_case
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hwrap⟩ := hnow _ rfl
      have hle_mtu := header_v4_now_le_mtu inv rq a hhop ho
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      obtain ⟨s', out', q_step, hwr, hs'_f, inv', hlen', hdrop, hstep, hq_eq⟩ := hwrap now out hout_ge hout_eq
      rw [hq_eq] at hstep inv'
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
        change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
        have := inv.mtu_bounds.2
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      let ev := _root_.Link.Calls.Ev.station (.send
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
          (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
        rw [pad_map_ofWire, h60]
        have : out'.val.length = out.length := hlen'
        rw [this]
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop, h14])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, hpad_eq])
      have hon : ∀ t, (_root_.Link.Calls.rfc c).clock l now ≤ t →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev] t t := by
        intro t ht
        rw [clock_eq_max hrun inv now] at ht
        exact onTime_of_cleanAt hrun hrun_es inv inv' hquiet ((le_max_left _ _).trans ht)
          (by rw [inv.clock_eq]; exact (le_max_left _ _).trans ht)
          (fun settled => settledAt_of_not_overdue inv' (by rw [hs'_f]; exact (le_max_left _ _).trans ht) settled.1 settled.2.1)
      have hsol' : SolicitAtInv s' := by
        exact solicitAtInv_of_rsFields (by rw [hs'_f]) hsol
      have hcap' : ResolutionCapacity s' := by
        have h1 : s'.neighbours = s.neighbours := by rw [hs'_f]
        have h2 : s'.nd = s.nd := by rw [hs'_f]
        have h3 : s'.owed_up_len = s.owed_up_len := by rw [hs'_f]
        exact hcap.frame h1 (congrArg nd.Nd.cache h2) (by rw [h3]) (by rw [hs'_f])
      exact ⟨s', out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
        ⟨q, runs_append hrun hrun_es, hkept', inv', hsol', ⟨hcap', hfresh⟩,
          (by unfold Quiet; rw [show s'.now = s.now by rw [hs'_f]]; exact hquiet),
          (by unfold NsLate; rw [show s'.now = s.now by rw [hs'_f]]; exact hlate),
          (by unfold QuietNext; rw [show s'.now = s.now by rw [hs'_f]]; exact hqn)⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]),
        hon _ le_rfl, hon _ (Nat.le_succ _)⟩
    · intro hlat now s' hwant _
      subst hlat
      obtain ⟨wakes, rests⟩ := later4_wakes inv hhop ho hwant
      exact ⟨.inl wakes.wake, fun _ run => (rests run).wake⟩
    · intro f heq now
      subst heq
      change LinkEffect.headerAnswer lm.mem s rq = _ at ho
      obtain ⟨esF, qF, hrunsF, hsilF, hclkF, hndF, invF, hfreshF, hstep⟩ : ∃ esF qF,
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) esF qF ∧
          (∀ e ∈ esF,
            LinkSilentUntimed c e) ∧
          qF.arp.clock = q.arp.clock ∧ qF.nd = q.nd ∧ StateInv c s qF ∧
          (∀ ea ∈ qF.arp.table, qF.arp.clock < ea.2.merged + c.station.timeout) ∧
          _root_.Link.Calls.Step c qF
            (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) qF := by
        cases (LinkEffect.header_effect lm.mem s rq _).mp ho with
        | disabledV6 dis =>
          obtain ⟨⟨_, h⟩, -⟩ := dis; rw [hhop] at h; cases h
        | tooLarge _ big =>
          rw [hhop] at big
          have hgt : c.deviceMtu < rq.bytes.val := by
            rw [inv.device_mtu_eq]
            change rq.bytes > s.device_mtu at big
            scalar_tac
          exact ⟨[], q, .nil rfl, by simp, rfl, rfl, inv, hfresh,
            ⟨Or.inl ⟨rfl, Or.inl ⟨by simp [a.property], hgt⟩⟩, rfl⟩⟩
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ _ hop' send =>
          rw [hhop] at hop'
          cases hop'
          obtain ⟨failure, readFailure, reflects⟩ := resolution_failed4_read s a
          have ⟨refusal, er, reason⟩ : f = .LocalNetwork ∧ Link.destination lm.mem s (.V4 a) = ok none ∧
              ((∃ row ∈ s.neighbours.val,
                row.failed.address = core.num.U32.from_be_bytes a ∧ s.now.val < row.failed.until.val) ∨
                s.addresses_len = 0#usize) := by
            cases send with
            | failed dest failed =>
              rw [readFailure] at failed
              cases Result.ok_injective failed
              exact ⟨rfl, dest, Or.inl (reflects.mp rfl)⟩
            | unaddressed dest failed unaddressed =>
              exact ⟨rfl, dest, Or.inr unaddressed⟩
          subst refusal
          obtain ⟨hne_bc, hne_mc, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid er
          have octets := bytes4_from_be_bytes a
          obtain ⟨esU, q1, forget⟩ := inv.forget_unkept (core.num.U32.from_be_bytes a)
            (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh
          have hrunsU := forget.runs
          have hsilU := forget.quiet
          have hclkU := forget.clock_eq
          have haddrU := forget.addrs4_eq
          have hndU := forget.nd_eq
          have inv1 := forget.inv
          have hfresh1 := forget.fresh
          have hnone := forget.spa_ne
          have eligible : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
            rcases reason with cooling | absent
            · right
              rw [← octets]
              exact (inv1.arp_coolingDown_iff _).mpr cooling
            · left
              rw [haddrU]
              exact addrs4_nil inv (by simp [absent])
          have missing : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
              ea.1.spa = a.val.map _root_.Link.ofWire := by
            rintro ⟨ea, member, _, value⟩
            exact hnone ea member (by rwa [octets])
          exact ⟨esU, q1, hrunsU, hsilU, hclkU, hndU, inv1, hfresh1,
            ⟨Or.inr (Or.inl ⟨rfl, by simp [a.property], hne_bc, hne_mc, missing, eligible⟩), rfl⟩⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (esF ++ [ev]) qF :=
        runs_append hrunsF (runs_single hstep)
      have hbF : esF.flatMap (_root_.Link.Calls.rfc c).below = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).below_nil)
      have haF : esF.flatMap (_root_.Link.Calls.rfc c).above = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).above_nil)
      have huF : esF.flatMap (_root_.Link.Calls.rfc c).up = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).up_nil)
      have hdF : esF.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).down_nil)
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by rw [List.flatMap_append, hbF]; simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, haF]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by rw [List.flatMap_append, huF]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by rw [List.flatMap_append, hdF]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (esF ++ [ev])
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact onTime_of_cleanAt hrun hrun_es inv invF hquiet (le_max_left _ _)
          (by rw [hclkF, inv.clock_eq]; exact le_max_left _ _)
          (fun settled => settledAt_of_not_overdue invF (le_max_left _ _) (by rw [hndF]; exact settled.1)
            (by rw [hndF]; exact settled.2.1))
      refine ⟨esF ++ [ev], ⟨qF, runs_append hrun hrun_es, hkept', invF, hsol, ⟨hcap, hfreshF⟩,
        by unfold Quiet; rw [hndF]; exact hquiet, by unfold NsLate; rw [hndF]; exact hlate,
        by unfold QuietNext; rw [hndF]; exact hqn⟩,
        at_of_time_eq (fun e he => ?_), hon⟩
      rcases List.mem_append.mp he with h | h
      · exact Or.inl (hsilF e h).time_eq
      · simp only [List.mem_singleton] at h; subst h
        left; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | V6 a =>
    obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
    have ho := header_v6_post.run
    have hnow := header_v6_post.now
    have hlater := header_v6_post.later
    have hnever := header_v6_post.never
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hle_mtu, -, -, -⟩ := hnow _ rfl
      have hmtu_le : s.nd.link_mtu.val ≤ c.station.deviceMtu := by
        rw [inv.station_device_mtu_eq]; exact inv.mtu_bounds.2
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      let now1 : U64 := if callNow now > s.now then callNow now else s.now
      have clock : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
      have behind : s.now.val ≤ now1.val := clock ▸ le_max_left _ _
      obtain ⟨q1, es1, start⟩ := call_start inv behind
      obtain ⟨_, known⟩ := (hnow _ rfl).2.2.2.2
      obtain ⟨s1, out', es, q', post⟩ := wrap_v6_full start.inv rq a hhop _ (header_v6_started inv.medium hhop ho now1)
        now out hout_ge hout_eq (clock ▸ le_max_right _ _)
      have hwr : lm.layer.wrap s now rq out = ok (s1, out') :=
        (wrap_v6_started inv.medium hhop known rfl out).symm.trans post.run
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
        change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
        have := inv.mtu_bounds.2
        rw [post.len_eq]; rw [h14] at hout_ge hout_eq; omega
      obtain ⟨all, _, done⟩ := finish_call (now := now)
        (xs := [.above (.unit rq (out.val.drop HEADER.val)), .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
        rel start clock post.runs
        (by simpa [Machines.Calls.tookBelow] using post.below_nil)
        (by simpa [Machines.Calls.tookAbove, linkReading, readAddress, hhop, h14] using post.above_eq)
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, post.up_nil])
        (by rw [post.down_eq]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading, h60])
        post.time_ok post.inv (post.solicit_at (solicitAtInv_tick hsol now1))
        (LinkLayerResCap.wrap_preserves_resolution_capacity inv hcap hwr) post.clean
      have stays : q'.arp.clock = now1.val := post.inv.clock_eq.trans post.now_eq
      have hnext : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l all
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1) := by
        rw [clock_eq_max hrun inv now, ← clock]
        refine onTime_of_cleanAt hrun done.runs inv done.inv hquiet (behind.trans (Nat.le_succ _)) ?_ fun next => ?_
        · rw [done.inv.clock_eq, post.now_eq]
          exact Nat.le_succ _
        · have settled := next.before inv hquiet behind
          exact done.clean_from _ (stays.le.trans (Nat.le_succ _))
            (post.clean_next (start.clean settled) (start.clean_next settled next)).settled
      exact ⟨s1, out', all, hwr, post.len_eq, by rw [h14]; exact post.drop_eq, hpad_len, done.rel, done.at_time,
        done.on_time, hnext⟩
    · intro hlat now s' hwant _
      subst hlat
      exact later6_wakes deps inv hhop (hlater rfl).2 hwant
    · intro f heq now
      subst heq
      have hstep := hnever f rfl
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact onTime_of_cleanAt hrun hrun_es inv inv hquiet (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon⟩

/-- The mutable header preserves the Link refinement while it records the hint. -/
theorem link_header_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h) :
    ∃ o prepared, lm.layer.header s rq = ok (o, prepared) ∧ TopRel c prepared l h ∧
      lm.layer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, lm.layer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal lm.layer prepared hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, TopRel c prepared (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', lm.layer.want prepared now rq = ok s' →
        ((∃ s₀, lm.layer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, lm.layer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy lm.takes s' now ∧
        ∀ s'', lm.layer.prepare s' now = ok (none, s'') →
          ∃ w, lm.layer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        TopRel c prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨answer, before, _⟩ := link_header_answer_spec deps rq hrel
  have read := (LinkEffect.header_effect lm.mem s rq answer).mp before
  obtain ⟨q, related⟩ := hrel
  obtain ⟨prepared, header, stable, frame, coh⟩ :=
    LinkLayerArp.header_from_run_stable s rq (LinkLayerArp.LinkCoherent.of_stateInv related.inv) answer read
  have stillRelated : TopRel c prepared l h := by
    refine ⟨q, related.runs, related.kept, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [frame]
      exact LinkLayerArp.stateInv_with_hint related.inv _ (by rwa [← frame])
    · rw [frame]
      exact related.solicit_at
    · rw [frame]
      exact related.cap_fresh
    · rw [frame]
      exact related.quiet
    · rw [frame]
      exact related.ns_late
    · rw [frame]
      exact related.quiet_next
  obtain ⟨answer', answerEq, nowCase, laterCase, neverCase⟩ := link_header_answer_spec deps rq stillRelated
  have same := LinkEffect.header_answer_of_ok lm.mem prepared prepared rq answer stable
  rw [same, ok.injEq] at answerEq
  subst answer'
  refine ⟨answer, prepared, header, stillRelated, stable, fun hd now => ?_, ?_, neverCase⟩
  · obtain ⟨len, least, sent, refused⟩ := nowCase hd now
    refine ⟨len, least, fun now out room size => ?_, refused⟩
    obtain ⟨s', out', es, ran, length, kept, wire, rel, at', on, -⟩ := sent now out room size
    exact ⟨s', out', es, ran, length, kept, wire, rel, at', on⟩
  intro later now wanted want condition
  have leave := LinkEffect.header_without_destination lm.mem s rq answer read (by
    intro hd h
    rw [later] at h
    cases h)
  rw [leave, ok.injEq, Prod.mk.injEq] at header
  obtain ⟨-, rfl⟩ := header
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok lm.mem wanted waiting rq .Later checked)

/-- A sent packet leaves nothing late, at the time of the call or the time after: the rules that
could still be met then before the packet can be met then after it. -/
theorem link_wrap_next_spec {c : _root_.Link.Calls.Config} (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {prepared : lm.State}
    (asked : lm.layer.header s rq = ok (.Now hd, prepared)) (now : U64) (out : Slice U8)
    (room : hd.len.val ≤ out.length) (size : out.length - hd.len.val = rq.bytes.val) :
    ∃ s' out' es, lm.layer.wrap prepared now rq out = ok (s', out') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
        .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1) := by
  obtain ⟨answer, prepared', again, related, repeated, -⟩ := link_header_spec deps rq hrel
  rw [asked, ok.injEq, Prod.mk.injEq] at again
  obtain ⟨rfl, rfl⟩ := again
  obtain ⟨answer', read, sends, -⟩ := link_header_answer_spec deps rq related
  rw [LinkEffect.header_answer_of_ok lm.mem prepared prepared rq _ repeated, ok.injEq] at read
  subst read
  obtain ⟨-, -, sent, -⟩ := sends hd rfl
  obtain ⟨s', out', es, ran, -, -, -, rel, at', on, next⟩ := sent now out room size
  exact ⟨s', out', es, ran, rel, at', on, next⟩

end LinkLayerTop
