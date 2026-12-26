import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Apply6Unreach
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PassRouterNud
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `NeighboursTimed`, `NeighbourTimerSpecPost`, `neighbour_timer_spec`. -/
open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- The timers of neighbors take the link from `s` to `s'` by steps of the RFC that nobody sees. -/
structure NeighboursTimed (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld,
        router_told := s'.nd.router_told, router_next := s'.nd.router_next }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  due_le : s'.due.val ≤ s.due.val
  inv : StateInv c s' q'

theorem NeighboursTimed.refl {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) : NeighboursTimed c s q s [] q :=
  ⟨.nil rfl, by simp, rfl, le_rfl, inv⟩

theorem NeighboursTimed.now_eq {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (timed : NeighboursTimed c s q s' es q') : s'.now = s.now := by
  rw [timed.frame]

theorem NeighboursTimed.trans {c : _root_.Link.Calls.Config} {s₁ s₂ s₃ : ArrayLink} {q₁ q₂ q₃ : _root_.Link.Calls.State}
    {es es' : List _root_.Link.Calls.Ev} (first : NeighboursTimed c s₁ q₁ s₂ es q₂) (second : NeighboursTimed c s₂ q₂ s₃ es' q₃) :
    NeighboursTimed c s₁ q₁ s₃ (es ++ es') q₃ where
  runs := runs_append first.runs second.runs
  silent e member := (List.mem_append.mp member).elim (first.silent e) fun later => first.now_eq ▸ second.silent e later
  frame := by rw [second.frame, first.frame]
  due_le := second.due_le.trans first.due_le
  inv := second.inv

/-- What `neighbour_timer_spec` gives about `s'`, `es`, `q'`. -/
structure NeighbourTimerSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (n : nd.Neighbour6) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop
    extends NeighboursTimed c s q s' es q' where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s'

/-- Full spec for `discovery.Link.neighbour_timer`: handles a failed row's cooldown end,
`ReachableTimeout`, `DelayTimeout`, and `RetransTimeout` (both `sent < 3`
re-solicitation and `sent = 3` deletion/unreachable). -/
theorem neighbour_timer_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn : n.want_ns = .Nothing)
    (hFailedDue : n.failed = true → n.deadline.val ≤ s.now.val) :
    ∃ s' es q', NeighbourTimerSpecPost c s q n s' es q' := by
  by_cases hfl : n.failed = true
  · obtain ⟨s', es, q', hrun, hruns, hsil, hframe, hdue, hinv⟩ :=
      neighbour_timer_failed inv place hpl n hn hnz hfl (hFailedDue hfl)
    exact ⟨s', es, q', { run := hrun, runs := hruns, silent := hsil, frame := by rw [hframe], due_le := hdue, inv := hinv }⟩
  have hlive : n.failed = false := by simpa using hfl
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hjp : j = place.val := by
      by_contra hne
      exact inv.cache_nodup j place.val hj8 hpl hne _ _ (List.getElem?_eq_getElem hj) hn (ha ▸ hnz) hnz ha
    subst hjp
    have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
  have hq_cache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) :=
    neighbour_cache_read inv place hpl n hn hnz hlive
  have hnot_owed_ns : (ip6Of n.address, _root_.Link.Nd.Host.Action.multicastNs) ∉ q.nd.owedNs ∧
      (ip6Of n.address, _root_.Link.Nd.Host.Action.unicastNs) ∉ q.nd.owedNs := by
    constructor <;> intro hmem
    all_goals
      have h1 := inv.owedNs_perm.subset hmem
      obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp h1
      by_cases h0 : (nb.address == 0#u128) = true
      · simp [h0] at hfp
      · simp only [h0] at hfp
        cases hnbw : nb.want_ns <;> simp [readSolicit, hnbw] at hfp
        all_goals
          have ha : nb.address = n.address := ip6Of_inj hfp
          have heq := huniq nb hnb ha
          rw [heq, hwn] at hnbw; cases hnbw
  cases hrc : n.entry.reach with
  | Stale =>
    refine ⟨s, [], q,
      { run := ?_,
        runs := .nil rfl,
        silent := by simp,
        frame := rfl,
        due_le := le_refl _,
        inv := inv }⟩
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc]
  | Reachable =>
    by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · obtain ⟨s', es, q', nb', aged_post⟩ :=
        neighbour_timer_aged_spec inv place hpl n hn hnz hrc hel
      exact ⟨s', es, q', { run := aged_post.run, runs := aged_post.runs, silent := aged_post.silent,
                           frame := by rw [aged_post.frame], due_le := aged_post.due_le, inv := aged_post.inv }⟩
    · have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      refine ⟨s, [], q,
        { run := ?_,
          runs := .nil rfl,
          silent := by simp,
          frame := rfl,
          due_le := le_refl _,
          inv := inv }⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  | Delay =>
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
    by_cases hel : n.since.val + 5000 ≤ s.now.val
    · have hel_t : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok true := by
        rw [elapsed_spec, h5000, decide_eq_true hel]
      let after1 : Option nd.Entry := some { n.entry with reach := .Probe }
      let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
      have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (after1, acts) := by
        exact LinkEffect.nud_step_delay_timeout hrc
      obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
      have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) .delayTimeout)
          (apply6QBase s q n.address after1 acts discovery.Confirmed.No m) := by
        refine LinkStep.nud_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], kind := Or.inr (Or.inl rfl), timer := ?_, missed := hm, selects := (fun hp => by rw [_root_.Link.Calls.NdState.passesRouter_delayTimeout] at hp; cases hp), next := ?_ }⟩
        · dsimp only [_root_.Link.Nd.Host.TimerAfter, _root_.Link.Nd.Host.delayFirstProbeTime]
          rw [← hn_cf.settled_since hlive (by simp [hrc])]; exact hel
        · rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _ (_root_.Link.Calls.NdState.passesRouter_delayTimeout _ _ _)]
          dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
          rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
          have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) .delayTimeout =
              (after1.map readEntry, readActions acts) := by
            dsimp only [after1, acts]
            cases hne : n.entry with
            | mk rc lk rt =>
              rw [hne] at hrc; dsimp only at hrc; subst hrc
              simp [readEntry, readReach, readActions, LinkEffect.no_actions_eq, _root_.Link.Nd.Host.nudStep]
          rw [hnud_r]
          have hnotFail : (readActions acts).contains .addressUnreachable = false := by
            rw [readActions_contains_unreach]; simp [acts, LinkEffect.no_actions_eq]
          simp only [Bool.false_and, hnotFail, Bool.false_eq_true, ↓reduceIte]
          have hsince_eq : (fun x => if x = ip6Of n.address ∧ acts.solicit ≠ .Nothing then s.now.val
              else ((q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp).since x) =
              ((q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp).since := by
            funext x; split_ifs with hx
            · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hq_cache_n, after1, readEntry, readReach, hrc]
            · rfl
          have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 32 else none) =
              (q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp := by
            simp [acts, LinkEffect.no_actions_eq, readActions, _root_.Link.Calls.NdState.act]
          rw [hact_eq]; simp only [hsince_eq]
      have hne1 : n.address ≠ 1#u128 := hn_cf.not_loopback (Or.inr (Or.inl hrc))
      obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, _, hinv'⟩ :=
        apply6_spec inv n.address after1 acts discovery.Confirmed.No m hm
          hnz hn_nm
          (fun _ _ _ => hne1)
          ⟨by simp [acts], fun _ => ⟨{ n.entry with reach := .Probe }, rfl, rfl⟩⟩
          (fun _ _ _ _ => by simp [acts])
          (by simp [acts, LinkEffect.no_actions_eq])
          (fun _ nb hnb hna hsame => by rw [huniq nb hnb hna] at hsame; simp [after1, hrc] at hsame)
          (fun _ _ hall => absurd rfl (hall n hn_mem))
          (fun _ _ hall => absurd rfl (hall n hn_mem)) false
          (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
          (fun en proposal incomplete => by simp [after1] at proposal; subst en; cases incomplete)
          (hkeep := by simp [acts, LinkEffect.no_actions_eq])
      have hruns := hruns.resolve_right (fun refused => refused.fresh n hn_mem rfl)
      have baseSerial : (apply6QBase s q n.address after1 acts discovery.Confirmed.No m).nd.resolutionSerial =
          q.nd.resolutionSerial := by
        simp [after1, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Calls.NdState.act, readEntry, readReach]
      have serial : s'.resolution_serial = s.resolution_serial := UScalar.eq_of_val_eq
        (hinv'.resolution_serial_eq.symm.trans ((apply6_runs_keep_serial hruns hsil).trans
          (baseSerial.trans inv.resolution_serial_eq)))
      have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
        unfold discovery.Link.neighbour_timer
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
        exact happly
      exact ⟨s', .nud s.now.val (ip6Of n.address) .delayTimeout :: es, q',
        { run := hnt_exec,
          runs := runs_append (runs_single_step hstep_nud) hruns,
          silent := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
          frame := by
            have told := congrArg (fun state : ArrayLink => state.nd.router_told) hs'_eq
            have next := congrArg (fun state : ArrayLink => state.nd.router_next) hs'_eq
            simpa only [serial, told, next] using hs'_eq,
          due_le := hpost.due_le,
          inv := hinv' }⟩
    · have hel_f : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok false := by
        rw [elapsed_spec, h5000, decide_eq_false hel]
      refine ⟨s, [], q,
        { run := ?_,
          runs := .nil rfl,
          silent := by simp,
          frame := rfl,
          due_le := le_refl _,
          inv := inv }⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  | Incomplete | Probe =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.retrans_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      by_cases hlt3 : n.sent.val < 3
      · let sol : nd.Solicit := match n.entry.reach with | .Incomplete => .Multicast | _ => .Unicast
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := sol }
        have hsol_ne : acts.solicit ≠ .Nothing := by
          dsimp only [acts, sol]; rw [hrc]; intro h; cases h
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          dsimp only [acts, sol]
          rw [hrc]
          first
            | exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc
                (by simpa [LinkEffect.max_multicast_solicit_eq] using hlt3))
            | exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc
                (by simpa [LinkEffect.max_unicast_solicit_eq] using hlt3))
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        have np : q.nd.passesRouter c.resolutionOwedUp (ip6Of n.address) (.retransTimeout n.sent.val) = false := by
          apply _root_.Link.Calls.NdState.passesRouter_of_not_failed
          rw [hq_cache_n]
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          simp [readEntry, readReach, _root_.Link.Nd.Host.nudStep,
            _root_.Link.Nd.Host.maxMulticastSolicit, _root_.Link.Nd.Host.maxUnicastSolicit, hlt3]
        have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) (.retransTimeout n.sent.val))
            (apply6QBase s q n.address (some n.entry) acts discovery.Confirmed.No m) := by
          have hqsent : q.nd.sent (ip6Of n.address) = n.sent.val := (hn_cf.sent_eq hlive).symm
          refine LinkStep.nud_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], kind := Or.inr (Or.inr ⟨by rw [hqsent], by rw [hq_cache_n]; simp [readEntry, readReach, hrc], hnot_owed_ns.1, hnot_owed_ns.2⟩), timer := ?_, missed := hm, selects := (fun hp => by rw [np] at hp; cases hp), next := ?_ }⟩
          · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.since_eq hlive hwn]; exact hel
          · rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _ np]
            dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
            rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
            have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) (.retransTimeout n.sent.val) =
                ((some n.entry).map readEntry, readActions acts) := by
              dsimp only [acts, sol]
              rcases hne : n.entry with ⟨rc, lk, rt⟩
              rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
              simp [readEntry, readReach, readActions, LinkEffect.no_actions_eq, _root_.Link.Nd.Host.nudStep,
                _root_.Link.Nd.Host.maxMulticastSolicit, _root_.Link.Nd.Host.maxUnicastSolicit, hlt3]
            rw [hnud_r]
            have hnotFail : (readActions acts).contains .addressUnreachable = false := by
              rw [readActions_contains_unreach]; simp [acts, LinkEffect.no_actions_eq]
            simp only [Option.map_some, Bool.false_and, eq_true hsol_ne, and_true,
              hnotFail, Bool.false_eq_true, ↓reduceIte]
            have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) (some (readEntry n.entry)) false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 32 else none) =
                (q.nd.setEntry s.now.val (ip6Of n.address) (some (readEntry n.entry)) false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp := by
              have hnu : (readActions acts).contains .addressUnreachable = false := by
                rw [readActions_contains_unreach]; simp [acts, LinkEffect.no_actions_eq]
              have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by
                simpa [List.contains_iff_mem] using hnu
              simp [_root_.Link.Calls.NdState.act, hnu']
            rw [hact_eq]
        have hne1 : n.address ≠ 1#u128 := by
          apply hn_cf.not_loopback; rw [hrc]; simp
        obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, _, hinv'⟩ :=
          apply6_spec inv n.address (some n.entry) acts discovery.Confirmed.No m hm
            hnz hn_nm
            (fun _ _ _ => hne1)
            ⟨fun h => ⟨n.entry, rfl, by simp [acts, sol, hrc] at h ⊢⟩,
             fun h => ⟨n.entry, rfl, by simp [acts, sol, hrc] at h ⊢⟩⟩
            (fun _ _ _ _ => hsol_ne)
            (by simp [acts, LinkEffect.no_actions_eq])
            (fun _ nb hnb hna _ => by rw [huniq nb hnb hna]; exact ⟨hwn, hlt3⟩)
            (fun _ _ hall => absurd rfl (hall n hn_mem))
            (fun _ _ hall => absurd rfl (hall n hn_mem)) false
            (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
            (fun en proposal incomplete => by
              obtain rfl := Option.some.inj proposal
              exact Or.inr ⟨n, hn_mem, rfl, hlive, incomplete⟩)
          (hkeep := by simp [acts, LinkEffect.no_actions_eq])
        have hruns := hruns.resolve_right (fun refused => refused.fresh n hn_mem rfl)
        have baseSerial : (apply6QBase s q n.address (some n.entry) acts discovery.Confirmed.No m).nd.resolutionSerial =
            q.nd.resolutionSerial := by
          simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act, hq_cache_n]
        have serial : s'.resolution_serial = s.resolution_serial := UScalar.eq_of_val_eq
          (hinv'.resolution_serial_eq.symm.trans ((apply6_runs_keep_serial hruns hsil).trans
            (baseSerial.trans inv.resolution_serial_eq)))
        have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
          unfold discovery.Link.neighbour_timer
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
          exact happly
        exact ⟨s', .nud s.now.val (ip6Of n.address) (.retransTimeout n.sent.val) :: es, q',
          { run := hnt_exec,
            runs := runs_append (runs_single_step hstep_nud) hruns,
            silent := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
            frame := by
              have told := congrArg (fun state : ArrayLink => state.nd.router_told) hs'_eq
              have next := congrArg (fun state : ArrayLink => state.nd.router_next) hs'_eq
              simpa only [serial, told, next] using hs'_eq,
            due_le := hpost.due_le,
            inv := hinv' }⟩
      · have hsent3_val : n.sent.val = 3 := by have := hn_cf.sent_le; omega
        have hsent3 : n.sent = 3#u8 := UScalar.eq_of_val_eq hsent3_val
        let acts : nd.Actions :=
          { routers := .Keep
            solicit := .Nothing
            queued := match n.entry.reach with | .Incomplete => .Unreachable | _ => .Keep }
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
          dsimp only [acts]
          rw [hrc]
          first
            | exact (LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc
                (by rw [hsent3, LinkEffect.max_multicast_solicit_eq]; decide))).trans (by simp [LinkEffect.no_actions_eq])
            | exact (LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc
                (by rw [hsent3, LinkEffect.max_unicast_solicit_eq]; decide))).trans (by simp [LinkEffect.no_actions_eq])
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        let qNext :=
          if acts.queued = .Unreachable then apply6FailureQBase s q n.address m
          else apply6QBase s q n.address none acts discovery.Confirmed.No m
        have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) (.retransTimeout 3) =
            (none, readActions acts) := by
          dsimp only [acts]
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          simp [readEntry, readReach, readActions, _root_.Link.Nd.Host.nudStep,
            _root_.Link.Nd.Host.maxMulticastSolicit, _root_.Link.Nd.Host.maxUnicastSolicit]
        have hstep_nud (router : Option _root_.Link.Nd.Ip6)
            (hsel : q.nd.passesRouter c.resolutionOwedUp (ip6Of n.address) (.retransTimeout 3) = true →
              (q.nd.passedNud c s.now.val (ip6Of n.address) (.retransTimeout 3)).DefaultRouter router)
            (q' : _root_.Link.Calls.State)
            (hnext : q' = { q.at s.now.val with nd :=
              { q.nd.afterNud c s.now.val (ip6Of n.address) (.retransTimeout 3) router with missedDeadline := m } }) :
            _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) (.retransTimeout 3) router) q' := by
          have hqsent : q.nd.sent (ip6Of n.address) = 3 := by rw [← hn_cf.sent_eq hlive, hsent3_val]
          refine LinkStep.nud_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], kind := Or.inr (Or.inr ⟨by rw [hqsent], by rw [hq_cache_n]; simp [readEntry, readReach, hrc], hnot_owed_ns.1, hnot_owed_ns.2⟩), timer := ?_, missed := hm, selects := hsel, next := hnext }⟩
          dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.since_eq hlive hwn]; exact hel
        have hq_next (hspace : acts.queued = .Unreachable → s.owed_up_len.val < 32) :
            qNext = { q.at s.now.val with nd :=
              { q.nd.applyNud c.resolutionOwedUp c.unreachableMs s.now.val (ip6Of n.address) (.retransTimeout 3)
                with missedDeadline := m } } := by
          · rw [state_at_self q s.now.val inv.clock_eq]
            unfold _root_.Link.Calls.NdState.applyNud
            rw [hq_cache_n]
            have hact_sol : acts.solicit = .Nothing := rfl
            rw [hnud_r]
            have hfail := readActions_contains_unreach acts
            have hnotBlocked : ((readActions acts).contains .addressUnreachable &&
                c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) = false := by
              by_cases hf : acts.queued = .Unreachable
              · have hlen : q.nd.owedUp.length < 32 := by
                  rw [inv.owed_up_eq]
                  simpa [ringElems] using hspace hf
                rw [hfail]
                simp only [hf, decide_true, inv.maxResolutionOwedUp_eq, Option.any_some,
                  decide_eq_false (Nat.not_le.mpr hlen), Bool.and_false]
              · rw [hfail]
                simp only [hf, decide_false, Bool.false_and]
            simp only [hnotBlocked, Bool.false_eq_true, ↓reduceIte]
            have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 32 else none) =
                (q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp := by
              rw [inv.maxResolutionOwedUp_eq]
              cases hq_a : acts.queued
              · have hnu : (readActions acts).contains .addressUnreachable = false := by rw [readActions_contains_unreach, hq_a]; rfl
                have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by simpa [List.contains_iff_mem] using hnu
                simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.pushOwedUp_nil, hnu']
              · have hnu : (readActions acts).contains .addressUnreachable = false := by rw [readActions_contains_unreach, hq_a]; rfl
                have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by simpa [List.contains_iff_mem] using hnu
                simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.pushOwedUp_nil, hnu']
              · rfl
            have hsince_eq : (fun x => if x = ip6Of n.address then s.now.val
                else ((q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp).since x) =
                ((q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.resolutionOwedUp).since := by
              funext x; split_ifs with hx
              · subst hx; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hq_cache_n]
              · rfl
            let updated := (q.nd.setEntry s.now.val (ip6Of n.address) none false).act
              (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 32 else none)
            rw [hsince_eq, ← hact_eq]
            simp only [hfail]
            by_cases hf : acts.queued = .Unreachable
            · have eqActs : acts = { routers := .Keep, solicit := .Nothing, queued := .Unreachable } := by
                cases actualReach : n.entry.reach <;> simp [acts, actualReach] at hf ⊢
              let hop := ip6Of n.address
              let expiry := min (2 ^ 64 - 2) (s.now.val + s.unreachable_ms.val)
              let cooled := { updated with
                missedDeadline := m
                failedUntil := fun a => if a = hop then some expiry else updated.failedUntil a }
              have exactFailure : apply6FailureQBase s q n.address m = { q with nd := cooled } := by
                simp only [cooled, updated, eqActs, apply6FailureQBase, hop, expiry,
                  ↓reduceIte, Option.map_none, Option.any_none, Bool.and_false,
                  readConfirmed, ne_eq, not_true_eq_false, and_false,
                  _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              simp only [qNext, hf, decide_true, ↓reduceIte]
              simpa only [cooled, updated, hf, ↓reduceIte, expiry, hop, ← inv.unreachable_eq] using exactFailure
            · have exactQuiet : apply6QBase s q n.address none acts discovery.Confirmed.No m =
                  { q with nd := { updated with missedDeadline := m } } := by
                simp only [apply6QBase, updated, readConfirmed, Option.map_none, Option.any_none,
                  Bool.and_false, Bool.false_eq_true, hact_sol, ne_eq, not_true_eq_false, and_false,
                  ↓reduceIte]
              simp only [qNext, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
              simpa only [updated, hf, ↓reduceIte] using exactQuiet
        have hnt_of : ∀ s'', discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s'' →
            discovery.Link.neighbour_timer Mem s s.now n = ok s'' := by
          intro s'' happly
          unfold discovery.Link.neighbour_timer
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]
          simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
          exact happly
        by_cases hinc : n.entry.reach = .Incomplete
        · have hacts : acts = { routers := .Keep, solicit := .Nothing, queued := .Unreachable } := by
            simp [acts, hinc]
          obtain ⟨s', happly, hs'_eq, hdue, hres⟩ :=
            apply6_unreach_spec inv place hpl n hn hnz hlive hinc hwn m hm
          rw [← hacts] at happly
          rcases hres with ⟨hroom, hinv'⟩ | ⟨hfull, hss⟩
          · rw [ite_eq_left hroom] at happly
            have hmid : StateInv c s' { q.at s.now.val with nd :=
                { q.nd.applyNud c.resolutionOwedUp c.unreachableMs s.now.val (ip6Of n.address) (.retransTimeout 3)
                  with missedDeadline := m } } := by
              have hq := hq_next (fun _ => hroom)
              rw [show qNext = apply6FailureQBase s q n.address m from ite_eq_left (by rw [hacts])] at hq
              rw [← hq]; exact hinv'
            have hpasses : q.nd.passesRouter c.resolutionOwedUp (ip6Of n.address) (.retransTimeout 3) =
                (q.nd.routers (ip6Of n.address)).isSome := by
              have hlen : q.nd.owedUp.length < 32 := by
                rw [inv.owed_up_eq]
                simpa [ringElems] using hroom
              unfold _root_.Link.Calls.NdState.passesRouter
              rw [hq_cache_n, hnud_r, readActions_contains_unreach]
              simp [hacts, inv.maxResolutionOwedUp_eq, Nat.not_le.mpr hlen]
            obtain ⟨s'', router, hpass, hs''_eq, hsel, hinv''⟩ := nud_pass_router hmid hnz hpasses
            have hdue'' : s''.due = s'.due := by rw [hs''_eq]
            exact ⟨s'', [.nud s.now.val (ip6Of n.address) (.retransTimeout 3) router], _,
              { run := hnt_of s'' (happly.trans hpass),
                runs := runs_single_step (hstep_nud router hsel _ rfl),
                silent := fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
                frame := by rw [hs''_eq, hs'_eq],
                due_le := by rw [hdue'']; exact hdue,
                inv := hinv'' }⟩
          · rw [ite_eq_right hfull] at happly
            rw [hss] at happly
            exact ⟨s, [], q,
              { run := hnt_of s happly,
                runs := .nil rfl,
                silent := by simp,
                frame := rfl,
                due_le := le_refl _,
                inv := inv }⟩
        obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, _, hinv'⟩ :=
          apply6_spec inv n.address none acts discovery.Confirmed.No m hm
            hnz hn_nm
            (fun _ ha => by cases ha)
            ⟨by simp [acts], by simp [acts]⟩
            (fun _ ha => by cases ha)
            (by simp [acts])
            (by simp [acts])
            (fun _ ha => by cases ha)
            (fun _ ha => by cases ha) false (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive])) (by simp)
        have hruns := hruns.resolve_right Apply6Refusal.no_proposal
        have baseSerial : (apply6QBase s q n.address none acts discovery.Confirmed.No m).nd.resolutionSerial =
            q.nd.resolutionSerial := by
          simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]
        have serial : s'.resolution_serial = s.resolution_serial := UScalar.eq_of_val_eq
          (hinv'.resolution_serial_eq.symm.trans ((apply6_runs_keep_serial hruns hsil).trans
            (baseSerial.trans inv.resolution_serial_eq)))
        exact ⟨s', .nud s.now.val (ip6Of n.address) (.retransTimeout 3) :: es, q',
          { run := hnt_of s' happly,
            runs := runs_append (runs_single_step (by
            have hnotFail : acts.queued ≠ .Unreachable := by simp [acts]
            have np : q.nd.passesRouter c.resolutionOwedUp (ip6Of n.address) (.retransTimeout 3) = false := by
              apply _root_.Link.Calls.NdState.passesRouter_of_not_failed
              rw [hq_cache_n, hnud_r, readActions_contains_unreach]
              simp [hnotFail]
            refine hstep_nud none (fun hp => by rw [np] at hp; cases hp) _ ?_
            rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _ np, ← hq_next (fun h => (hnotFail h).elim)]
            simp [qNext, hnotFail])) hruns,
            silent := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
            frame := by
              have told := congrArg (fun state : ArrayLink => state.nd.router_told) hs'_eq
              have next := congrArg (fun state : ArrayLink => state.nd.router_next) hs'_eq
              simpa only [serial, told, next] using hs'_eq,
            due_le := hpost.due_le,
            inv := hinv' }⟩
    · have hel_f : elapsed s.now n.since s.nd.retrans_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      refine ⟨s, [], q,
        { run := ?_,
          runs := .nil rfl,
          silent := by simp,
          frame := rfl,
          due_le := le_refl _,
          inv := inv }⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

end LinkLayerNdCore
