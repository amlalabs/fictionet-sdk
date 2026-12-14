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
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `NeighbourTimerSpecPost`, `neighbour_timer_spec`, `timers_loop1_ns_unsendable`, `TimersLoop1SpecPost`, `timers_loop1_spec`, `TimersSpecPost`, and more. -/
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

/-- What `neighbour_timer_spec` gives about `s'`, `es`, `q'`. -/
structure NeighbourTimerSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (n : nd.Neighbour6) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s'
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
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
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
          rw [← hn_cf.since_eq hlive]; exact hel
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
                (by simpa [nd.MAX_MULTICAST_SOLICIT] using hlt3))
            | exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc
                (by simpa [nd.MAX_UNICAST_SOLICIT] using hlt3))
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
          · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.since_eq hlive]; exact hel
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
                (by rw [hsent3, nd.MAX_MULTICAST_SOLICIT]; decide))).trans (by simp [LinkEffect.no_actions_eq])
            | exact (LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc
                (by rw [hsent3, nd.MAX_UNICAST_SOLICIT]; decide))).trans (by simp [LinkEffect.no_actions_eq])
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
          dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.since_eq hlive]; exact hel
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

/-- Helper for the `nsUnsendable` branch inside `discovery.Link.timers_loop1`. -/
theorem timers_loop1_ns_unsendable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn_get : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn_nz : n.want_ns ≠ .Nothing) (hno_ass : ¬ ∃ a, q.nd.assigned a = true) :
    let sent1 := core.num.U8.saturating_add n.sent 1#u8
    ∃ dl1 s' es q',
      discovery.active_at (core.num.U64.saturating_add s.now s.nd.retrans_ms) = ok dl1 ∧
      s' = { s with
        nd := { s.nd with
          cache := arrayMutBack s.nd.cache
            (s.nd.cache.to_slice.set place { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }) } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      StateInv c s' q' := by
  intro sent1
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
  have hn_cf := inv.cache_fields n hn_mem hnz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hn_cf.want_ns_sent hwn_nz
  obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit n.want_ns = some act := by
    cases h : n.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
  obtain ⟨dl1, hdl1, hdl1v, hdl1_lt⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
    rw [hdl1v, Library.u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  have hsent1_val : sent1.val = n.sent.val + 1 := by
    have h := UScalar.saturating_add_val_eq n.sent 1#u8
    change sent1.val = min (UScalar.max .U8) (n.sent.val + (1#u8).val) at h
    have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [U8.max, U8.numBits]
    have h1 : (1#u8).val = 1 := rfl
    omega
  let n1 : nd.Neighbour6 := { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
  let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache (s.nd.cache.to_slice.set place n1)
  have hc_val : c_arr.val = s.nd.cache.val.set place.val n1 := by
    have hb : (s.nd.cache.to_slice.set place n1).val = s.nd.cache.val.set place.val n1 := by
      rw [slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  let s' : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State := { q with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (ip6Of n.address, act),
      sent := fun x => if x = ip6Of n.address then q.nd.sent x + 1 else q.nd.sent x,
      since := fun x => if x = ip6Of n.address then s.now.val else q.nd.since x,
      missedDeadline := m } }
  have hmem_ns : (ip6Of n.address, act) ∈ q.nd.owedNs := by
    apply inv.owedNs_perm.symm.subset
    exact List.mem_filterMap.mpr ⟨n, hn_mem, by simp [hnz, hact_eq]⟩
  have hstep : _root_.Link.Calls.Step c q (.nsUnsendable s.now.val (ip6Of n.address) act) q' := by
    refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ipv6_on := inv.ipv6_enabled, owed := hmem_ns, unassigned := hno_ass, missed := hm, next := ?_ }⟩
    dsimp only [q']; rw [state_at_self q s.now.val inv.clock_eq]
  have hn_el : s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl) = n := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : place.val < s.nd.cache.val.length)
    rw [hn_get] at h; exact Option.some.inj h.symm
  have hother_ne : ∀ j < 8, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn_get (heq ▸ hnz) hnz heq
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  refine ⟨dl1, s', [.nsUnsendable s.now.val (ip6Of n.address) act], q', hdl1, rfl, runs_single_step hstep,
    fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, ?_⟩
  exact
    (LinkStateFrame.inv_frame hinv_m [.ndCache] [.ndCache, .ndSince, .ndSent, .ndOwedNs]
      (by frame_same [hfind, hfd_s, hfm.1, hf1, hf0])
      (by frame_same)
      (by
        state_frame_rest
        case owedNdRel => exact hinv_m.owed_nd_rel
        case cacheTokens =>
          change ∀ row ∈ c_arr.val, _
          rw [hc_val]
          exact cacheTokens_set _ _ n1 inv.cache_tokens (fun valid live incomplete =>
            inv.cache_tokens n hn_mem valid live incomplete)
        case activeCountLt =>
          change activeCount c_arr.val ≤ 8; rw [hc_val]
          have h1 := activeCount_set s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
          rw [hn_el] at h1
          have : activeCount (s.nd.cache.val.set place.val n1) = activeCount s.nd.cache.val :=
            Nat.add_right_cancel h1
          rw [this]; exact inv.active_count_le
        case cacheNodup =>
          intro i j hi hj hij x y hx hy h1nz h2nz
          change c_arr.val[i]? = some x at hx; change c_arr.val[j]? = some y at hy; rw [hc_val] at hx hy
          by_cases hi0 : i = place.val
          · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hx; cases hx
            rw [List.getElem?_set_ne hij] at hy
            exact Ne.symm (hother_ne j hj (Ne.symm hij) y hy)
          · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
            by_cases hj0 : j = place.val
            · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hy; cases hy
              exact hother_ne i hi hi0 x hx
            · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
              exact inv.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
        case cacheNonmcast =>
          intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self]; exact inv.cache_nonmcast n hn_mem hnz
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
        case cacheEq =>
          intro a; dsimp only [q', s']; rw [hc_val]
          rw [inv.cache_eq a]
          have hfind := cache_find?_set_other s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun _ j hj hne nb hnb => hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a
          rw [hfind, hn_el]; dsimp only [n1]
          by_cases ha : a = ip6Of n.address
          · subst ha
            have hfd_s : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of n.address)) = some n := by
              have hcf := cache_find_iff_place s.nd n.address place (by omega)
                (fun h => absurd h hnz) (fun _ => ⟨hnz, n, hn_get, rfl⟩)
                (fun _ j hj nb hnb => hother_ne j (by omega) (by omega) nb hnb)
              rw [ite_eq_left hpl, hn_get] at hcf; exact hcf
            rw [hfd_s]; simp [hnz]
          · simp [ha]
        case cacheFields =>
          intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self]
            have hlive_n : n.failed = false := live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz
            refine { since_eq := fun _ => by simp [n1, q']
                     since_le := by simp [s', n1]
                     sent_eq := fun _ => by simp [n1, q', hsent1_val, hn_cf.sent_eq hlive_n]
                     sent_le := by simp [n1, hsent1_val]; omega
                     unicast_resolved := by simp [n1]
                     multicast_incomplete := by simp [n1]
                     want_ns_sent := by simp [n1]
                     not_loopback := fun h => hn_cf.not_loopback h
                     deadline_eq := fun _ => by dsimp only [s', n1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val]
                     spaced_le := hn_cf.spaced_le }
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            have hne_a := hother_ne j hj8 hjp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of n.address :=
              fun e => hne_a (ip6Of_inj e)
            have hcf := inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
            have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                cacheDeadline s.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := rfl
            simpa [q', hne_ip, hdl_eq] using hcf
        case cacheFailed =>
          change ∀ x ∈ c_arr.val, _
          rw [hc_val]
          exact cacheFailed_set _ _ _ inv.cache_failed (fun hz hf =>
            absurd (inv.cache_failed n (List.mem_of_getElem? hn_get) hz hf).2.1 hwn_nz)
        case ndCooldown =>
          change NdCooldownInv c_arr.val s.now.val q'.nd
          rw [hc_val]
          have live : n.failed = false := by
            cases failed : n.failed
            · rfl
            · exact (hwn_nz (inv.cache_failed n hn_mem hnz failed).2.1).elim
          refine inv.nd_cooldown.writeWithoutFailure hn_get (by simp [live]) ?_ rfl
          simp [n1, live]
        case owedNsPerm =>
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
          have hfm := filterMap_set_perm f s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
          have hf0 : (f (s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl))).toList = [(ip6Of n.address, act)] := by
            rw [hn_el]; simp [f, hnz, hact_eq]
          have hf1 : (f n1).toList = [] := by simp [f, n1, readSolicit]
          change (q.nd.owedNs.erase (ip6Of n.address, act)).Perm (c_arr.val.filterMap f)
          rw [hc_val, hfm.1, hf1, List.append_nil]
          have hop : q.nd.owedNs.Perm (s.nd.cache.val.filterMap f) := inv.owedNs_perm
          have hp1 := (hfm.2 ▸ hop).erase (ip6Of n.address, act)
          rw [hf0] at hp1
          have hrot : (((s.nd.cache.val.take place.val).filterMap f ++ [(ip6Of n.address, act)] ++
              (s.nd.cache.val.drop (place.val + 1)).filterMap f)).Perm
              ((ip6Of n.address, act) :: ((s.nd.cache.val.take place.val).filterMap f ++
                (s.nd.cache.val.drop (place.val + 1)).filterMap f)) := by
            simpa only [List.append_assoc, List.singleton_append] using (List.perm_middle (a := (ip6Of n.address, act))
              (l₁ := (s.nd.cache.val.take place.val).filterMap f)
              (l₂ := (s.nd.cache.val.drop (place.val + 1)).filterMap f))
          have hp2 := hp1.trans (hrot.erase (ip6Of n.address, act))
          simpa [List.erase_cons_head] using hp2
        case nsTimesBound =>
          intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | h2
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            by_cases hjp : j = place.val
            · subst hjp; rw [hn_el] at hnba hnl
              left; refine ⟨n1, ?_, hnz, hnba, l, hnl, htl⟩
              change n1 ∈ c_arr.val; rw [hc_val]
              have hms : (s.nd.cache.val.set place.val n1)[place.val]'(by rw [List.length_set]; exact hj) = n1 := List.getElem_set_self _
              have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := place.val) (by rw [List.length_set]; exact hj)
              rw [hms] at hmem; exact hmem
            · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
              change _ ∈ c_arr.val; rw [hc_val]
              have hms : (s.nd.cache.val.set place.val n1)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
              have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := j) (by rw [List.length_set]; exact hj)
              rw [hms] at hmem; exact hmem
          · refine Or.inr ⟨fun nb hnb => uncached_set (i := place.val) (n' := n1) h2.1 (fun _ => h2.1 n hn_mem hnz) nb
              (by change nb ∈ c_arr.val at hnb; rwa [hc_val] at hnb), h2.2⟩
        case cacheSpacedLeSince =>
          intro nb hnb hnbz l hl; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self] at hl ⊢; exact hn_cf.spaced_le l hl
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
            exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
        case dueBoundFld =>
          obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
          refine ⟨d1, d2, ?_, d4⟩
          intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self]
            refine ⟨?_, fun h => absurd rfl h⟩
            have hd_lt : s.due.val ≤ U64.max - 1 := by
              have := (d3 n hn_mem hnz).2 hwn_nz; unfold activeAt at this; omega
            dsimp only [s', n1]; rw [hdl1_val]; unfold activeAt; omega
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
            exact d3 _ (List.getElem_mem (by simpa using hj)) hnbz))

/-- What `timers_loop1_spec` gives about `s'`, `es`, `q'`. -/
structure TimersLoop1SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop1 Mem s s.now place = ok
      (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
       s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
       s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
       s'.upward_notices,
       s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral)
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

/-- Loop invariant for `discovery.Link.timers_loop1`. -/
theorem timers_loop1_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q → ∀ (place : Usize),
      place.val ≤ 8 → 8 - place.val = k →
      s.due.val ≤ s.now.val →
      ∃ s' es q', TimersLoop1SpecPost c s q place s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv place hpl hdiff _
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv place hpl hdiff hdue_le
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    -- One iteration body of `timers_loop1`
    have hbody : ∃ s1 es1 q1,
        (if n.address != 0#u128 then do
            let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i1 ← nd.Nd.assigned_source Mem s.nd
            if (¬ b) && (i1 = 0#u128) then do
              let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
              let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
              let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
              let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
              let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
                else ok (entry.deadline, fun s3 => s3)
              let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
              let s4 := back s3
              let t := as_mut_back s4
              ok { s with nd := { s.nd with cache := t } }
            else
              let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              if b1 && (n.deadline <= s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ } else ok s
          else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with
            cache := s1.nd.cache, routers := s1.nd.routers, dests := s1.nd.dests,
            generation := s1.nd.generation, ns_unheld := s1.nd.ns_unheld,
            router_told := s1.nd.router_told, router_next := s1.nd.router_next }
          owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len
          due := s1.due } ∧
        s1.due.val ≤ s.due.val ∧
        StateInv c s1 q1 := by
      by_cases hnz : n.address = 0#u128
      · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
        simp [hnz]
      · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
          (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
        have hno_ass : asrc = 0#u128 → ¬ ∃ a, q.nd.assigned a = true := by
          intro haz; rintro ⟨a, ha⟩
          unfold _root_.Link.Calls.NdState.assigned at ha
          rw [inv.own_eq, List.any_eq_true] at ha
          obtain ⟨x, hx, hxp⟩ := ha
          obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
          cases hst : o.state <;> simp [hst] at hfm
          · subst hfm; simp at hxp
          · exact hasrc_z haz o ho hst
        cases hwn : n.want_ns with
        | Nothing =>
          have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
          have hd_nT : decide (¬ True) = false := by decide
          by_cases hdl : n.deadline ≤ s.now
          · have hd_dl : decide (n.deadline ≤ s.now) = true := decide_eq_true hdl
            obtain ⟨s1, es1, q1, neighbour_timer_post⟩ :=
              neighbour_timer_spec inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
            have hnt := neighbour_timer_post.run
            have hr1 := neighbour_timer_post.runs
            have hs1 := neighbour_timer_post.silent
            have h1eq := neighbour_timer_post.frame
            have hdue1 := neighbour_timer_post.due_le
            have hinv1 := neighbour_timer_post.inv
            refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hdue1, hinv1⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and,
              Bool.false_eq_true, Bool.true_and, hd_dl, hrec_n, hnt]
          · have hd_dl : decide (n.deadline ≤ s.now) = false := decide_eq_false hdl
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and,
              Bool.false_eq_true, Bool.true_and, hd_dl]
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nF : decide (¬ False) = true := by decide
          by_cases has0 : asrc = 0#u128
          · obtain ⟨dl1, s1, es1, q1, hdl1, hs1_def, hr1, hs1, hinv1⟩ :=
              timers_loop1_ns_unsendable inv hdue_le place hpl8 n hn_get hnz hwn_nz (hno_ass has0)
            obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
            have hen0_eq : en0 = n := by
              have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8 : place.val < s.nd.cache.val.length)
              rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
            have hreach_ip := ((inv.cache_fields n (List.mem_of_getElem? hn_get) hnz).want_ns_sent hwn_nz).2
            have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true has0
            refine ⟨s1, es1, q1, ?_, hr1, hs1, by rw [hs1_def], by rw [hs1_def], hinv1⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_as0, Bool.true_and,
              array_as_mut_eq, hm0, lift]
            rcases hreach_ip with hrc | hrc <;>
              (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1];
               rw [hs1_def, hen0_eq, hb0v])
          · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
            have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false has0
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nF, hd_as0,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hdue1, hinv1⟩ := hbody
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hdue2, hinv'⟩ :=
      ih hinv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, hinv'⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
    simp only [array_as_ref_eq, Std.bind_ok, hn]
    exact (congrArg (fun r => Std.bind r (fun self1 => do let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1)) hs1_exec).trans
      (by rw [Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop2)

/-- What `timers_spec` gives about `s'`, `es`, `q'`. -/
structure TimersSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  routers_live : (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧
      s'.arp_due = s.arp_due ∧ s'.nd.own_len = s.nd.own_len ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'
  deferred_eq : s'.deferred = s.deferred
  serial_eq : s'.resolution_serial = s.resolution_serial

/-- Full spec for `discovery.Link.timers` (when `s.due ≤ s.now`):
runs DAD timers, neighbor timers (and `nsUnsendable`), router expirations, RS solicitation
window expiration, and recomputes `due := next_due`, preserving `StateInv` and leaving all
remaining routers strictly live. -/
theorem timers_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q', TimersSpecPost c s q s' es q' := by
  obtain ⟨s1, es0, q1, timers_loop0_post⟩ :=
    timers_loop0_spec s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_post.run
  have hruns0 := timers_loop0_post.runs
  have hsil0 := timers_loop0_post.silent
  have hs1_eq := timers_loop0_post.frame
  have hinv1 := timers_loop0_post.inv
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, es1, q2, timers_loop1_post⟩ :=
    timers_loop1_spec 8 hinv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue_le)
  have hl1 := timers_loop1_post.run
  have hruns1 := timers_loop1_post.runs
  have hsil1 := timers_loop1_post.silent
  have hs2_eq := timers_loop1_post.frame
  have hinv2 := timers_loop1_post.inv
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, es2, q3, timers_loop2_post⟩ :=
    timers_loop2_spec 2 hinv2 0#usize (by decide) rfl
  have hl2 := timers_loop2_post.run
  have hruns2 := timers_loop2_post.runs
  have hsil2 := timers_loop2_post.silent
  have hn3_eq := timers_loop2_post.frame
  have hs3_now : n3.now = s.now := by rw [hn3_eq, hs2_now]
  have hlive3 := timers_loop2_post.routers_live
  have hinv3 := timers_loop2_post.inv
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.nd.enabled_at 1001#u64 = ok (decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.nd.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.nd.solicit_at
  let s4_pre : ArrayLink := { n3 with nd := { n3.nd with solicit_at := sol3 } }
  obtain ⟨d4, hd4, hd4_bound, _⟩ := next_due_spec s4_pre (by change n3.nd.own_len.val ≤ 4; exact hinv3.own_len_le)
  let s' : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s' := by
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    change (do
      let p ← discovery.Link.timers_loop1 Mem s1 s.now 0#usize
      let afterLoop := linkOfFields p
      let routerFields ← discovery.Link.timers_loop2 Mem afterLoop s.now 0#usize
      let afterRouters := linkOfFields routerFields
      let i32 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s.now afterRouters.nd.enabled_at i32
      let i33 ← if ((afterRouters.nd.solicit_at ≤ s.now) && (afterRouters.nd.solicitations = 0#u8)) && b then ok core.num.U64.MAX else ok afterRouters.nd.solicit_at
      let prepared := { afterRouters with nd := { afterRouters.nd with solicit_at := i33 } }
      let i34 ← discovery.Link.next_due Mem prepared
      ok { prepared with due := i34 }) = ok s'
    rw [← hs1_now, hl1, Std.bind_ok]; dsimp only [linkOfFields]
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now]
    change (do
      let delay ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let expired ← elapsed s.now n3.nd.enabled_at delay
      let solicit ← if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && expired
        then ok core.num.U64.MAX else ok n3.nd.solicit_at
      let prepared := { n3 with nd := { n3.nd with solicit_at := solicit } }
      let due ← discovery.Link.next_due Mem prepared
      ok { prepared with due := due }) = ok s'
    rw [h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.nd.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok]
    change (do let i34 ← discovery.Link.next_due Mem s4_pre; ok { s4_pre with due := i34 }) = ok s'
    rw [hd4, Std.bind_ok]
  have hs'_live : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz; change r ∈ n3.nd.routers.val at hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [n3.nd.routers.property] at hj; exact hj
    exact hs2_now ▸ hlive3 j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
  have hruns_all := runs_append hruns0 (runs_append hruns1 hruns2)
  have hsil_all : ∀ e ∈ es0 ++ (es1 ++ es2), SilentAt c s.now.val e :=
    fun e he => (List.mem_append.mp he).elim (hsil0 e)
      (fun h => (List.mem_append.mp h).elim (fun h1 => hs1_now ▸ hsil1 e h1) (fun h2 => hs2_now ▸ hsil2 e h2))
  have hinv' : StateInv c s' q3 :=
    (LinkStateFrame.inv_frame hinv3 [.due, .ndSolicitAt] []
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case rsSolicitAt =>
          intro hne; dsimp only [s', s4_pre, sol3] at hne
          split_ifs at hne with hcond
          · exact absurd rfl hne
          · exact hinv3.rs_solicit_at hne
        case dueBoundFld =>
          exact hd4_bound))
  refine ⟨s', es0 ++ (es1 ++ es2), q3, ht_exec, hruns_all, hsil_all, hs3_now, hs'_live,
    ⟨by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     owed_up_len_le_of_silent_runs inv hinv' hruns_all hsil_all,
     ⟨by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre, sol3]; split_ifs
         · exact Or.inr rfl
         · exact Or.inl (by rw [hn3_eq, hs2_eq, hs1_eq])⟩⟩,
    hinv', by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
    by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq]⟩

end LinkLayerNdCore
