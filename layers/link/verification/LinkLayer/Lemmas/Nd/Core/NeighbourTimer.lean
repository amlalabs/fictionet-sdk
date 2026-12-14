import LinkLayer.Effect.Header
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
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `Resolve6NowSpecPost`, `resolve6_now_spec`, `resolve6_now_cache_fresh`, `Resolve6SpecPost`, `resolve6_spec`. -/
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

/-- What `resolve6_now_spec` gives about `s'`, `es`, `q'`. -/
structure Resolve6NowSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6_now Mem s s.now address = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  owed_eq : s'.owed = s.owed
  owed_start_eq : s'.owed_start = s.owed_start
  owed_len_eq : s'.owed_len = s.owed_len
  cache_incomplete : (q.nd.cache (ip6Of address) = none → (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      RsFieldsUnchangedOrCleared s s' ∧
      s'.due.val ≤ s.due.val ∧
       (s'.due = core.num.U64.MAX →
         s' = s ∧
         (s'.owed_up_len = 0#usize →
           s.resolution_serial ≠ core.num.U64.MAX →
           address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
           (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
           ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
       s' = { s with
          resolution_serial := s'.resolution_serial
          nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address)))
  inv : StateInv c s' q'

theorem resolve6_now_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6NowSpecPost c s q address s' es q' := by
  obtain ⟨s', es, q', resolve6_now_spec_full_post⟩ := resolve6_now_spec_full inv address
  have h1 := resolve6_now_spec_full_post.run
  have h2 := resolve6_now_spec_full_post.runs
  have h3 := resolve6_now_spec_full_post.silent
  have h4 := resolve6_now_spec_full_post.now_eq
  have h5 := resolve6_now_spec_full_post.owed_eq
  have h6 := resolve6_now_spec_full_post.owed_start_eq
  have h7 := resolve6_now_spec_full_post.owed_len_eq
  have h8 := resolve6_now_spec_full_post.cache_incomplete
  have h9 := resolve6_now_spec_full_post.fields_kept
  have h10 := resolve6_now_spec_full_post.inv
  exact ⟨s', es, q', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Any non-empty neighbor cache row after `resolve6_now` either already existed in `s.nd.cache`
or was newly inserted with `since = s.now`. -/
theorem resolve6_now_cache_fresh {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (hrun : discovery.Link.resolve6_now Mem s s.now address = ok s') :
    s' = { s with
          resolution_serial := s'.resolution_serial
          nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
    ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now := by
  obtain ⟨s'', _, _, resolve6_now_spec_full_post⟩ := resolve6_now_spec_full inv address
  have hrun' := resolve6_now_spec_full_post.run
  obtain ⟨-, -, -, -, -, -, -, -, -, keptShape, -⟩ := resolve6_now_spec_full_post.fields_kept
  have hfresh := resolve6_now_spec_full_post.fresh
  rw [hrun, ok.injEq] at hrun'; subst hrun'
  exact ⟨keptShape, hfresh⟩

/-- What `resolve6_spec` gives about `s'`, `es`, `q'`. -/
structure Resolve6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6 Mem s s.now address = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'

/-- Full spec for `discovery.Link.resolve6`: skips zero/loopback/multicast, runs `timers` if
`s.now ≥ s.due`, and delegates to `resolve6_now`. -/
theorem resolve6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6SpecPost c s q address s' es q' := by
  have hdis_f := LinkEffect.ipv6_disabled_false Mem s inv.device_mtu_bounds.1
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (address.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rsFieldsUnchangedOrCleared_refl s, inv⟩
    unfold discovery.Link.resolve6; rw [hdis_f, Std.bind_ok, hmcast, Std.bind_ok]; simp only [Bool.false_or, hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    have htm : ∃ s1 es1 q1,
        (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1.now = s.now ∧ RsFieldsUnchangedOrCleared s s1 ∧ StateInv c s1 q1 := by
      by_cases hdue : s.due ≤ s.now
      · obtain ⟨s1, es1, q1, timers_post⟩ := timers_spec inv hdue
        have ht := timers_post.run
        have hr := timers_post.runs
        have hs := timers_post.silent
        have hnow1 := timers_post.now_eq
        obtain ⟨-, -, -, -, -, -, keptRs⟩ := timers_post.fields_kept
        have hinv1 := timers_post.inv
        exact ⟨s1, es1, q1, by rw [ite_eq_left hdue]; exact ht, hr, hs, hnow1, keptRs, hinv1⟩
      · exact ⟨s, [], q, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl, rsFieldsUnchangedOrCleared_refl s, inv⟩
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now, hrs1, hinv1⟩ := htm
    obtain ⟨s', es2, q', resolve6_now_post⟩ := resolve6_now_spec hinv1 address
    have hrn := resolve6_now_post.run
    have hruns2 := resolve6_now_post.runs
    have hsil2 := resolve6_now_post.silent
    have hs'_now := resolve6_now_post.now_eq
    obtain ⟨-, -, -, -, -, -, keptRs, -⟩ := resolve6_now_post.fields_kept
    have hinv' := resolve6_now_post.inv
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      hs'_now.trans hs1_now, rsFieldsUnchangedOrCleared_trans hrs1 keptRs, hinv'⟩
    unfold discovery.Link.resolve6
    rw [hdis_f, Std.bind_ok, hmcast, Std.bind_ok]
    simp only [Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte, hs1_exec, Std.bind_ok]
    rw [← hs1_now]; exact hrn

end LinkLayerNdCore
