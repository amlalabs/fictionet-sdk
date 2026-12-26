import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Lemmas.Arp.ResolveOwed
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePure
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.PassRouter
import LinkLayer.Lemmas.Nd.Core.PassRouterLength
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.StationSend
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `dad_timer_quiescent`, `timers_loop0_quiescent`, `resolve_owed_na_pure`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-! ## Section 3: `TimersQuiescent` preservation & `ndRecvDeps` -/

/-- Helper: if `StateInv c s q` and `q.nd.assigned a = true`, then `assigned_source ≠ 0`. -/
theorem assigned_source_ne_zero_of_assigned {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hass : ∃ a, q.nd.assigned a = true) :
    ∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧ src ≠ 0#u128 := by
  obtain ⟨src, hsrc, -, hsrc_z⟩ :=
    assigned_source_spec s.nd inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  refine ⟨src, hsrc, fun h0 => ?_⟩
  obtain ⟨a, ha⟩ := hass
  unfold _root_.Link.Calls.NdState.assigned at ha
  rw [inv.own_eq, List.any_eq_true] at ha
  obtain ⟨oa, hoa, hst⟩ := ha
  obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
  cases hos : o.state with
  | Duplicate => rw [hos] at hfm; cases hfm
  | Tentative => rw [hos] at hfm; cases hfm; simp at hst
  | Assigned => exact hsrc_z h0 o ho hos

/-- What `dad_timer_quiescent` gives about `s1`, `es1`, `q1`. -/
structure DadTimerQuiescentPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (o : nd.Own) (s1 : ArrayLink) (es1 : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.dad_timer Mem s s.now at' = ok s1
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1
  silent : (∀ e ∈ es1, LinkLayerNdCore.SilentAt c s.now.val e)
  frame : s1 = { s with
      nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
      owed_up := s1.owed_up, owed_up_len := s1.owed_up_len, due := s1.due }
  owed_up_len_ge : s.owed_up_len.val ≤ s1.owed_up_len.val
  other_own_eq : (∀ j < 4, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?)
  noop : ((o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) → s1 = s)
  waiting : (∀ o1, s1.nd.own.val[at'.val]? = some o1 →
      o1.state = .Tentative → o1.dad.sent.val = 1 →
      s.now.val < o1.last.val + s1.nd.retrans_ms.val)
  inv : StateInv c s1 q1

/-- Helper: `dad_timer` either advances a due `Tentative` slot (when `owed_up_len < 16`)
or leaves `s` unchanged (and always leaves `s` unchanged when already quiescent). -/
theorem dad_timer_quiescent {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o)
    (htent : o.state = .Tentative) :
    ∃ s1 es1 q1, DadTimerQuiescentPost c s q at' o s1 es1 q1 := by
  obtain ⟨s1, es1, q1, dad_timer_post⟩ := dad_timer_spec inv at' hat o ho htent
  have hdt := dad_timer_post.run
  have hrun1 := dad_timer_post.runs
  have hsil1 := dad_timer_post.silent
  have hs1_eq := dad_timer_post.frame
  have hq_core := dad_timer_post.own_post
  have hinv1 := dad_timer_post.inv
  have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [inv.dad_one]; decide
  obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o.last s.now o.dad
  have waiting : ∀ o1, s1.nd.own.val[at'.val]? = some o1 → o1.state = .Tentative → o1.dad.sent.val = 1 →
      s.now.val < o1.last.val + s1.nd.retrans_ms.val := fun o1 ho1 ht1 hs1 => by
    have same : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    rw [same]
    rcases hq_core o1 ho1 ht1 with h0 | hlt <;> omega
  cases (LinkEffect.dad_timer_effect ho).mp hdt with
  | waits =>
    exact ⟨s, es1, q1, hdt, hrun1, hsil1, rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, waiting, hinv1⟩
  | ends test owe =>
    rw [htr, hv_exec] at test
    have hdone := ready.mp (Library.ok_inj test)
    obtain ⟨_, after, post⟩ := owe_up_any_spec (LinkEffect.assignOwn s at' o) (.Address (.Assigned o.address))
      inv.owed_up_start_lt inv.owed_up_len_le (Nat.le_trans inv.upward_notices_le (by decide))
    obtain ⟨-, same⟩ := Prod.mk.inj (Library.ok_inj (owe.symm.trans post.run))
    subst same
    refine ⟨s1, es1, q1, hdt, hrun1, hsil1, hs1_eq, post.owed_up_len_le, fun j _ other => ?_, fun early => ?_,
      waiting, hinv1⟩
    · have row : s1.nd.own = s.nd.own.set at' (LinkEffect.assignedRow o) := by rw [post.frame]; rfl
      rw [row, Array.set_val_eq, List.getElem?_set_ne (Ne.symm other)]
    · have := early hdone.1
      omega

/-- What `timers_loop0_quiescent` gives about `s'`, `es`, `q'`. -/
structure TimersLoop0QuiescentPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (at' : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop0 Mem s s.now at' = ok
      (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
       s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd.own, s'.nd.own_len,
       s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
       s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
       s'.nd.link_mtu, s'.nd.dad_transmits,
       s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
       s'.nd.generation, s'.nd.router_told, s'.nd.router_next, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
       s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
       s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
       s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  own_before : (∀ j < at'.val, s'.nd.own.val[j]? = s.nd.own.val[j]?)
  quiescent : (∀ j, at'.val ≤ j → j < s'.nd.own_len.val →
      ∀ o, s'.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent.val = 1 →
        s.now.val < o.last.val + s'.nd.retrans_ms.val)
  noop : ((∀ j, at'.val ≤ j → j < s.nd.own_len.val →
      ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent.val = 1 →
        s.now.val < o.last.val + s.nd.retrans_ms.val) → s' = s)
  inv : StateInv c s' q'

/-- Loop invariant for `timers_loop0`: establishes DAD quiescence (when `owed_up_len < 16`)
and proves `timers_loop0` is a complete no-op when DAD timers are already quiescent. -/
theorem timers_loop0_quiescent {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q → ∀ (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State), TimersLoop0QuiescentPost c s at' s' es q' := by
  intro k; induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, rfl, le_refl _, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ => rfl, inv⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ (s1 : ArrayLink) (es1 : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State),
        (if (match o.state with | .Tentative => true | .Assigned => false | .Duplicate => false) && (o.deadline ≤ s.now)
         then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len, due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        (∀ j < 4, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        ((o.state = .Tentative → o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) → s1 = s) ∧
        (∀ o1, s1.nd.own.val[at'.val]? = some o1 →
          o1.state = .Tentative → o1.dad.sent.val = 1 → s.now.val < o1.last.val + s1.nd.retrans_ms.val) ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, dad_timer_quiescent_post⟩ :=
            dad_timer_quiescent inv at' hlt_nat o ho_get hst
          have hdt := dad_timer_quiescent_post.run
          have hs1_eq := dad_timer_quiescent_post.frame
          have hup1 := dad_timer_quiescent_post.owed_up_len_ge
          have hoth1 := dad_timer_quiescent_post.other_own_eq
          have hnoop1 := dad_timer_quiescent_post.noop
          have hq1 := dad_timer_quiescent_post.waiting
          have hinv1 := dad_timer_quiescent_post.inv
          refine ⟨s1, es1, q1, ?_, hs1_eq, hup1, hoth1, fun h => hnoop1 (h rfl), hq1, hinv1⟩
          have hd : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [hd, Bool.and_self, ↓reduceIte]; exact hdt
        · have hd : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          refine ⟨s, [], q, by simp only [hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte],
            rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, ?_, inv⟩
          intro o1 ho1 ht1 hs1
          rw [ho_get, Option.some.injEq] at ho1; subst ho1
          have hdl_eq := (inv.own_dad_inv at'.val hlt_nat o ho_get hst).sent_once hs1
          have hact_le := activeAt_le (o.last.val + s.nd.retrans_ms.val)
          have hlt_dl : s.now.val < o.deadline.val := by
            by_contra hge; exact hdl (by scalar_tac)
          omega
      | Assigned | Duplicate =>
        refine ⟨s, [], q, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte],
          rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, ?_, inv⟩
        intro o1 ho1 ht1
        rw [ho_get, Option.some.injEq] at ho1; subst ho1; rw [hst] at ht1; cases ht1
    obtain ⟨s1, es1, q1, hs1_exec, hs1_eq, hup1, hoth1, hnoop1, hq1, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hs'_eq, hup2, hprev2, hq2, hnoop2, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_own_len]; omega) (by rw [hs1_own_len]; omega)
    have hs'_ret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq, hs1_ret]
    refine ⟨s', es1 ++ es2, q', ?_, by rw [hs'_eq, hs1_eq], Nat.le_trans hup1 hup2, ?_, ?_, ?_, hinv'⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [array_as_ref_eq, Std.bind_ok, ho]
      cases hst : o.state <;> simp only [hst, Std.bind_ok] at hs1_exec ⊢ <;>
        rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now] <;> exact hloop2
    · intro j hj
      have hj4 : j < 4 := by omega
      rw [hprev2 j (by omega), hoth1 j hj4 (by omega)]
    · intro j hj1 hj2 o' ho' ht' hs'
      by_cases hje : j = at'.val
      · subst hje
        rw [hprev2 at'.val (by omega)] at ho'
        rw [hs'_ret, ← hs1_ret]
        exact hq1 o' ho' ht' hs'
      · exact hs1_now ▸ hq2 j (by omega) hj2 o' ho' ht' hs'
    · intro hall
      have hs1_id : s1 = s := hnoop1 (hall at'.val (le_refl _) hlt_nat o ho_get)
      subst hs1_id
      exact hnoop2 (fun j hj1 hj2 => hall j (by omega) hj2)

/-- What `resolve_owed_na_pure` gives about `s'`. -/
structure ResolveOwedNaPurePost (s : ArrayLink) (dst : U128) (en : nd.Entry) (s' : ArrayLink) : Prop where
  run : discovery.Link.resolve_owed_na Mem s s.now dst en = ok s'
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val

theorem resolve_owed_na_pure (s : ArrayLink) (dst : U128) (en : nd.Entry)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ s' : ArrayLink, ResolveOwedNaPurePost s dst en s' := by
  obtain ⟨s', run⟩ := resolve_owed_na_total s s.now dst en hs hlen
  obtain ⟨start, len, -⟩ := resolve_owed_na_count (fun _ => false) (fun _ _ => rfl) run hs hlen
  exact ⟨s', run, LinkEffect.resolve_owed_na_frame Mem run, start, len⟩

/-- `finish_apply6` writes the row; besides it, only the timer and the frames owed change. -/
theorem finish_apply6_pure (s : ArrayLink) (place : Usize) (row : nd.Neighbour6) (inside : place.val < 8)
    (own : s.nd.own_len.val ≤ 4) (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8) :
    ∃ s', discovery.Link.finish_apply6 Mem s s.now place row = ok s' ∧
      LinkRecord.Keeps [.ndCache, .due, .owed, .owedStart, .owedLen] s s' ∧
      s'.nd.cache.val = s.nd.cache.val.set place.val row ∧ s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨written, update, -⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice place row (by simpa [Slice.length, Array.val_to_slice] using inside))
  have settles (due : U64) := resolve_owed_na_pure
    { s with nd := { s.nd with cache := arrayMutBack s.nd.cache written }, due } row.address row.entry start len
  obtain ⟨s', run, started⟩ : ∃ s', discovery.Link.finish_apply6 Mem s s.now place row = ok s' ∧ s'.owed_start.val < 8 := by
    unfold discovery.Link.finish_apply6
    simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, update, schedule_spec]
    cases row.want_ns <;> simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    case Nothing => exact (settles _).imp fun _ post => ⟨post.run, post.owed_start_lt⟩
    all_goals
      obtain ⟨_, due, -⟩ := ns_due_spec { s with
        nd := { s.nd with cache := arrayMutBack s.nd.cache written }
        due := if row.deadline < s.due then row.deadline else s.due } _ own
      rw [due, Std.bind_ok, schedule_spec, Std.bind_ok]
      exact (settles _).imp fun _ post => ⟨post.run, post.owed_start_lt⟩
  have post := finish_apply6_cache_update run
  exact ⟨s', run, post.keeps.mono, post.cache_set, started, post.owed_len_le⟩

/-- What `apply6_existing_slot_pure` gives about `s1`. -/
structure Apply6ExistingSlotPurePost (s : ArrayLink) (place : Usize) (n : nd.Neighbour6) (after : Option nd.Entry) (actions : nd.Actions) (s1 : ArrayLink) : Prop where
  run : discovery.Link.apply6 Mem s s.now n.address after actions discovery.Confirmed.No = ok s1
  cache_pure : CachePure s1
  now_eq : s1.now = s.now
  own_eq : s1.nd.own = s.nd.own
  own_len_eq : s1.nd.own_len = s.nd.own_len
  retrans_ms_eq : s1.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s1.nd.reachable_ms = s.nd.reachable_ms
  notices_eq : s1.upward_notices = s.upward_notices
  owed_up_len_ge : s.owed_up_len.val ≤ s1.owed_up_len.val
  /-- The unreachable notice, and the parameters notice exactly when passing
  the router over tells IP of a new default router. -/
  unreachable_len : (actions.queued = .Unreachable → s.owed_up_len.val < 32 →
    s1.owed_up_len.val = s.owed_up_len.val + 1 + (if s1.nd.router_told ≠ s.nd.router_told then 1 else 0))
  others_kept : (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?)
  unreachable_slot : (actions.queued = .Unreachable →
      (s.owed_up_len.val < 32 → ∃ dl : U64, dl.val = activeAt (s.now.val + s.unreachable_ms.val) ∧
        s1.nd.cache.val[place.val]? = some { n with deadline := dl, failed := true }) ∧
      (¬ s.owed_up_len.val < 32 → s1 = s))
  none_slot : (actions.queued ≠ .Unreachable → after = none →
      s1.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6 ∧
      s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := noted s.nd.ns_unheld n } })
  some_slot : (actions.queued ≠ .Unreachable → ∀ en, after = some en →
      ∃ nb1, s1.nd.cache.val[place.val]? = some nb1 ∧
        nb1.address = n.address ∧ nb1.entry = en ∧ nb1.failed = false ∧
        ((en.reach ≠ n.entry.reach ∨ actions.solicit ≠ .Nothing) → nb1.since = s.now))

/-- Pure slot-preservation & postcondition lemma for `apply6` when `n` already sits at `place < 8`
and `actions.routers = .Keep`, `confirmed = .No` (the exact shape called by `neighbour_timer`). -/
theorem apply6_existing_slot_pure (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hn_wn0 : n.want_ns = .Nothing)
    (after : Option nd.Entry) (actions : nd.Actions)
    (hrr : actions.routers = .Keep)
    (hlive_some : after.isSome → n.failed = false)
    (hsol_ok : (actions.solicit = .Multicast → ∃ en, after = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en, after = some en ∧ en.reach = .Probe))
    (hinc_sol : ∀ en, after = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
      en.reach ≠ n.entry.reach → actions.solicit ≠ .Nothing)
    (existingIncomplete : ∀ en, after = some en → en.reach = .Incomplete → n.entry.reach = .Incomplete) :
    ∃ s1 : ArrayLink, Apply6ExistingSlotPurePost s place n after actions s1 := by
  obtain ⟨hret_pos, hreach_pos, hunreach_pos, hown_le, host_lt, holen_le, houst_lt, houlen_le, hnodup, hdl_inv, hwn_inv, hnotices, hrnext⟩ := hcp
  cases hqq : actions.queued with
  | Unreachable =>
    have hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
      intro j hj nb hnb heq
      exact hnodup j place.val (by omega) hpl8 (by omega) nb n hnb hn_get (heq ▸ hnz) hnz heq
    by_cases hroom : s.owed_up_len.val < 32
    · obtain ⟨s1, dl, hfr, hdlv, _, hs1_eq, hc_val, _, hulen1, _, hos1, hol1, _⟩ :=
        LinkLayerNdCore.fail_resolution6_room s s.now n.address houst_lt hroom host_lt holen_le
          place hpl8 n hn_get rfl hnz hfirst
      have hdl_act : dl.val = activeAt (s.now.val + s.unreachable_ms.val) := by
        rw [hdlv]; unfold activeAt; have := u64_max_nat; omega
      have hs1_nd : s1.nd = { s.nd with cache := s1.nd.cache } := by rw [hs1_eq]
      have hs1_now : s1.now = s.now := by rw [hs1_eq]
      have hs1_ust : s1.owed_up_start.val < 32 := by rw [hs1_eq]; exact houst_lt
      have hs1_ulen : s1.owed_up_len.val ≤ 32 := by omega
      have happ_ok : discovery.Link.apply6 Mem s s.now n.address after actions discovery.Confirmed.No =
          discovery.Link.pass_router Mem s1 n.address := by
        unfold discovery.Link.apply6
        simp only [hrr, hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        exact hfr
      have hs1_notices : s1.upward_notices.val ≤ 32 := by rw [hs1_eq]; exact hnotices
      have hcp1 : CachePure s1 := by
        refine ⟨by rw [hs1_nd]; exact hret_pos, by rw [hs1_nd]; exact hreach_pos,
          by rw [hs1_eq]; exact hunreach_pos,
          by rw [hs1_nd]; exact hown_le, hos1, Nat.le_trans hol1 holen_le, hs1_ust, hs1_ulen, ?_, ?_, ?_, hs1_notices,
          by rw [hs1_eq]; exact hrnext⟩
        · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
          rw [hc_val] at hn1 hn2
          by_cases hip : i = place.val
          · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
            rw [List.getElem?_set_ne hij] at hn2
            exact hnodup place.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
          · by_cases hjp : j = place.val
            · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
              rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
              exact hnodup i place.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
            · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
              exact hnodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        · intro nb hnb hnbz hlive hnbw; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self] at hlive; cases hlive
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hlive hnbw ⊢
            have hcd : cacheDeadline s1.nd (s.nd.cache.val[j]'(by simpa using hj)) =
                cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by
              unfold cacheDeadline; rw [hs1_nd]
            rw [hcd]; exact hdl_inv _ (List.getElem_mem (by simpa using hj)) hnbz hlive hnbw
        · intro nb hnb hnbz hnbw; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd hn_wn0 hnbw
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
            exact hwn_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
      obtain ⟨s2, hpass⟩ := LinkLayerNdCore.pass_router_spec s1 n.address hs1_ust hs1_ulen hs1_notices
      have hs2_eq := hpass.frame
      have hs2_cache : s2.nd.cache = s1.nd.cache := by rw [hs2_eq]
      have hs2_now : s2.now = s1.now := by rw [hs2_eq]
      have hs2_own : s2.nd.own = s1.nd.own := by rw [hs2_eq]
      have hs2_own_len : s2.nd.own_len = s1.nd.own_len := by rw [hs2_eq]
      have hs2_retrans : s2.nd.retrans_ms = s1.nd.retrans_ms := by rw [hs2_eq]
      have hs2_reach : s2.nd.reachable_ms = s1.nd.reachable_ms := by rw [hs2_eq]
      have hs2_notices : s2.upward_notices = s1.upward_notices := by rw [hs2_eq]
      have hs2_ge := hpass.len_ge
      exact ⟨s2, {
        run := happ_ok.trans hpass.run, cache_pure := hcp1.pass_router hpass,
        now_eq := hs2_now.trans hs1_now, own_eq := hs2_own.trans (by rw [hs1_nd]),
        own_len_eq := hs2_own_len.trans (by rw [hs1_nd]), retrans_ms_eq := hs2_retrans.trans (by rw [hs1_nd]),
        reachable_ms_eq := hs2_reach.trans (by rw [hs1_nd]),
        notices_eq := hs2_notices.trans (by rw [hs1_eq]), owed_up_len_ge := by omega,
        unreachable_len := fun _ _ => by
          have grown := hpass.len_eq
          have told : s1.nd.router_told = s.nd.router_told := by rw [hs1_nd]
          rw [told, hulen1] at grown
          exact grown,
        others_kept := fun j hj hjne => by rw [hs2_cache, hc_val, List.getElem?_set_ne (Ne.symm hjne)],
        unreachable_slot := fun _ => ⟨fun _ => ⟨dl, hdl_act, by rw [hs2_cache, hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)]⟩,
          fun h => absurd hroom h⟩,
        none_slot := fun h => absurd hqq h, some_slot := fun h => absurd hqq h }⟩
    · have hff := LinkLayerNdCore.fail_resolution6_full s s.now n.address hroom
      have happ_ok : discovery.Link.apply6 Mem s s.now n.address after actions discovery.Confirmed.No = ok s := by
        unfold discovery.Link.apply6
        simp only [hrr, hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        exact hff
      refine ⟨s, {
        run := happ_ok,
        cache_pure := ⟨hret_pos, hreach_pos, hunreach_pos, hown_le, host_lt, holen_le, houst_lt, houlen_le, hnodup, hdl_inv, hwn_inv, hnotices, hrnext⟩,
        now_eq := rfl, own_eq := rfl, own_len_eq := rfl, retrans_ms_eq := rfl, reachable_ms_eq := rfl,
        notices_eq := rfl, owed_up_len_ge := le_refl _, unreachable_len := fun _ h => absurd h hroom,
        others_kept := fun _ _ _ => rfl,
        unreachable_slot := fun _ => ⟨fun h => absurd h hroom, fun _ => rfl⟩,
        none_slot := fun h => absurd hqq h, some_slot := fun h => absurd hqq h }⟩
  | Keep | Send =>
    have hnu : actions.queued ≠ .Unreachable := by rw [hqq]; intro h; cases h
    obtain ⟨at0, hat0, hat0_le, -, hat0_lt, hat0_ne⟩ := place_spec s.nd n.address
    have hat0_eq : at0 = place := by
      apply UScalar.eq_of_val_eq
      by_contra hne
      by_cases hlt : at0.val < 8
      · obtain ⟨hnbz, nb, hnb_get, hnb_a⟩ := hat0_lt hlt
        exact absurd hnb_a (hnodup at0.val place.val hlt hpl8 hne nb n hnb_get hn_get (hnb_a ▸ hnbz) hnz)
      · have hat0_8 : at0.val = 8 := by omega
        exact hat0_ne hnz place.val (by omega) n hn_get rfl
    rw [hat0_eq] at hat0
    cases after with
    | none =>
      obtain ⟨c_arr, hc_val, forgets⟩ := forget6_spec s place hn_get
      let s1 : ArrayLink := { s with nd := { s.nd with ns_unheld := noted s.nd.ns_unheld n, cache := c_arr } }
      have happ_ok : discovery.Link.apply6 Mem s s.now n.address none actions discovery.Confirmed.No = ok s1 :=
        (apply6_forgets s s.now hat0 hpl8 hrr hnu).trans forgets
      have hs1_c : s1.nd.cache = c_arr := rfl
      refine ⟨s1, {
        run := happ_ok, cache_pure := ?_, now_eq := rfl, own_eq := rfl, own_len_eq := rfl,
        retrans_ms_eq := rfl, reachable_ms_eq := rfl, notices_eq := rfl, owed_up_len_ge := le_refl _,
        unreachable_len := fun h => absurd h hnu,
        others_kept := fun j hj hjne => by rw [hs1_c, hc_val, List.getElem?_set_ne (Ne.symm hjne)],
        unreachable_slot := fun h => absurd h hnu,
        none_slot := fun _ _ => ⟨by rw [hs1_c, hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)], rfl⟩,
        some_slot := fun _ _ h => by cases h }⟩
      refine ⟨hret_pos, hreach_pos, hunreach_pos, hown_le, host_lt, holen_le, houst_lt, houlen_le, ?_, ?_, ?_, hnotices, hrnext⟩
      · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        rw [hs1_c, hc_val] at hn1 hn2
        by_cases hip : i = place.val
        · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1; simp [LinkEffect.no_neighbour6_eq] at h1nz
        · by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2; simp [LinkEffect.no_neighbour6_eq] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
            exact hnodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      · intro nb hnb hnbz hlive hnbw; rw [hs1_c, hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hlive hnbw ⊢
          have hcd : cacheDeadline s1.nd (s.nd.cache.val[j]'(by simpa using hj)) = cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by
            unfold cacheDeadline; rfl
          rw [hcd]; exact hdl_inv _ (List.getElem_mem (by simpa using hj)) hnbz hlive hnbw
      · intro nb hnb hnbz hnbw; rw [hs1_c, hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [LinkEffect.no_neighbour6_eq] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwn_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
    | some en =>
      have hn_live : n.failed = false := hlive_some rfl
      have hne8 : place ≠ 8#usize := fun h => by have : place.val = 8 := congrArg UScalar.val h; omega
      obtain ⟨bef, hbef, hbefv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
      have hbef_eq : bef = n := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8 : place.val < s.nd.cache.val.length)
        rw [hn_get] at h; simp only [Array.val_to_slice] at hbefv; rw [hbefv]; exact Option.some.inj h.symm
      rw [hbef_eq] at hbef
      let moved : Bool := !decide (n.entry.reach = en.reach)
      let token := LinkEffect.rowResolution s.resolution_serial en.reach moved n.resolution
      let want_ns1 : nd.Solicit := match actions.solicit with | .Nothing => if moved then .Nothing else n.want_ns | x => x
      let re_solicit : Bool := !moved && (match actions.solicit with | .Nothing => false | _ => true)
      have hdl_comp : ∃ dl_new : U64,
          (match en.reach with
           | .Incomplete => ok core.num.U64.MAX
           | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s.nd.reachable_ms); discovery.active_at i6
           | .Stale => ok core.num.U64.MAX
           | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
           | .Probe => ok core.num.U64.MAX) = ok dl_new ∧
          (en.reach = .Incomplete → dl_new = core.num.U64.MAX) ∧
          (en.reach = .Stale → dl_new = core.num.U64.MAX) ∧
          (en.reach = .Probe → dl_new = core.num.U64.MAX) ∧
          (en.reach = .Reachable → dl_new.val = activeAt (s.now.val + s.nd.reachable_ms.val)) ∧
          (en.reach = .Delay → dl_new.val = activeAt (s.now.val + 5000)) := by
        cases hrc : en.reach with
        | Incomplete | Stale | Probe => exact ⟨core.num.U64.MAX, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
        | Reachable =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
          refine ⟨dl, by simp [lift, hdl], (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
            fun _ => by rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega, (fun h => by cases h)⟩
        | Delay =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
          have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
          refine ⟨dl, by simp [lift, hdl], (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
            (fun h => by cases h), fun _ => by rw [hdlv, Library.u64_saturating_add_val, h5000]; unfold activeAt; have := u64_max_nat; omega⟩
      obtain ⟨dl_new, hdl_exec, hdl_inc, hdl_st, hdl_prb, hdl_rch, hdl_dly⟩ := hdl_comp
      let p0 : nd.Neighbour6 :=
        if moved || re_solicit then
          { address := n.address, entry := en, since := s.now, deadline := dl_new,
            sent := if moved then 0#u8 else n.sent, failed := false, resolution := token, want_ns := want_ns1, ns_spaced_from := n.ns_spaced_from
            confirmed := LinkEffect.apply6Confirmed s.now en.reach false n (moved || re_solicit) }
        else
          { address := n.address, entry := en, since := n.since, deadline := n.deadline,
            sent := n.sent, failed := false, resolution := token, want_ns := want_ns1, ns_spaced_from := n.ns_spaced_from
            confirmed := LinkEffect.apply6Confirmed s.now en.reach false n (moved || re_solicit) }
      obtain ⟨s1, hfin_ok, hs1_kept, hc_val, hs1_ost, hs1_olen⟩ := finish_apply6_pure s place p0 hpl8 hown_le host_lt holen_le
      have hp0_addr : p0.address = n.address := by dsimp only [p0]; split_ifs <;> rfl
      have hp0_entry : p0.entry = en := by dsimp only [p0]; split_ifs <;> rfl
      have hp0_failed : p0.failed = false := by dsimp only [p0]; split_ifs <;> rfl
      have keptSerial : LinkEffect.resolutionAfter s.resolution_serial en.reach moved =
          s.resolution_serial := by
        cases reach : en.reach
        all_goals try rfl
        have same := existingIncomplete en rfl reach
        simp [LinkEffect.resolutionAfter, reach, moved, same]
      have move : LinkEffect.apply6Moved false n (decide (n.entry.reach = en.reach)) = moved := by
        simp [LinkEffect.apply6Moved, hn_live, moved]
      have want : LinkEffect.apply6WantNs actions.solicit moved n.want_ns = want_ns1 := by
        cases kind : actions.solicit <;>
          simp [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, want_ns1, kind]
      have restamp : LinkEffect.apply6Restamp moved .No en.reach actions.solicit =
          (moved || re_solicit) := by
        cases kind : actions.solicit <;> cases advance : moved <;>
          simp [LinkEffect.apply6Restamp, LinkEffect.apply6Solicits, readConfirmed, re_solicit, kind, advance]
      have deadline : LinkEffect.Apply6Deadline s.now s.nd.reachable_ms en.reach dl_new := by
        cases kind : en.reach
        · exact hdl_inc kind ▸ .incomplete rfl
        · exact .reachable rfl (by simpa [kind, lift] using hdl_exec)
        · exact hdl_st kind ▸ .stale rfl
        · exact .delay rfl (by simpa [kind, lift] using hdl_exec)
        · exact hdl_prb kind ▸ .probe rfl
      have stamp : LinkEffect.Apply6Stamp s.now s.nd.reachable_ms en.reach n moved
          (moved || re_solicit) p0.since p0.deadline p0.sent := by
        cases restart : moved || re_solicit
        · simpa only [p0, restart, Bool.false_eq_true, ↓reduceIte] using
            (LinkEffect.Apply6Stamp.keep (before := n) (moved := moved) (reach := en.reach)
              (now := s.now) (reachableMs := s.nd.reachable_ms) (restamp := moved || re_solicit) restart)
        · simpa only [p0, restart, ↓reduceIte] using
            (LinkEffect.Apply6Stamp.stamp (before := n) (moved := moved)
              (restamp := moved || re_solicit) restart deadline)
      have happ_ok : discovery.Link.apply6 Mem s s.now n.address (some en) actions discovery.Confirmed.No = ok s1 := by
        refine LinkEffect.apply6_of_run Mem s s.now n.address (some en) actions .No s1
          (.kept ⟨.keep hrr, hnu, hat0, cache_len_eq s.nd⟩
            (.update (token := token) (resolved := s) hne8 {
              slice := mem_cache_ref s.nd.cache
              row := hbef
              evict := .keep (by simp)
              sameReach := same_reach_spec n.entry.reach en.reach
              spacing := rfl
              room := ?_
              stamp := by rw [move, restamp]; exact stamp
              allocation := by
                rw [move]
                simpa only [token, keptSerial] using
                  LinkEffect.resolution_for_eq Mem s en.reach moved n.resolution
              finish := ?_ }))
        · rw [move]
          refine (LinkEffect.apply6Exhausted_eq_false _ _ _).2 fun incomplete advance => ?_
          have same : n.entry.reach = en.reach := (existingIncomplete en rfl incomplete).trans incomplete.symm
          simp [moved, same] at advance
        · rw [move, want]
          have placed :
              { address := n.address, entry := en, since := p0.since, deadline := p0.deadline,
                sent := p0.sent, failed := false, resolution := token, want_ns := want_ns1,
                ns_spaced_from := n.ns_spaced_from
                confirmed := LinkEffect.apply6Confirmed s.now en.reach false n (moved || re_solicit) } = p0 := by
            dsimp only [p0]; split_ifs <;> rfl
          simpa only [Bool.false_eq_true, ↓reduceIte, restamp, placed] using hfin_ok
      have hp0_since : (en.reach ≠ n.entry.reach ∨ actions.solicit ≠ .Nothing) → p0.since = s.now := by
        intro htrig
        have hcond : (moved || re_solicit) = true := by
          dsimp only [moved, re_solicit]
          rcases htrig with hne | hsol
          · have : decide (n.entry.reach = en.reach) = false := decide_eq_false (Ne.symm hne)
            simp [this]
          · by_cases hm : n.entry.reach = en.reach
            · cases hws : actions.solicit <;> simp [hm, hws] at hsol ⊢
            · simp [hm]
        dsimp only [p0]; simp [hcond]
      have hp0_dl : p0.want_ns = .Nothing → p0.deadline.val = cacheDeadline s1.nd p0 := by
        intro hp0w
        have hcd : cacheDeadline s1.nd p0 = cacheDeadline s.nd p0 := by
          unfold cacheDeadline; rw [hs1_kept.nd_reachable_ms, hs1_kept.nd_retrans_ms]
        rw [hcd]
        dsimp only [p0] at hp0w ⊢
        by_cases hmr : (moved || re_solicit) = true
        · simp only [hmr, ↓reduceIte] at hp0w ⊢
          have hsol_n : actions.solicit = .Nothing := by
            cases hws : actions.solicit <;> simp [want_ns1, hws] at hp0w ⊢
          have hre_f : re_solicit = false := by simp [re_solicit, hsol_n]
          unfold cacheDeadline; simp only [hp0w]
          cases hrc : en.reach with
          | Incomplete =>
            have hmv_t : moved = true := by cases hm : moved <;> simp [hm, hre_f] at hmr ⊢
            have hne_rc : en.reach ≠ n.entry.reach := by
              intro h; dsimp only [moved] at hmv_t; simp [h] at hmv_t
            exact absurd hsol_n (hinc_sol en rfl (Or.inl hrc) hne_rc)
          | Reachable => simp [hdl_rch hrc]
          | Stale => rw [hdl_st hrc]; exact u64_max_val
          | Delay => simp [hdl_dly hrc]
          | Probe =>
            have hmv_t : moved = true := by cases hm : moved <;> simp [hm, hre_f] at hmr ⊢
            have hne_rc : en.reach ≠ n.entry.reach := by
              intro h; dsimp only [moved] at hmv_t; simp [h] at hmv_t
            exact absurd hsol_n (hinc_sol en rfl (Or.inr hrc) hne_rc)
        · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hp0w ⊢
          have hmv_f : moved = false := by cases hm : moved; rfl; simp [hm] at hmr
          have hreq : n.entry.reach = en.reach := by dsimp only [moved] at hmv_f; simpa using hmv_f
          have hsol_n : actions.solicit = .Nothing := by
            cases hws : actions.solicit <;> simp [want_ns1, hws] at hp0w ⊢
          have hn_wn : n.want_ns = .Nothing := by simpa [want_ns1, hsol_n, hmv_f] using hp0w
          have h1 := hdl_inv n (List.mem_of_getElem? hn_get) hnz hn_live hn_wn
          unfold cacheDeadline at h1 ⊢; simp only [hp0w, hn_wn, ← hreq] at h1 ⊢; exact h1
      have hp0_wn : p0.want_ns ≠ .Nothing → p0.failed = false ∧ (p0.entry.reach = .Incomplete ∨ p0.entry.reach = .Probe) := by
        intro hne; refine ⟨hp0_failed, ?_⟩; rw [hp0_entry]
        have hwn1 : want_ns1 ≠ .Nothing := by dsimp only [p0] at hne; split_ifs at hne <;> exact hne
        cases hws : actions.solicit with
        | Multicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.1 hws; cases heq; exact Or.inl hrc
        | Unicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.2 hws; cases heq; exact Or.inr hrc
        | Nothing =>
          simp only [want_ns1, hws] at hwn1
          by_cases hmv : moved = true
          · simp [hmv] at hwn1
          · simp only [hmv] at hwn1
            have hreq : n.entry.reach = en.reach := by dsimp only [moved] at hmv; simpa using hmv
            rw [← hreq]; exact (hwn_inv n (List.mem_of_getElem? hn_get) hnz hwn1).2
      refine ⟨s1, {
        run := happ_ok, cache_pure := ?_, now_eq := hs1_kept.now, own_eq := hs1_kept.nd_own,
        own_len_eq := hs1_kept.nd_own_len, retrans_ms_eq := hs1_kept.nd_retrans_ms,
        reachable_ms_eq := hs1_kept.nd_reachable_ms,
        notices_eq := hs1_kept.upward_notices, owed_up_len_ge := by rw [hs1_kept.owed_up_len], unreachable_len := fun h => absurd h hnu,
        others_kept := fun j hj hjne => by rw [hc_val, List.getElem?_set_ne (Ne.symm hjne)],
        unreachable_slot := fun h => absurd h hnu, none_slot := fun _ h => (by cases h),
        some_slot := fun _ en' heq => by
          cases heq
          refine ⟨p0, by rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)],
            hp0_addr, hp0_entry, hp0_failed, hp0_since⟩ }⟩
      refine ⟨by rw [hs1_kept.nd_retrans_ms]; exact hret_pos, by rw [hs1_kept.nd_reachable_ms]; exact hreach_pos,
        by rw [hs1_kept.unreachable_ms]; exact hunreach_pos,
        by rw [hs1_kept.nd_own_len]; exact hown_le, hs1_ost, Nat.le_trans hs1_olen holen_le,
        by rw [hs1_kept.owed_up_start]; exact houst_lt, by rw [hs1_kept.owed_up_len]; exact houlen_le, ?_, ?_, ?_,
        by rw [hs1_kept.upward_notices]; exact hnotices, by rw [hs1_kept.nd_router_next]; exact hrnext⟩
      · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        rw [hc_val] at hn1 hn2
        by_cases hip : i = place.val
        · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
          rw [List.getElem?_set_ne hij] at hn2
          rw [hp0_addr]; exact hnodup place.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
        · by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
            rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
            rw [hp0_addr]; exact hnodup i place.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
          · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
            exact hnodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      · intro nb hnb hnbz hlive hnbw; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hnbw ⊢; exact hp0_dl hnbw
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hlive hnbw ⊢
          have hcd : cacheDeadline s1.nd (s.nd.cache.val[j]'(by simpa using hj)) = cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by
            unfold cacheDeadline; rw [hs1_kept.nd_reachable_ms, hs1_kept.nd_retrans_ms]
          rw [hcd]; exact hdl_inv _ (List.getElem_mem (by simpa using hj)) hnbz hlive hnbw
      · intro nb hnb hnbz hnbw; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hnbw ⊢; exact hp0_wn hnbw
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwn_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw

end LinkLayerNdBridge
