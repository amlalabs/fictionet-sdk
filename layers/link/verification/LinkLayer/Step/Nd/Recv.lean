import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Recv.Solicited
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions

/-! # Link layer Neighbor Discovery receive path

This file: `apply6_no_victim`, `discovery_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

/-- A fresh STALE or REACHABLE entry for which the cache has neither a free place nor an
inactive one (native `victim` finds none): native `apply6` leaves the state as it is, and the
model learns the entry and garbage-collects it at once (`collect`, RFC 4861 section 7.3.1:
an entry not in use may be deleted at any time). -/
theorem apply6_no_victim {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) (en : nd.Entry) (confirmed : discovery.Confirmed)
    (hreach : en.reach = .Stale ∨ en.reach = .Reachable)
    (hnorow : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr)
    (hnov : ∀ nb ∈ s.nd.cache.val,
      ¬ (nb.address = 0#u128 ∨ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)))
    (cb : Bool) :
    ∃ q', discovery.Link.apply6 Mem s s.now addr (some en) nd.NO_ACTIONS confirmed = ok s ∧
      Machines.Rfc.Runs (fun x => x =
        { q with nd := ((q.nd.setObservedEntry s.now.val (ip6Of addr) (some (readEntry en)) cb).act
            (ip6Of addr) (readActions nd.NO_ACTIONS)) })
        (_root_.Link.Calls.Step c) [.collect s.now.val (ip6Of addr)] q' ∧
      StateInv c s q' := by
  have hplace : nd.Nd.place Mem s.nd addr = ok 8#usize := by
    obtain ⟨p, place_post⟩ := LinkLayerNdCore.place_spec s.nd addr
    have hp := place_post.run
    have hple := place_post.idx_le
    have hplt := place_post.found
    have hp8 : p = 8#usize := by
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h8 : (8#usize).val = 8 := rfl
      have hlt : p.val < 8 := by omega
      obtain ⟨-, nb, hnb, hna⟩ := hplt hlt
      exact hnorow nb (List.mem_of_getElem? hnb) hna
    rwa [hp8] at hp
  have hvic : nd.Nd.victim Mem s.nd = ok 8#usize := by
    obtain ⟨v, victim_post⟩ := LinkLayerNdCore.victim_spec s.nd
    have hv := victim_post.run
    have hvle := victim_post.idx_le
    have hvlt := victim_post.found
    have hv8 : v = 8#usize := by
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h8 : (8#usize).val = 8 := rfl
      have hlt : v.val < 8 := by omega
      obtain ⟨nb, hnb, hfree⟩ := hvlt hlt
      exact hnov nb (List.mem_of_getElem? hnb) hfree
    rwa [hv8] at hv
  have happ : discovery.Link.apply6 Mem s s.now addr (some en) nd.NO_ACTIONS confirmed = ok s := by
    unfold discovery.Link.apply6
    simp [LinkEffect.no_actions_eq, hplace, LinkLayerNdCore.cache_len_eq, hvic]
  have hclk : q.arp.clock = s.now.val := inv.clock_eq
  have hq_none : q.nd.cache (ip6Of addr) = none := by
    rw [inv.cache_eq]
    have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
      rw [List.find?_eq_none]
      intro nb hnb h
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      exact hnorow nb hnb (ip6Of_inj h.2)
    rw [hf]; rfl
  have hns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of addr := by
    intro p hp heq
    have hm' := inv.owedNs_perm.mem_iff.mp hp
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff] at hfm
      obtain ⟨a', -, hpe⟩ := hfm
      rw [← hpe] at heq
      exact hnorow nb hnb (ip6Of_inj heq)
  let n1 := (q.nd.setObservedEntry s.now.val (ip6Of addr) (some (readEntry en)) cb).act
    (ip6Of addr) (readActions nd.NO_ACTIONS)
  let q_app : _root_.Link.Calls.State := { q with nd := n1 }
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c n1 s.now.val
  let q' : _root_.Link.Calls.State :=
    { q_app.at s.now.val with nd := { (n1.setEntry s.now.val (ip6Of addr) none false) with missedDeadline := m } }
  have hcache_app : n1.cache (ip6Of addr) = some (readEntry en) := by
    simp [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
  have hstep : _root_.Link.Calls.Step c q_app (.collect s.now.val (ip6Of addr)) q' := by
    refine LinkStep.collect_iff.mpr ⟨readEntry en, m, { clock_le := by simp [q_app, hclk], cache_eq := hcache_app, collectable := ?_, missed := hm, next := rfl }⟩
    rcases hreach with h | h <;> simp [readEntry, readReach, h]
  let nX := n1.setEntry s.now.val (ip6Of addr) none false
  have hnd_eq : ({ nX with missedDeadline := m } :
        _root_.Link.Calls.NdState) =
      { q.nd with failedUntil := nX.failedUntil, since := nX.since, sent := nX.sent, missedDeadline := m } := by
    have hcache : nX.cache = q.nd.cache := by
      funext x
      simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
      by_cases hx : x = ip6Of addr
      · subst hx; simp [hq_none]
      · simp [hx]
    have hfilt : ∀ (l : List (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action)), (∀ p ∈ l, p.1 ≠ ip6Of addr) →
        ∀ (G : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool),
          l.filter (fun p => if p.1 = ip6Of addr then G p else true) = l := by
      intro l hl G
      apply List.filter_eq_self.mpr
      intro p hp
      simp [hl p hp]
    have hns_eq : nX.owedNs = q.nd.owedNs := by
      simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, readActions_noActions,
        List.filter_nil, List.map_nil, List.append_nil]
      rw [hfilt _ hns, hfilt _ hns]
    have hrest : nX =
        { q.nd with failedUntil := nX.failedUntil, cache := nX.cache, since := nX.since, sent := nX.sent, owedNs := nX.owedNs } := by
      simp [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, readActions_noActions]
    rw [hrest, hcache, hns_eq]
  have hq'_eq : q' = { q with nd := { q.nd with failedUntil := nX.failedUntil, since := nX.since, sent := nX.sent, missedDeadline := m } } := by
    show ({ q.at s.now.val with nd := { nX with missedDeadline := m } } :
      _root_.Link.Calls.State) = _
    rw [state_at_eq hclk, hnd_eq]
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  refine ⟨q', happ, runs_single hstep, ?_⟩
  rw [hq'_eq]
  exact
    (LinkStateFrame.inv_frame hinv_m [] [.ndFailedUntil, .ndSince, .ndSent]
      (by frame_same)
      (by frame_same)
      (by
        state_frame_rest
        case cacheFields =>
          intro nb hnb hnz
          have hcf := inv.cache_fields nb hnb hnz
          have hne : ip6Of nb.address ≠ ip6Of addr := fun h => hnorow nb hnb (ip6Of_inj h)
          refine ⟨fun hl => ?_, hcf.2.1, fun hl => ?_, hcf.2.2.2⟩
          · simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne, false_and,
              ↓reduceIte]
            exact hcf.1 hl
          · simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne, false_and,
              ↓reduceIte]
            exact hcf.2.2.1 hl
        case ndCooldown =>
          exact inv.nd_cooldown.clearWithoutFailure
              (key := addr) (fun row member _ same _ => (hnorow row member same).elim) (by
                intro address
                by_cases same : address = addr
                · subst address; simp [nX, n1, _root_.Link.Calls.NdState.setObservedEntry,
                    _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]
                · have different : ip6Of address ≠ ip6Of addr := fun h => same (ip6Of_inj h)
                  simp [nX, n1, _root_.Link.Calls.NdState.setObservedEntry,
                    _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act, same, different])))

private theorem own_any_anycast_of_without (own : List _root_.Link.Nd.Host.OwnAddress)
    (a target : _root_.Link.Nd.Ip6)
    (h : ((_root_.Link.Nd.Host.without own a).any fun o => o.address == target && o.anycast) = true) :
    (own.any fun o => o.address == target && o.anycast) = true := by
  simp only [_root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter] at h ⊢
  obtain ⟨o, ⟨ho, -⟩, hpred⟩ := h
  exact ⟨o, ho, hpred⟩

private theorem test_of_without_some (own : List _root_.Link.Nd.Host.OwnAddress)
    (a b : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad)
    (h : ((_root_.Link.Nd.Host.without own a).findSome? fun o => if o.address = b then
      match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d) :
    (own.findSome? fun o => if o.address = b then
      match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d ∨
    ∃ o ∈ own, o.address = b ∧ o.status = .tentative d := by
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l1, o, l2, hsplit, hsome, -⟩ := h
  have ho : o ∈ _root_.Link.Nd.Host.without own a := by rw [hsplit]; simp
  rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
  split at hsome
  · rename_i hab
    cases hst : o.status with
    | assigned _ => rw [hst] at hsome; cases hsome
    | tentative d' =>
      rw [hst] at hsome; cases hsome
      exact Or.inr ⟨o, ho.1, hab, hst⟩
  · cases hsome

/-- Full refinement of `discovery.Link.discovery`:
* Returns `(false, s)` iff `ndwire.envelope p = ok none` (not an ND packet).
* Returns `(true, s')` with a run at `s.now.val` consuming the frame
  (`below = [.frame b]`, empty `above`/`up`/`down`), preserving `StateInv`,
  `CleanAt`, and `RsFieldsPreserved`. Every message is read, also with a full
  owed ring; a Neighbor Solicitation needs room for its answer (`hroom`). -/
theorem discovery_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (srcMac : Std.Array U8 6#usize) (p : Slice U8)
    (hrec_f : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (p.val.map _root_.Link.ofWire))
    (hroom : ∀ s' : ArrayLink, (s' = s ∨ discovery.Link.timers Mem s s.now = ok s') →
      ∀ env, ndwire.envelope p = ok (some env) →
      _root_.Link.byteAt (LinkLayerReceive.wireSlice p env.start.val env.end.val) 0 =
        _root_.Link.Nd.Kind.neighborSolicitation.type → s'.owed_len.val < 8) :
    ∃ handled s',
      discovery.Link.discovery Mem s s.now srcMac p = ok (handled, s') ∧
      (handled = false → ndwire.envelope p = ok none ∧ s' = s) ∧
      (handled = true →
        ∃ es q',
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
          es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
            q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
          RsFieldsPreserved s s' ∧
          StateInv c s' q') := by
  unfold discovery.Link.discovery
  obtain ⟨o_env, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec p
  rw [henv_ok, Std.bind_ok]
  cases o_env with
  | none =>
    exact ⟨false, s, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | some env =>
    obtain ⟨hstart, hlt, hend, _, hsize, hpkt, hkind_some⟩ := henv_spec
    have hcarries :
        let ip : _root_.Link.Nd.IpFields :=
          { src := ip6Of env.source, dst := ip6Of env.destination,
            hopLimit := env.hop_limit.val,
            extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
            securityOverhead := 0, checksumDestination := none }
        let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
        _root_.Link.Calls.CarriesNd b f ip icmp :=
      ⟨hrec_f, htag, p.val.map _root_.Link.ofWire, hf_v6, hpkt, hkind_some⟩
    dsimp only
    by_cases hdue : s.now ≥ s.due
    · simp only [hdue, ↓reduceIte]
      have hdue_val : s.due.val ≤ s.now.val := by scalar_tac
      obtain ⟨s2, es2, q2, htim_ok, hs2_now, hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e,
        hrun2, hsil2, hcl2, inv2, hquiesc2⟩ := deps.timers_spec inv hdue_val
      rw [htim_ok, Std.bind_ok]
      obtain ⟨s4, es4, q4, discovery_read_dispatch_post⟩ :=
        discovery_read_dispatch_spec deps inv2 b f p env hstart hlt hend hsize
          (hroom s2 (Or.inr htim_ok) env henv_ok)
          inv2.owed_up_len_le hquiesc2 hcarries hrecog
      have hdisp_ok := discovery_read_dispatch_post.run
      have hrun4 := discovery_read_dispatch_post.runs
      have hbel4 := discovery_read_dispatch_post.below_eq
      have hab4 := discovery_read_dispatch_post.above_nil
      have hup4 := discovery_read_dispatch_post.up_nil
      have hdn4 := discovery_read_dispatch_post.down_nil
      have htm4 := discovery_read_dispatch_post.time_ok
      have hcl4 := discovery_read_dispatch_post.clean
      have hrs24 := discovery_read_dispatch_post.preserved
      have inv4 := discovery_read_dispatch_post.inv
      simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      have hdisp_ok' := hs2_now ▸ hdisp_ok
      refine ⟨true, s4, hdisp_ok', (fun h => by cases h), fun _ => ⟨es2 ++ es4, q4,
        runs_append hrun2 hrun4,
        by rw [List.flatMap_append, flatMap_silent_below hsil2, List.nil_append, hbel4],
        by rw [List.flatMap_append, flatMap_silent_above hsil2, List.nil_append, hab4],
        by rw [List.flatMap_append, flatMap_silent_up hsil2, List.nil_append, hup4],
        by rw [List.flatMap_append, flatMap_silent_down hsil2, List.nil_append, hdn4], ?_, ?_,
        rsFieldsPreserved_trans ⟨hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e⟩ hrs24, inv4⟩⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact (hsil2 e h1).time_eq
        · rw [← hs2_now]; exact htm4 e h2
      · intro hnm hnod
        obtain ⟨h1, h2⟩ := hcl2 hnm hnod
        obtain ⟨h3, h4⟩ := hcl4 h1 (hs2_now.symm ▸ h2)
        exact ⟨h3, hs2_now ▸ h4⟩
    · simp only [hdue, ↓reduceIte]
      have hlt_due : s.now.val < s.due.val := by scalar_tac
      have hquiesc : TimersQuiescent s := timersQuiescent_of_lt_due inv hlt_due
      obtain ⟨s4, es4, q4, discovery_read_dispatch_post⟩ :=
        discovery_read_dispatch_spec deps inv b f p env hstart hlt hend hsize
          (hroom s (Or.inl rfl) env henv_ok) inv.owed_up_len_le hquiesc hcarries hrecog
      have hdisp_ok := discovery_read_dispatch_post.run
      have hrun4 := discovery_read_dispatch_post.runs
      have hbel4 := discovery_read_dispatch_post.below_eq
      have hab4 := discovery_read_dispatch_post.above_nil
      have hup4 := discovery_read_dispatch_post.up_nil
      have hdn4 := discovery_read_dispatch_post.down_nil
      have htm4 := discovery_read_dispatch_post.time_ok
      have hcl4 := discovery_read_dispatch_post.clean
      have hrs4 := discovery_read_dispatch_post.preserved
      have inv4 := discovery_read_dispatch_post.inv
      simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      exact ⟨true, s4, hdisp_ok, (fun h => by cases h), fun _ =>
        ⟨es4, q4, hrun4, hbel4, hab4, hup4, hdn4, htm4, hcl4, hrs4, inv4⟩⟩

end LinkLayerNdRecv
