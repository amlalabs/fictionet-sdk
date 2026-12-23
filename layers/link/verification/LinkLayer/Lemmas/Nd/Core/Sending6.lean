import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Install
import LinkLayer.Lemmas.Nd.Core.Withdraw
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.RowsQuiet
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `sending6_spec`, `wrapping6_spec`, `withdraw_spec`, `request_spec_with_capacity`, `request_spec`. -/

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

/-- Helper for the `Stale` branch of `sending6_spec`. -/
private theorem sending6_stale_helper {c : _root_.Link.Calls.Config}
    {s1 : ArrayLink} {q_d : _root_.Link.Calls.State}
    (hinv_qd : StateInv c s1 q_d) (address : U128) (nb : nd.Neighbour6) (m : Bool)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (haddr_ne1 : address ≠ 1#u128) (_hact_b : activeCount s1.nd.cache.val + 1 < 8)
    (hrow : nb ∈ s1.nd.cache.val ∧ nb.address = address)
    (hrc : nb.entry.reach = .Stale) (hmd_qd : q_d.nd.missedDeadline = m)
    (hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m) :
    ∃ s' es_post q',
      discovery.Link.apply6 Mem s1 s1.now address (some { nb.entry with reach := .Delay })
        nd.NO_ACTIONS discovery.Confirmed.No = ok s' ∧
      (RowsQuiet s1 → RowsQuiet s') ∧
      (let r := _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter)
       let q_send := { q_d with nd := (q_d.nd.setEntry s1.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }
       Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
       (∀ e ∈ es_post, SilentAt c s1.now.val e) ∧
       StateInv c s' q') := by
  let after1 : Option nd.Entry := some { nb.entry with reach := .Delay }
  obtain ⟨s', es_post, q', happly, hs'_eq, hpost, hruns_post, hsil_post, _, hinv'⟩ :=
    apply6_spec hinv_qd address after1 nd.NO_ACTIONS discovery.Confirmed.No m hm_qd
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩
      (fun en' ha' h => by simp [after1] at ha'; subst ha'; rcases h with h | h <;> cases h)
      (by simp [LinkEffect.no_actions_eq])
      (by simp [LinkEffect.no_actions_eq])
      (fun _ _ hall => absurd hrow.2 (hall nb hrow.1))
      (fun _ _ hall => absurd hrow.2 (hall nb hrow.1)) false
      (by
        intro _
        obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow.1
        have hnb : s1.nd.cache.val[i]? = some nb := List.getElem?_eq_some_iff.mpr ⟨hi, hread⟩
        have valid : nb.address ≠ 0#u128 := hrow.2 ▸ haddr_nz
        have live := live_of_not_incomplete hinv_qd hrow.1 valid (by rw [hrc]; decide)
        intro row member same
        exact cacheRow_failure_due hinv_qd hnb valid (by simp [live]) row member (same.trans hrow.2.symm))
      (fun en proposal incomplete => by simp [after1] at proposal; subst en; cases incomplete)
  have hruns_post := hruns_post.resolve_right (fun refused => refused.fresh nb hrow.1 hrow.2)
  have hnud_rfc : _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter) =
      (some (readEntry { nb.entry with reach := .Delay }), []) := by
    rcases nb with ⟨a, _, ⟨rc, lk, rt⟩, _, _, _, _, _, _⟩; dsimp only at hrc; subst hrc
    cases rt <;> rfl
  have hqsend_eq : apply6QBase s1 q_d address after1 nd.NO_ACTIONS discovery.Confirmed.No m =
      (let r := _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter)
       { q_d with nd := (q_d.nd.setEntry s1.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }) := by
    have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, LinkEffect.no_actions_eq]
    dsimp only [apply6QBase, readConfirmed, after1]
    rw [hno, hnud_rfc]
    simp only [Option.map_some, Bool.false_and, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true,
      LinkEffect.no_actions_eq, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hmd_qd, _root_.Link.Calls.pushOwedUp_nil]
  refine ⟨s', es_post, q', happly,
    fun quiet => quiet.apply6 hinv_qd hinv' hpost (by rw [hs'_eq]) (.inr rfl), ?_⟩
  dsimp only; rw [← hqsend_eq]; exact ⟨hruns_post, fun e he => (hsil_post e he).1, hinv'⟩

/-- The check at the start of `sending6`'s stale step: a `Reachable` entry that asks for no
solicitation runs its own timer first. -/
private theorem sending6_timer_step (s1 : ArrayLink) (n : nd.Neighbour6) (now : U64)
    (hwn : n.entry.reach = .Reachable → n.want_ns = .Nothing) {α : Type}
    (K : ArrayLink → Result α) :
    (do
      let (r, b2) ←
        match n.entry.reach with
        | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
        | nd.Reach.Reachable => ok (nd.Reach.Reachable, true)
        | nd.Reach.Stale => ok (nd.Reach.Stale, false)
        | nd.Reach.Delay => ok (nd.Reach.Delay, false)
        | nd.Reach.Probe => ok (nd.Reach.Probe, false)
      let (s1', b3) ←
        match n.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let self2 ←
        if b2 && b3
        then
          discovery.Link.neighbour_timer Mem s1 now
            { n with entry := { n.entry with reach := r }, want_ns := s1' }
        else ok s1
      K self2) =
    (if n.entry.reach = .Reachable then
      (do let self2 ← discovery.Link.neighbour_timer Mem s1 now n; K self2)
     else K s1) := by
  rcases n with ⟨a, _, ⟨rc, lk, rt⟩, sn, dl, st, fl, wn, ln⟩
  cases rc <;> cases wn <;> simp_all [Std.bind_ok]

/-- The second half of `sending6`, from the neighbor's slot `pl` on. -/
private def sending6Tail (now : U64) (address : U128) (pl : Usize) (sx : ArrayLink) :
    Result ArrayLink := do
  let s2 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref sx.nd.cache
  let n1 ← Slice.index_usize s2 pl
  let (r1, b4) ←
    match n1.entry.reach with
    | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
    | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
    | nd.Reach.Stale => ok (nd.Reach.Stale, true)
    | nd.Reach.Delay => ok (nd.Reach.Delay, false)
    | nd.Reach.Probe => ok (nd.Reach.Probe, false)
  if b4
  then
    do
    let (after1, actions) ←
      nd.nud_step (some { n1.entry with reach := r1 }) (nd.Event.Send n1.entry.router)
    discovery.Link.apply6 Mem sx now address after1 actions discovery.Confirmed.No
  else ok sx

/-- `sending6Tail`: a `Stale` entry in slot `pl` moves to `Delay`, any other is left as it is. -/
private theorem sending6_tail (sx : ArrayLink) (pl : Usize) (hpl : pl.val < 8)
    (nbx : nd.Neighbour6) (now : U64) (address : U128)
    (hnbx : sx.nd.cache.val[pl.val]? = some nbx) :
    sending6Tail now address pl sx =
    (if nbx.entry.reach = .Stale then
      discovery.Link.apply6 Mem sx now address (some { nbx.entry with reach := .Delay })
        nd.NO_ACTIONS discovery.Confirmed.No
     else ok sx) := by
  obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec sx.nd.cache.to_slice pl
      (by simp [Slice.length, Array.val_to_slice]; exact hpl))
  have hnb0_eq : nb0 = nbx := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : pl.val < sx.nd.cache.val.length)
    rw [hnbx] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
  rw [hnb0_eq] at hnb0
  unfold sending6Tail
  rw [mem_cache_ref, Std.bind_ok, hnb0, Std.bind_ok]
  cases hrc : nbx.entry.reach with
  | Stale =>
    have hrec : { nbx.entry with reach := nd.Reach.Stale } = nbx.entry := by
      cases hne_e : nbx.entry; rw [hne_e] at hrc; dsimp only at hrc ⊢; subst hrc; rfl
    simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hrec, nud_step_send_stale nbx.entry hrc]
  | Incomplete | Reachable | Delay | Probe =>
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]

/-- What `sending6_spec` gives about `s'`, `es_pre`, `q1`, `m`, `es_post`, `q'`. -/
structure Sending6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (destination : U128) (s' : ArrayLink) (es_pre : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) (m : Bool) (es_post : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.sending6 Mem s s.now address destination = ok s'
  runs_pre : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1
  silent_pre : (∀ e ∈ es_pre, SilentAt c s.now.val e)
  clock_eq : q1.arp.clock = q.arp.clock
  pre : Sending6Pre q q1 (ip6Of address) s.now.val
  missed : _root_.Link.Calls.missedAt c q1.nd s.now.val m
  quiet : RowsQuiet s → RowsQuiet s'
  rest : (let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
      let q_d := if _root_.Link.Nd.isMulticast (ip6Of address) ||
          _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination) then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent (ip6Of destination) (ip6Of address) } }
      let q_send :=
        if _root_.Link.Nd.isMulticast (ip6Of address) then q_d
        else match q1.nd.cache (ip6Of address) with
          | some en =>
              if en.reach ≠ .incomplete then
                let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                { q_d with nd := (q_d.nd.setEntry s.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }
              else q_d
          | none => q_d
      Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
      (∀ e ∈ es_post, SilentAt c s.now.val e) ∧
      StateInv c s' q')

/-- Core spec for `discovery.Link.sending6`: updates the destination cache (emitting an optional
silent `.collectDest` step BEFORE `Step.send6`); when the next-hop entry is `Reachable` and its
ReachableTime has run out (RFC 4861 7.3.3: the change to `Stale` may wait for the send, not past
it) first runs that entry's timer, the log's `.nud … .reachableTimeout`; and when the entry is
then `Stale`, advances it to `Delay` via `apply6_spec`. -/
theorem sending6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address destination : U128)
    (haddr_nz : address ≠ 0#u128)
    (hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = address →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ address ≠ 1#u128) :
    ∃ s' es_pre q1 m es_post q', Sending6SpecPost c s q address destination s' es_pre q1 m es_post q' := by
  obtain ⟨hmc_a, _⟩ := is_multicast_spec address
  obtain ⟨hmc_d, _⟩ := is_multicast_spec destination
  obtain ⟨s1, es_pre, q1, m, q_d, d1, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1,
    hqd_def, hqd_cache, hmd_qd, hm_qd', hinv_qd, hinv1d, hqd_d1, hflag_d1⟩ :=
    sending6_dest_step inv address destination haddr_nz
  have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1_eq]
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have quiet1 : RowsQuiet s → RowsQuiet s1 := fun quiet => quiet.unread (by rw [hs1_eq]; rfl)
  obtain ⟨pl, place_post⟩ := place_spec s1.nd address
  have hpl := place_post.run
  have hpl_le := place_post.idx_le
  have hpl_hz := place_post.zero_full
  have hpl_lt := place_post.found
  have hpl_ne := place_post.no_dup
  have hq1_cache : q1.nd.cache = q.nd.cache := by rw [hq1_eq]
  have hpre_same : (∀ e', q1.nd.cache (ip6Of address) = some e' → e'.reach = .reachable →
        s.now.val < q1.nd.since (ip6Of address) + q1.nd.vars.reachableTime) →
      Sending6Pre q q1 (ip6Of address) s.now.val := by
    intro hfresh
    refine ⟨by rw [hq1_eq], by rw [hq1_eq],
      fun e he => ⟨e, by rw [hq1_cache]; exact he, rfl, Iff.rfl⟩, hfresh⟩
  have hclk_same : q1.arp.clock = q.arp.clock := by rw [hq1_eq]
  by_cases hpl8 : pl = 8#usize
  · have hq1_none : q1.nd.cache (ip6Of address) = none := by
      rw [← hqd_cache]
      refine cache_none_of_absent hinv_qd address fun nb hnb => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact hpl_ne haddr_nz j (by rw [hpl8]; exact hj8) _ (List.getElem?_eq_getElem hj)
    have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s1 := by
      have hdis_f : Link.ipv6_disabled Mem s = ok false :=
        LinkEffect.ipv6_disabled_false Mem s (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
      unfold discovery.Link.sending6
      rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide),
          hmc_a, Std.bind_ok, hmc_d, Std.bind_ok, hs1_exec, Std.bind_ok, hpl, Std.bind_ok, cache_len_eq, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hpl8)]
    refine ⟨s1, es_pre, q1, m, [], q_d, { run := hsend_exec,
                                          runs_pre := hruns_pre,
                                          silent_pre := hsil_pre,
                                          clock_eq := hclk_same,
                                          pre := hpre_same (fun e' he' _ => by rw [hq1_none] at he'; cases he'),
                                          missed := hm1,
                                          quiet := quiet1,
                                          rest := ?_ }⟩
    dsimp only; rw [← hqd_def, hq1_none]
    split_ifs <;> exact ⟨.nil rfl, by simp, hinv_qd⟩
  · have hpl_lt8 : pl.val < 8 := by
      have hne8 : pl.val ≠ 8 := fun e => hpl8 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    obtain ⟨_, nb, hnb_get, hnb_addr⟩ := hpl_lt hpl_lt8
    have hnb_mem_s1 : nb ∈ s1.nd.cache.val := List.mem_of_getElem? hnb_get
    have hnb_mem_s : nb ∈ s.nd.cache.val := by rwa [← hs1_cache]
    have hnz_nb : nb.address ≠ 0#u128 := hnb_addr ▸ haddr_nz
    have haddr_nm : address.val / 2 ^ 120 ≠ 0xff :=
      hnb_addr ▸ hinv_qd.cache_nonmcast nb hnb_mem_s1 hnz_nb
    have hmc_f : _root_.Link.Nd.isMulticast (ip6Of address) = false := isMulticast_ip6Of_false address haddr_nm
    have hq1_view : q1.nd.cache (ip6Of address) = if nb.failed then none else some (readEntry nb.entry) := by
      rw [← hqd_cache, ← hnb_addr]; exact cache_of_mem hinv_qd hnb_mem_s1 hnz_nb
    have hq1_some : nb.failed = false → q1.nd.cache (ip6Of address) = some (readEntry nb.entry) :=
      fun h => by rw [hq1_view, h]; rfl
    have hnb_cf := hinv_qd.cache_fields nb hnb_mem_s1 hnz_nb
    have hwn_nb : nb.entry.reach = .Reachable → nb.want_ns = .Nothing := by
      intro hre
      by_contra hne
      rcases (hnb_cf.want_ns_sent hne).2 with h | h <;> rw [hre] at h <;> cases h
    have hbody : discovery.Link.sending6 Mem s s.now address destination =
        (if nb.entry.reach = .Reachable then
          (do let self2 ← discovery.Link.neighbour_timer Mem s1 s.now nb
              sending6Tail s.now address pl self2)
         else sending6Tail s.now address pl s1) := by
      obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl_lt8))
      have hnb0_eq : nb0 = nb := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl_lt8 : pl.val < s1.nd.cache.val.length)
        rw [hnb_get] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
      rw [hnb0_eq] at hnb0
      have hdis_f : Link.ipv6_disabled Mem s = ok false :=
        LinkEffect.ipv6_disabled_false Mem s (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
      unfold discovery.Link.sending6
      rw [hdis_f, Std.bind_ok, ite_eq_right_of_eq_false _ _ (by decide),
          hmc_a, Std.bind_ok, hmc_d, Std.bind_ok, hs1_exec, Std.bind_ok, hpl, Std.bind_ok, cache_len_eq, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hpl8), mem_cache_ref, Std.bind_ok, hnb0, Std.bind_ok]
      exact sending6_timer_step s1 nb s.now hwn_nb (sending6Tail s.now address pl)
    have hreach_reachable : (readEntry nb.entry).reach = .reachable ↔ nb.entry.reach = .Reachable := by
      cases h : nb.entry.reach <;> simp [readEntry, readReach, h]
    by_cases haged : nb.entry.reach = .Reachable ∧ nb.since.val + s1.nd.reachable_ms.val ≤ s.now.val
    · -- RFC 4861 7.3.3: the entry's ReachableTime has run out. Its timer runs first.
      obtain ⟨hre, hel⟩ := haged
      have hel' : nb.since.val + s1.nd.reachable_ms.val ≤ s1.now.val := by rwa [hs1_now]
      obtain ⟨s2, es_nt, q2s, nb2, neighbour_timer_aged_post⟩ :=
        neighbour_timer_aged_spec hinv1d pl hpl_lt8 nb hnb_get hnz_nb hre hel'
      have hnt_exec := neighbour_timer_aged_post.run
      have hruns_nt := neighbour_timer_aged_post.runs
      have hsil_nt := neighbour_timer_aged_post.silent
      have hshape_nt := neighbour_timer_aged_post.shapes
      have hs2_eq := neighbour_timer_aged_post.frame
      have hcache2 := neighbour_timer_aged_post.cache_set
      have hnb2_addr := neighbour_timer_aged_post.address_eq
      have hnb2_entry := neighbour_timer_aged_post.entry_stale
      have hinv2 := neighbour_timer_aged_post.inv
      have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_eq]
      have hsil_nt' : ∀ e ∈ es_nt, SilentAt c s.now.val e := fun e he => hs1_now ▸ hsil_nt e he
      have hnt_exec' : discovery.Link.neighbour_timer Mem s1 s.now nb = ok s2 := by
        rw [← hs1_now]; exact hnt_exec
      have hdest_nt : q2s.nd.dest = d1 := runs_dest_eq hshape_nt hruns_nt
      obtain ⟨X, hX⟩ : ∃ X : _root_.Link.Calls.State, X = withDest q2s q1.nd.dest := ⟨_, rfl⟩
      have hruns_q1 : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_nt X := by
        have h := runs_withDest (q := withDest q1 d1) q1.nd.dest hshape_nt hruns_nt
        rw [hX]; exact h
      have hrc2 : nb2.entry.reach = .Stale := by rw [hnb2_entry]
      have hn2 : s2.nd.cache.val[pl.val]? = some nb2 := by
        rw [hcache2]; exact List.getElem?_set_self (by rw [cache_len_8]; exact hpl_lt8)
      have hnz2 : nb2.address ≠ 0#u128 := hnb2_addr ▸ hnz_nb
      have hq2c : q2s.nd.cache (ip6Of address) = some (readEntry nb2.entry) := by
        have h := neighbour_cache_read hinv2 pl hpl_lt8 nb2 hn2 hnz2
          (live_of_not_incomplete hinv2 (List.mem_of_getElem? hn2) hnz2 (by rw [hrc2]; decide))
        rw [hnb2_addr, hnb_addr] at h
        exact h
      have hq2cX : X.nd.cache (ip6Of address) = some (readEntry nb2.entry) := by rw [hX]; exact hq2c
      have hq_hop : q.nd.cache (ip6Of address) = some (readEntry nb.entry) := by
        have h := neighbour_cache_read inv pl hpl_lt8 nb (by rw [← hs1_cache]; exact hnb_get) hnz_nb
          (live_of_not_incomplete inv hnb_mem_s hnz_nb (by rw [hre]; decide))
        rw [hnb_addr] at h
        exact h
      have hact_s2 : activeCount s2.nd.cache.val = activeCount s.nd.cache.val := by
        rw [hcache2, ← hs1_cache]
        have h1 := activeCount_set s1.nd.cache.val pl.val nb2 (by rw [cache_len_8]; exact hpl_lt8)
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl_lt8) = nb := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl_lt8 : pl.val < s1.nd.cache.val.length)
          rw [hnb_get] at h; exact Option.some.inj h.symm
        rw [hnb_el] at h1
        dsimp only at h1
        simp only [hre, hnb2_entry] at h1
        simp at h1
        omega
      obtain ⟨hact_b, haddr_ne1⟩ := hstale_active nb hnb_mem_s hnb_addr (Or.inr hre)
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c X.nd s.now.val
      have hm2s : _root_.Link.Calls.missedAt c q2s.nd s.now.val m2 := by
        rw [hX] at hm2; exact hm2
      let q_dD : _root_.Link.Calls.State :=
        { q2s with nd := { q2s.nd with missedDeadline := m2 } }
      have hinv_qdD : StateInv c s2 q_dD := hinv2.with_missedDeadline m2 (fun h => hm2s.mpr (Or.inl h))
      have hm_qdD : _root_.Link.Calls.missedAt c q_dD.nd s2.now.val m2 := by
        rw [hs2_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm2s.mpr (Or.inr hov))⟩
      obtain ⟨s', es_post, q', happly, quiet2, hrest⟩ :=
        sending6_stale_helper hinv_qdD address nb2 m2 haddr_nz haddr_nm haddr_ne1
          (by rw [hact_s2]; exact hact_b) ⟨List.mem_of_getElem? hn2, hnb2_addr.trans hnb_addr⟩ hrc2 rfl hm_qdD
      have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s' := by
        rw [hbody, ite_eq_left hre, hnt_exec', Std.bind_ok,
          sending6_tail s2 pl hpl_lt8 nb2 s.now address hn2, ite_eq_left hrc2]
        rwa [hs2_now] at happly
      have hvars_s2 : s2.nd.link_mtu = s.nd.link_mtu ∧ s2.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
          s2.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
          s2.nd.retrans_ms = s.nd.retrans_ms := by
        rw [hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hqd_spec : (if _root_.Link.Nd.isMulticast (ip6Of address) ||
              _root_.Link.Nd.isMulticast (ip6Of destination) ||
              _root_.Link.Nd.isUnspecified (ip6Of destination) then
            { X with nd := { X.nd with missedDeadline := m2 } }
          else
            { { X with nd := { X.nd with missedDeadline := m2 } } with
              nd := { { X with nd := { X.nd with missedDeadline := m2 } }.nd with
                dest := { X with nd := { X.nd with missedDeadline := m2 } }.nd.dest.sent
                  (ip6Of destination) (ip6Of address) } }) =
          q_dD := by
        have hd := congrArg (fun x => x.nd.dest) hflag_d1
        rw [hX]
        cases hfl : (_root_.Link.Nd.isMulticast (ip6Of address) ||
            _root_.Link.Nd.isMulticast (ip6Of destination) ||
            _root_.Link.Nd.isUnspecified (ip6Of destination))
        · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          dsimp only [q_dD, withDest] at hd ⊢
          rw [hd, ← hdest_nt]
        · simp only [hfl, ↓reduceIte] at hd ⊢
          dsimp only [q_dD, withDest] at hd ⊢
          rw [hd, ← hdest_nt]
      refine ⟨s', es_pre ++ es_nt, X, m2, es_post, q', { run := hsend_exec,
                                                         runs_pre := runs_append hruns_pre hruns_q1,
                                                         silent_pre := silentAt_append hsil_pre hsil_nt',
                                                         clock_eq := ?_,
                                                         pre := ?_,
                                                         missed := hm2,
                                                         quiet := quiet2 ∘ neighbour_timer_aged_post.quiet ∘ quiet1,
                                                         rest := ?_ }⟩
      · rw [hX]
        show q2s.arp.clock = q.arp.clock
        rw [hinv2.clock_eq, inv.clock_eq, hs2_now]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hX]
          show q2s.nd.vars = q.nd.vars
          rw [hinv2.vars_eq, inv.vars_eq, hvars_s2.1, hvars_s2.2.1, hvars_s2.2.2.1, hvars_s2.2.2.2.1,
            hvars_s2.2.2.2.2]
        · rw [hX]
          show q2s.nd.ipv6Disabled = q.nd.ipv6Disabled
          rw [hinv2.ipv6_enabled, inv.ipv6_enabled]
        · intro e he
          rw [hq_hop] at he; cases he
          refine ⟨readEntry nb2.entry, hq2cX, ?_, ?_⟩
          · simp [readEntry, hnb2_entry, hre]
          · simp [readEntry, readReach, hnb2_entry, hre]
        · intro e' he' hre'
          rw [hq2cX] at he'; cases he'
          simp [readEntry, readReach, hnb2_entry] at hre'
      · dsimp only
        rw [hqd_spec]
        have hne_inc : (readEntry nb2.entry).reach ≠ .incomplete := by simp [readEntry, readReach, hrc2]
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq2cX]
        rw [ite_eq_left hne_inc]
        simpa only [hs2_now] using hrest
    · -- The send finds the entry as it is: no timer runs, or it has not run out.
      have hidle : ∀ {α : Type} (K : ArrayLink → Result α),
          (if nb.entry.reach = .Reachable then
            (do let self2 ← discovery.Link.neighbour_timer Mem s1 s.now nb; K self2)
           else K s1) = K s1 := by
        intro α K
        by_cases hr : nb.entry.reach = .Reachable
        · have hel : ¬ (nb.since.val + s1.nd.reachable_ms.val ≤ s1.now.val) := by
            rw [hs1_now]; exact fun h => haged ⟨hr, h⟩
          have h := neighbour_timer_reachable_idle s1 nb
            (live_of_not_incomplete hinv_qd hnb_mem_s1 hnz_nb (by rw [hr]; decide)) hr hel
          rw [hs1_now] at h
          rw [ite_eq_left hr, h, Std.bind_ok]
        · rw [ite_eq_right hr]
      have hbody' := hbody
      have hfresh : ∀ e', q1.nd.cache (ip6Of address) = some e' → e'.reach = .reachable →
          s.now.val < q1.nd.since (ip6Of address) + q1.nd.vars.reachableTime := by
        intro e' he' hre'
        have hlive : nb.failed = false := by
          cases hbf : nb.failed
          · rfl
          · rw [hq1_view, hbf] at he'; simp at he'
        rw [hq1_some hlive] at he'; cases he'
        have hre := hreach_reachable.mp hre'
        have hnot : ¬ nb.since.val + s1.nd.reachable_ms.val ≤ s.now.val := fun h => haged ⟨hre, h⟩
        have hsince : nb.since.val = q1.nd.since (ip6Of address) := by
          have h := hnb_cf.since_eq hlive
          rw [hqd_d1] at h
          rw [hnb_addr] at h
          exact h
        have hvars1 : q1.nd.vars = ⟨s1.nd.link_mtu.val, s1.nd.cur_hop_limit.val,
            s1.nd.base_reachable_ms.val, s1.nd.reachable_ms.val, s1.nd.retrans_ms.val⟩ := by
          have h := hinv_qd.vars_eq
          rw [hqd_d1] at h
          exact h
        rw [← hsince, hvars1]
        simp only
        omega
      have hpre := hpre_same hfresh
      cases hrc : nb.entry.reach with
      | Stale =>
        obtain ⟨hact_b, haddr_ne1⟩ := hstale_active nb hnb_mem_s hnb_addr (Or.inl hrc)
        obtain ⟨s', es_post, q', happly, quiet2, hrest⟩ :=
          sending6_stale_helper hinv_qd address nb m haddr_nz haddr_nm haddr_ne1
            (by rw [hs1_cache]; exact hact_b) ⟨hnb_mem_s1, hnb_addr⟩ hrc hmd_qd hm_qd'
        have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s' := by
          rw [hbody, hidle, sending6_tail s1 pl hpl_lt8 nb s.now address hnb_get, ite_eq_left hrc]
          rwa [hs1_now] at happly
        refine ⟨s', es_pre, q1, m, es_post, q', { run := hsend_exec,
                                                  runs_pre := hruns_pre,
                                                  silent_pre := hsil_pre,
                                                  clock_eq := hclk_same,
                                                  pre := hpre,
                                                  missed := hm1,
                                                  quiet := quiet2 ∘ quiet1,
                                                  rest := ?_ }⟩
        dsimp only; rw [← hqd_def]
        have hne_inc : (readEntry nb.entry).reach ≠ .incomplete := by simp [readEntry, readReach, hrc]
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte,
          hq1_some (live_of_not_incomplete hinv_qd hnb_mem_s1 hnz_nb (by rw [hrc]; decide))]
        rw [ite_eq_left hne_inc]
        simpa only [hs1_now] using hrest
      | Incomplete | Reachable | Delay | Probe =>
        have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s1 := by
          rw [hbody, hidle, sending6_tail s1 pl hpl_lt8 nb s.now address hnb_get, ite_eq_right (by simp [hrc])]
        refine ⟨s1, es_pre, q1, m, [], q_d, { run := hsend_exec,
                                              runs_pre := hruns_pre,
                                              silent_pre := hsil_pre,
                                              clock_eq := hclk_same,
                                              pre := hpre,
                                              missed := hm1,
                                              quiet := quiet1,
                                              rest := ?_ }⟩
        dsimp only; rw [← hqd_def]
        by_cases hbf : nb.failed = true
        · simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq1_view, hbf]
          exact ⟨.nil rfl, by simp, hinv_qd⟩
        have hlive : nb.failed = false := by simpa using hbf
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq1_some hlive]
        split_ifs with hne_inc
        · have hrc_en : (readEntry nb.entry).reach = .reachable ∨ (readEntry nb.entry).reach = .delay ∨ (readEntry nb.entry).reach = .probe := by
            simp [readEntry, readReach, hrc] at hne_inc ⊢
          rw [sending6_set_same hinv_qd address s.now.val (readEntry nb.entry) haddr_nz (by rw [hqd_cache]; exact hq1_some hlive) hrc_en]
          exact ⟨.nil rfl, by simp, hinv_qd⟩
        · exact ⟨.nil rfl, by simp, hinv_qd⟩

/-- What `wrapping6_spec` gives about `s'`, `es_pre`, `q1`, `m`, `es_post`, `q'`. -/
structure Wrapping6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (now : U64) (hop : U128) (out : Slice U8) (s' : ArrayLink) (es_pre : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) (m : Bool) (es_post : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : Link.wrapping6 Mem s now hop out = ok s'
  runs_pre : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1
  silent : (∀ e ∈ es_pre, SilentAt c (max s.now.val (min now.val (U64.max - 1))) e)
  clock_eq : q1.arp.clock = max s.now.val (min now.val (U64.max - 1))
  enabled : q1.nd.ipv6Disabled = false
  pre : Sending6Pre q q1 (ip6Of hop) (max s.now.val (min now.val (U64.max - 1)))
  missed : _root_.Link.Calls.missedAt c q1.nd (max s.now.val (min now.val (U64.max - 1))) m
  quiet : now.val ≤ s.now.val → RowsQuiet s → RowsQuiet s'
  post : (let dst := _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24
      let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
      let q_d := if _root_.Link.Nd.isMulticast (ip6Of hop) ||
          _root_.Link.Nd.isMulticast dst || _root_.Link.Nd.isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst (ip6Of hop) } }
      let q_send :=
        if _root_.Link.Nd.isMulticast (ip6Of hop) then q_d
        else match q1.nd.cache (ip6Of hop) with
          | some en =>
              if en.reach ≠ .incomplete then
                let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                { q_d with nd := (q_d.nd.setEntry (max s.now.val (min now.val (U64.max - 1))) (ip6Of hop) r.1 false).act (ip6Of hop) r.2 }
              else q_d
          | none => q_d
      Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
      (∀ e ∈ es_post, SilentAt c (max s.now.val (min now.val (U64.max - 1))) e) ∧
      StateInv c s' q')

/-- Full spec for `Link.wrapping6`: advances the clock (emitting an optional silent `Step.tick`),
extracts the IPv6 destination address at frame offset 38, and invokes `sending6_spec`. -/
theorem wrapping6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (hop : U128) (out : Slice U8)
    (hhop_nz : hop ≠ 0#u128)
    (hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = hop →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ hop ≠ 1#u128) :
    ∃ s' es_pre q1 m es_post q', Wrapping6SpecPost c s q now hop out s' es_pre q1 m es_post q' := by
  let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
  have hs1_adv : Link.advance Mem s now = ok s1 := advance_spec s now
  have hs1_now : s1.now.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have htick : ∃ es_t q_t,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_t q_t ∧
      (∀ e ∈ es_t, SilentAt c s1.now.val e) ∧
      q_t.arp.clock = s1.now.val ∧ q_t.nd.cache = q.nd.cache ∧ q_t.nd.vars = q.nd.vars ∧
      StateInv c s1 q_t := by
    by_cases hlt : callNow now > s.now
    · obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd (callNow now).val
      have hle : q.arp.clock ≤ (callNow now).val := by rw [inv.clock_eq]; have : s.now.val < (callNow now).val := hlt; omega
      let q_t := { q.at (callNow now).val with nd := { q.nd with missedDeadline := m0 } }
      have hstep : _root_.Link.Calls.Step c q (.tick (callNow now).val) q_t := ⟨hle, m0, hm0, rfl⟩
      have hinv_t : StateInv c s1 q_t := by
        have hs1_eq : s1 = { s with now := callNow now } := by dsimp only [s1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [hs1_eq]
        exact (inv.tick (callNow now) (by have : s.now.val < (callNow now).val := hlt; omega)).with_missedDeadline m0
          (fun h => hm0.mpr (Or.inl h))
      have hs1_now' : s1.now.val = (callNow now).val := by
        have : s1.now = callNow now := by dsimp only [s1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [this]
      refine ⟨[.tick (callNow now).val], q_t, runs_single_step hstep, ?_, ?_, rfl, rfl, hinv_t⟩
      · intro e he; simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr (congrArg some hs1_now'.symm)⟩
      · simp [q_t, _root_.Link.Calls.State.at, hs1_now']
    · have hs1_eq : s1 = s := by dsimp only [s1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      exact ⟨[], q, .nil rfl, by simp, by rw [hs1_eq]; exact inv.clock_eq, rfl, rfl, hs1_eq ▸ inv⟩
  obtain ⟨es_t, q_t, hruns_t, hsil_t, hqt_clk, hqt_cache, hqt_vars, hinv_t⟩ := htick
  obtain ⟨dst, hdst_loop, hdst_eq⟩ := wrapping6_dst_spec out
  obtain ⟨s', es_pre, q1, m, es_post, q', sending6_post⟩ :=
    sending6_spec hinv_t hop dst hhop_nz hstale_active
  have hsend := sending6_post.run
  have hruns_pre := sending6_post.runs_pre
  have hsil_pre := sending6_post.silent_pre
  have hclk1 := sending6_post.clock_eq
  have hpre1 := sending6_post.pre
  have hm1 := sending6_post.missed
  have hrest := sending6_post.rest
  have hwrap : Link.wrapping6 Mem s now hop out = ok s' := by
    unfold Link.wrapping6
    rw [hs1_adv, Std.bind_ok, hdst_loop, Std.bind_ok]; exact hsend
  refine ⟨s', es_t ++ es_pre, q1, m, es_post, q', { run := hwrap,
                                                    runs_pre := runs_append hruns_t hruns_pre,
                                                    silent := fun e he => (List.mem_append.mp he).elim (fun h => hs1_now ▸ hsil_t e h) (fun h => hs1_now ▸ hsil_pre e h),
                                                    clock_eq := hclk1.trans (hqt_clk.trans hs1_now),
                                                    enabled := hpre1.2.1.trans hinv_t.ipv6_enabled,
                                                    pre := ⟨hpre1.1.trans hqt_vars, hpre1.2.1.trans (hinv_t.ipv6_enabled.trans inv.ipv6_enabled.symm),
                                                        fun e he => hpre1.2.2.1 e (by rw [hqt_cache]; exact he), by rw [← hs1_now]; exact hpre1.2.2.2⟩,
                                                    missed := by rw [← hs1_now]; exact hm1,
                                                    quiet := fun same quiet => sending6_post.quiet (quiet.unread (congrArg
                                                      (·, s.nd.own, s.nd.own_len, s.nd.retrans_ms, s.nd.cache, s.nd.routers)
                                                      (UScalar.eq_of_val_eq (by omega : s1.now.val = s.now.val)))),
                                                    post := ?_ }⟩
  simpa only [hdst_eq, hs1_now] using hrest

/-- What `withdraw_spec` gives about `s'`, `q'`. -/
structure WithdrawSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (s' : ArrayLink) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.withdraw Mem s address = ok s'
  step : _root_.Link.Calls.Step c q
      (.request s.now.val (.withdraw (bytes16 address))
        (_root_.Link.Nd.Host.without q.nd.own (ip6Of address)) []) q'
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Full spec for `discovery.Link.withdraw`: emits `Step.request` for `.withdraw` and preserves
`StateInv` and all 5 RS fields. -/
theorem withdraw_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' q', WithdrawSpecPost c s q address s' q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s', hw_exec, hw_eq, _, _, _, hinv'⟩ := withdraw_core inv address m hm
  let own' := _root_.Link.Nd.Host.without q.nd.own (ip6Of address)
  let q_w : _root_.Link.Calls.State :=
    { q with
      dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
      nd := { q.nd with
        own := own'
        owedNa := _root_.Link.Calls.filterAssignedNa own' q.nd.owedNa
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q (.request s.now.val (.withdraw (bytes16 address)) own' []) q_w := by
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inr ⟨Or.inl ⟨ip6Of address, ip6Of_toList address, rfl, rfl⟩, trivial,
      none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩⟩
    dsimp only [q_w]
    rw [state_at_self q s.now.val inv.clock_eq]
    by_cases hc : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) <;> simp [hc]
  exact ⟨s', q_w, { run := hw_exec,
                    step := hstep,
                    solicit := ⟨by rw [hw_eq], by rw [hw_eq], by rw [hw_eq], by rw [hw_eq], Or.inl (by rw [hw_eq])⟩,
                    inv := hinv',
                    capacity := fun cap => cap.frame (by rw [hw_eq]) (by rw [hw_eq]) (by rw [hw_eq]) }⟩

/-- What `request_spec_with_capacity` gives about `s'`, `own'`, `reports`, `q'`. -/
structure RequestSpecWithCapacityPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.AddressRequest) (s' : ArrayLink) (own' : List _root_.Link.Nd.Host.OwnAddress) (reports : List StackBoundary.AddressReport) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.request Mem s s.now rq = ok s'
  step : _root_.Link.Calls.Step c q
      (.request s.now.val (readAddressRequest rq) own' reports) q'
  rs_fields : (RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)))
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Unconditional full spec for `discovery.Link.request` (handles every
`AddressRequest`, including unsupported finite lifetimes, invalid addresses,
and full address tables as clean no-ops). -/
theorem request_spec_with_capacity {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports q', RequestSpecWithCapacityPost c s q rq s' own' reports q' := by
  cases rq with
  | Install address anycast pref val =>
    obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    let q_noop : _root_.Link.Calls.State := { q.at s.now.val with nd := { q.nd with missedDeadline := m } }
    have hinv_noop : StateInv c s q_noop := by
      have hq : q_noop = { q with nd := { q.nd with missedDeadline := m } } := by
        dsimp only [q_noop]; rw [state_at_self q s.now.val inv.clock_eq]
      rw [hq]; exact inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have hrs_self : RsFieldsUnchangedOrCleared s s := ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    by_cases hlife : pref.isSome ∨ val.isSome
    · have hb_life : (pref.isSome || val.isSome) = true := by
        rcases hlife with h | h <;> simp [h]
      have hreq : discovery.Link.request Mem s s.now (.Install address anycast pref val) = ok s := by
        unfold discovery.Link.request
        simp [core.option.Option.is_some, hb_life]
      have hlife' : (pref.map (·.val)).isSome ∨ (val.map (·.val)).isSome := by
        rcases hlife with h | h <;> simp [h]
      refine ⟨s, q.nd.own, [], q_noop, { run := hreq, step := ?_, rs_fields := Or.inl hrs_self,
                                         inv := hinv_noop, capacity := id }⟩
      exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨inv.supportsLifetimes_eq, hlife'⟩)), rfl, rfl, rfl⟩⟩
    · have hp : pref = none := by cases pref with | none => rfl | some _ => exfalso; exact hlife (Or.inl rfl)
      have hv : val = none := by cases val with | none => rfl | some _ => exfalso; exact hlife (Or.inr rfl)
      subst hp; subst hv
      have hreq_eq : discovery.Link.request Mem s s.now (.Install address anycast none none) =
          discovery.Link.install Mem s s.now address anycast := by
        unfold discovery.Link.request
        simp [core.option.Option.is_some]
      by_cases hbad : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
      · obtain ⟨hmc_exec, hmc_eq⟩ := is_multicast_spec address
        have hcond_t : ((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true := by
          rcases hbad with rfl | rfl | hm'
          · simp
          · simp
          · simp only [hm', decide_true, Bool.or_true]
        have hinst : discovery.Link.install Mem s s.now address anycast = ok s := by
          have hdis_f : Link.ipv6_disabled Mem s = ok false :=
            LinkEffect.ipv6_disabled_false Mem s (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
          unfold discovery.Link.install
          rw [hdis_f, Std.bind_ok, hmc_exec, Std.bind_ok]
          simp only [Bool.false_or]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
        have hinv_a : ¬ ∃ addr : _root_.Link.Nd.Ip6, addr.toList = bytes16 address ∧
            _root_.Link.Nd.isUnspecified addr = false ∧ _root_.Link.Nd.isLoopback addr = false ∧
            _root_.Link.Nd.isMulticast addr = false := by
          rintro ⟨addr, hlist, hu, hlb, hmc⟩
          have heq : addr = ip6Of address := Vector.ext fun i hi => by
            have := congrArg (fun l => l[i]?) (hlist.trans (ip6Of_toList address).symm)
            simpa [hi] using this
          subst heq
          rcases hbad with rfl | rfl | hm'
          · exact absurd ((isUnspecified_ip6Of_iff 0#u128).mpr rfl) (by rw [hu]; decide)
          · exact absurd ((isLoopback_ip6Of_iff 1#u128).mpr rfl) (by rw [hlb]; decide)
          · have hmc_t : _root_.Link.Nd.isMulticast (ip6Of address) = true :=
              (isMulticast_ip6Of_iff address).mpr hm'
            rw [hmc_t] at hmc; cases hmc
        refine ⟨s, q.nd.own, [], q_noop, { run := hreq_eq.trans hinst, step := ?_,
                                           rs_fields := Or.inl hrs_self, inv := hinv_noop, capacity := id }⟩
        exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inr (Or.inl hinv_a), rfl, rfl, rfl⟩⟩
      · push Not at hbad
        obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hbad
        by_cases hcap : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address) ∨
            s.nd.own_len.val < 4
        · obtain ⟨s', own', reports, q', install_post⟩ :=
            install_spec inv address anycast ⟨haddr_nz, haddr_ne1, haddr_nm, hcap⟩
          exact ⟨s', own', reports, q', { run := hreq_eq.trans install_post.run, step := install_post.step,
                                          rs_fields := install_post.rs_fields, inv := install_post.inv,
                                          capacity := install_post.capacity }⟩
        · push Not at hcap
          obtain ⟨hnot_in, hlen_ge4⟩ := hcap
          have hlen_eq4 : s.nd.own_len.val = 4 := Nat.le_antisymm inv.own_len_le hlen_ge4
          have hnot_mem : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ address := by
            intro o ho heq
            obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho
            have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
            rw [List.length_take, hown4, Nat.min_eq_left inv.own_len_le] at hi
            have hgi : s.nd.own.val[i]? = some o := by
              rw [← List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by rw [List.length_take, hown4]; omega)]
              exact congrArg some hget
            exact hnot_in i hi (by simp [hgi, heq])
          obtain ⟨hmc_exec, _⟩ := is_multicast_spec address
          have hcond_f : ¬ (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true) := by
            rw [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm]; decide
          obtain ⟨prev, hprev, hprev_le, hprev_ne, hprev_lt⟩ := own_place_spec s.nd address inv.own_len_le
          have hprev_eq : prev = s.nd.own_len := by
            by_contra hne
            have hlt : prev.val < s.nd.own_len.val := by
              have : prev.val ≠ s.nd.own_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
            obtain ⟨o, ho, haddr_eq⟩ := hprev_lt hlt
            exact hnot_in prev.val hlt (by simp [ho, haddr_eq])
          have hprev_nlt : ¬ (prev < s.nd.own_len) := by rw [hprev_eq]; scalar_tac
          obtain ⟨s1, hd_exec, hs1_eq, hs1_ost, hs1_olen, hs1_ring⟩ :=
            drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
          -- Every element in `s.owed` passes `keep` because `address` is not assigned in `q.nd.own`
          have hnot_ass : q.nd.assigned (ip6Of address) = false := by
            unfold _root_.Link.Calls.NdState.assigned
            rw [List.any_eq_false]
            intro o ho
            rw [inv.own_eq] at ho
            obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp ho
            have hx_ne : x.address ≠ address := hnot_mem x hx
            cases hst : x.state <;> simp [hst] at hfx
            · subst hfx; simp
            · subst hfx
              have hne : ip6Of x.address ≠ ip6Of address := fun e => hx_ne (ip6Of_inj e)
              simp [hne]
          have hring_eq : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
              ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
            rw [hs1_ring]
            apply List.filter_eq_self.mpr
            intro item hmem
            cases item with
            | Arp _ => rfl
            | Nd out =>
              obtain ⟨dropped, live, _, _, hlive⟩ := inv.owed_nd_rel
              have hout_mem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
                List.mem_filterMap.mpr ⟨.Nd out, hmem, rfl⟩
              obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive hout_mem
              obtain ⟨target, htip, hhdr, _⟩ := hrel.header_source
              dsimp only
              rw [hhdr]
              have hne_t : target ≠ address := fun e => by
                have hass : q.nd.assigned sol.target = true := hrel.target_assigned
                rw [← htip, e, hnot_ass] at hass; cases hass
              simp [hne_t]
          have hs1_wo : discovery.Link.withdraw_own Mem s1 address = ok s1 := by
            unfold discovery.Link.withdraw_own
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1, hprev, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hprev_eq)]
          have hs1_cap : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1]; unfold nd.Nd.own_capacity
            simp only [array_as_ref_eq, Std.bind_ok]
            apply congrArg ok; apply UScalar.eq_of_val_eq
            simp [Slice.len, Array.val_to_slice, s.nd.own.property]
          have hs1_len_eq4 : s1.nd.own_len = 4#usize := by
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1]; exact UScalar.eq_of_val_eq hlen_eq4
          have hinst : discovery.Link.install Mem s s.now address anycast = ok s1 := by
            have hdis_f : Link.ipv6_disabled Mem s = ok false :=
              LinkEffect.ipv6_disabled_false Mem s (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
            unfold discovery.Link.install
            rw [hdis_f, Std.bind_ok, hmc_exec, Std.bind_ok]
            simp only [Bool.false_or]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_f), hprev, Std.bind_ok,
                ite_eq_right_of_eq_false _ _ (eq_false hprev_nlt), Std.bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, hd_exec, Std.bind_ok]
            rw [hs1_wo, Std.bind_ok, hs1_cap, Std.bind_ok,
                ite_eq_left_of_eq_true _ _ (eq_true hs1_len_eq4)]
          have hno_own : (q.nd.own.any fun o => o.address.toList == bytes16 address) = false := by
            rw [List.any_eq_false]
            intro o ho; rw [inv.own_eq] at ho
            obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp ho
            have hx_ne := hnot_mem x hx
            cases hst : x.state <;> simp [hst] at hfx
            · subst hfx; simp only [beq_iff_eq]; intro heq
              exact hx_ne (ip6Of_inj (Vector.ext fun i hi => by
                have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
                simpa [hi] using this))
            · subst hfx; simp only [beq_iff_eq]; intro heq
              exact hx_ne (ip6Of_inj (Vector.ext fun i hi => by
                have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
                simpa [hi] using this))
          have hno_dups : (q.dups.any fun d => d.1.toList == bytes16 address) = false := by
            rw [List.any_eq_false]
            rintro ⟨a, d⟩ hd; simp only [beq_iff_eq]; intro heq
            obtain ⟨x, hx, _, hip⟩ := (inv.dups_mem a).mp ⟨d, hd⟩
            exact hnot_mem x hx (ip6Of_inj (hip.trans (Vector.ext fun i hi => by
              have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
              simpa [hi] using this)))
          have hcap_hit : c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = true := by
            rw [own_dups_count_eq inv, inv.maxAddrs6_eq, hlen_eq4]; simp
          have hinv1 : StateInv c s1 q_noop := by
            have hbase := hinv_noop
            have heq1 := hs1_eq
            have hlen_le : s1.owed_len.val ≤ 8 := Nat.le_trans hs1_olen inv.owed_len_le
            have hsame : StateInv c { s with owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len } q_noop :=
              (LinkStateFrame.inv_frame hbase [.owed, .owedStart, .owedLen] []
                (by frame_same)
                (by frame_same)
                (by
                  state_frame_rest
                  case owedStartLt =>
                    exact hs1_ost
                  case owedLenLe =>
                    exact hlen_le
                  case owedArpRel =>
                    rw [hring_eq]; exact hbase.owed_arp_rel
                  case deferredNowFresh =>
                    exact deferredNowFresh_of_sublist hbase.deferred_now_fresh rfl rfl rfl
                      (fun o ho => by
                        have ho' : o ∈ owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) := ho
                        rwa [hring_eq] at ho')
                  case owedNdRel =>
                    rw [hring_eq]; exact hbase.owed_nd_rel))
            rwa [← heq1] at hsame
          refine ⟨s1, q.nd.own, [], q_noop,
            { run := hreq_eq.trans hinst, step := ?_,
              rs_fields := Or.inl ⟨(by rw [hs1_eq]), (by rw [hs1_eq]), (by rw [hs1_eq]), (by rw [hs1_eq]),
                Or.inl (by rw [hs1_eq])⟩
              inv := hinv1
              capacity := fun cap => cap.frame (by rw [hs1_eq]) (by rw [hs1_eq]) (by rw [hs1_eq]) }⟩
          exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨hcap_hit, by simp [hno_own], by simp [hno_dups]⟩)), rfl, rfl, rfl⟩⟩
  | Withdraw address =>
    obtain ⟨s', q', withdraw_post⟩ := withdraw_spec inv address
    exact ⟨s', _root_.Link.Nd.Host.without q.nd.own (ip6Of address), [], q',
      { run := withdraw_post.run, step := withdraw_post.step, rs_fields := Or.inl withdraw_post.solicit,
        inv := withdraw_post.inv, capacity := withdraw_post.capacity }⟩

/-- What `request_spec` gives about `s'`, `own'`, `reports`, `q'`. -/
structure RequestSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.AddressRequest) (s' : ArrayLink) (own' : List _root_.Link.Nd.Host.OwnAddress) (reports : List StackBoundary.AddressReport) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.request Mem s s.now rq = ok s'
  step : _root_.Link.Calls.Step c q
      (.request s.now.val (readAddressRequest rq) own' reports) q'
  rs_fields : (RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)))
  inv : StateInv c s' q'

theorem request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports q', RequestSpecPost c s q rq s' own' reports q' := by
  obtain ⟨s', own', reports, q', request_spec_with_capacity_post⟩ := request_spec_with_capacity inv rq
  have run := request_spec_with_capacity_post.run
  have step := request_spec_with_capacity_post.step
  have solicits := request_spec_with_capacity_post.rs_fields
  have valid := request_spec_with_capacity_post.inv
  exact ⟨s', own', reports, q', { run := run, step := step, rs_fields := solicits, inv := valid }⟩

/-- The timer of a failed row ran out: its cooldown ended and the row is
removed. The model's entry was already deleted at the failure, so only the
clock reading moves (`tick`). -/
theorem neighbour_timer_failed {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = true) (hdue : n.deadline.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.neighbour_timer Mem s s.now n = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      StateInv c s' q' := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hwn : n.want_ns = .Nothing := (inv.cache_failed n hn_mem hnz hfl).2.1
  have hq_none : q.nd.cache (ip6Of n.address) = none := by
    rw [cache_of_mem inv hn_mem hnz, hfl]; rfl
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hjp : j = place.val := by
      by_contra hne
      exact inv.cache_nodup j place.val hj8 hpl hne _ _ (List.getElem?_eq_getElem hj) hn (ha ▸ hnz) hnz ha
    subst hjp
    have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
  have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of n.address := by
    intro p hp heq
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp hp)
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn' : nb.want_ns <;> simp only [readSolicit, hwn', Option.map_none, Option.map_some] at hfp
      · cases hfp
      all_goals
        cases hfp
        have ha : nb.address = n.address := ip6Of_inj heq
        rw [huniq nb hnb ha, hwn] at hwn'; cases hwn'
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, LinkEffect.no_actions_eq]
  have hqb : apply6QBase s q n.address none nd.NO_ACTIONS discovery.Confirmed.No m =
      { q.at s.now.val with nd := { q.nd with missedDeadline := m } } := by
    rw [state_at_self q s.now.val inv.clock_eq]
    dsimp only [apply6QBase]; rw [hno]
    dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    simp only [Option.map_none, Option.any_none, Bool.and_false, List.contains_nil, List.filter_nil,
      List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    have hch : ¬ (q.nd.cache (ip6Of n.address)).map (·.reach) ≠ none := by simp [hq_none]
    have hch_f : decide ((q.nd.cache (ip6Of n.address)).map (·.reach) ≠ none) = false := decide_eq_false hch
    have hcf : (fun x => if x = ip6Of n.address then none else q.nd.cache x) = q.nd.cache := by
      funext x; split_ifs with hx
      · subst hx; exact hq_none.symm
      · rfl
    have hns : q.nd.owedNs.filter (fun p => if p.1 = ip6Of n.address then false else true) = q.nd.owedNs := by
      rw [List.filter_eq_self]; intro p hp; simp [hq_not_ns p hp]
    simp only [hch_f, Bool.or_false, Bool.false_eq_true, LinkEffect.no_actions_eq, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil]
  have hstep : _root_.Link.Calls.Step c q (.tick s.now.val)
      (apply6QBase s q n.address none nd.NO_ACTIONS discovery.Confirmed.No m) := by
    rw [hqb]; exact ⟨by rw [inv.clock_eq], m, hm, rfl⟩
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, _, hinv'⟩ :=
    apply6_spec inv n.address none nd.NO_ACTIONS discovery.Confirmed.No m hm hnz hn_nm
      (fun _ h => by cases h) ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩
      (fun _ h => by cases h) (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
      (fun _ h => by cases h) (fun _ h => by cases h) false (fun _ => cacheRow_failure_due inv hn hnz (fun _ => hdue)) (by simp)
  have hruns := hruns.resolve_right Apply6Refusal.no_proposal
  have hnt : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]
    exact happly
  have serial := apply6_remove_keeps_resolution_serial inv n.address hnz m hm
    (cacheRow_failure_due inv hn hnz (fun _ => hdue)) happly
  exact ⟨s', .tick s.now.val :: es, q', hnt, runs_append (runs_single_step hstep) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩)
      (fun h => (hsil e h).1),
    by simpa only [serial] using hs'_eq, hpost.due_le, hinv'⟩

end LinkLayerNdCore
