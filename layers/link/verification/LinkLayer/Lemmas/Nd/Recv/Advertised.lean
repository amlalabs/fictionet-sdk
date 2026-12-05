import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `advertised_spec`, `redirected_spec`, `drop_router_loop_congr`, `drop_router_congr`, `router_lifetime_congr`, `lift_runs_collectRouter_ra`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

/-- What `advertised_spec` gives about `s'`, `es`, `q'`. -/
structure AdvertisedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (router : Bool) (solicited : Bool) (overrides : Bool) (target : U128) (tlla : Option (Std.Array U8 6#usize)) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.advertised Mem s s.now target (router, solicited, overrides) tlla = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

/-- An `AdvertisedCacheBranchPost` gives `AdvertisedSpecPost` once `hrun` shows
`discovery.Link.advertised` reaches the same state. -/
private theorem advertisedSpecPost_of_cache {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {b : _root_.Link.Bytes} {router solicited overrides : Bool}
    {target : U128} {tlla : Option (Std.Array U8 6#usize)} {s' : ArrayLink}
    {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (h : AdvertisedCacheBranchPost c s q b router solicited overrides target tlla s' es q')
    (hrun : discovery.Link.advertised Mem s s.now target (router, solicited, overrides) tlla = ok s') :
    AdvertisedSpecPost c s q b router solicited overrides target tlla s' es q' :=
  { run := hrun, runs := h.runs, below_eq := h.below_eq, above_nil := h.above_nil,
    up_nil := h.up_nil, down_nil := h.down_nil, time_ok := h.time_ok, clean := h.clean,
    preserved := h.preserved, inv := h.inv }

/-- Refinement of `discovery.Link.advertised` against `Step.nd (.accept (.na ...) os)`. -/
theorem advertised_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hup_len : s.owed_up_len.val ≤ 32)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.na router solicited overrides (ip6Of target)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os) :
    ∃ s' es q', AdvertisedSpecPost c s q b router solicited overrides target tlla s' es q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hcache_branch :=
    advertised_cache_branch deps inv b f ip icmp router solicited overrides target tlla os
      hcarries hrecog hident hnlb hnmc hrec htlla
  obtain ⟨idx, hidx_ok, hidx_le, hidx_ne, hidx_lt⟩ :=
    deps.own_place_spec s.nd target inv.own_len_le
  by_cases hlt : idx < s.nd.own_len
  · have hlt_val : idx.val < s.nd.own_len.val := by scalar_tac
    obtain ⟨o, ho, ho_addr⟩ := hidx_lt hlt_val
    have hidx_get : Slice.index_usize s.nd.own.to_slice idx = ok o := by
      have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, ho]
    cases host : o.state with
    | Tentative =>
      have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨s', hfd_ok, hs'_eq, hown_val, hup_len', hup_ring⟩ :=
        deps.found_duplicate_spec s idx o hidx4 ho inv.owed_up_start_lt hup_len
      obtain ⟨hends, hdis, ht_b, ht_a, ha_a, inv'⟩ :=
        found_duplicate_stateInv inv idx o o.dad hlt_val ho host hs'_eq hown_val hup_len' hup_ring hm
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).1 host
      let n' : _root_.Link.Calls.NdState :=
        { q.nd with
          own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
          owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
            [.report (.duplicate (ip6Of o.address).toList false)] }
      let q' : _root_.Link.Calls.State :=
        { q.at s.now.val with
          nd := { n' with missedDeadline := n'.missedDeadline || m }
          dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
            else q.dups ++ [(ip6Of o.address, false)] }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q' := by
        refine LinkStep.nd_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm, outcome := ⟨n', ?_, ?_, ?_⟩ }⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, _root_.Link.Nd.Host.dadOnNa]
          rw [← ho_addr]; exact hends
        · simp [n', inv.ipv6_enabled]
        · simp only [ho_addr, inv.ipv6_enabled] at ht_b ht_a ha_a ⊢
          simp [q', n', ht_b, ht_a, ha_a, hdis, ho_addr, inv.ipv6_enabled]
      refine ⟨s', [.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false], q',
        { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
          down_nil := rfl, time_ok := ?_, clean := ?_,
          preserved := by rw [hs'_eq]; exact rsFieldsPreserved_refl s, inv := inv' }⟩
      · unfold discovery.Link.advertised
        rw [hidx_ok, Std.bind_ok]
        simp only [hlt, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
        rw [hidx_get, Std.bind_ok]
        simp only [host, bind_ok_pair, ↓reduceIte]
        exact hfd_ok
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Assigned =>
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.1 host
      have hm_or : (q.nd.missedDeadline || m) = m := by
        cases hqm : q.nd.missedDeadline
        · simp
        · simp [hm_mono hqm]
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q' := by
        refine LinkStep.nd_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm, outcome := ⟨q.nd, ?_, ?_, ?_⟩ }⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte]
        · simp
        · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hta.1, hm_or]
      refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false], q',
        { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
          down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
          inv := inv.with_missedDeadline m hm_mono }⟩
      · unfold discovery.Link.advertised
        rw [hidx_ok, Std.bind_ok]
        simp only [hlt, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
        rw [hidx_get, Std.bind_ok]
        simp only [host, bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
        simp only [Std.bind_ok, ↓reduceIte]
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Duplicate =>
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.2 host
      obtain ⟨s', es, q', cache_post⟩ := hcache_branch hta.1 hta.2
      refine ⟨s', es, q', advertisedSpecPost_of_cache cache_post ?_⟩
      unfold discovery.Link.advertised
      rw [hidx_ok, Std.bind_ok]
      simp only [hlt, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
      rw [hidx_get, Std.bind_ok]
      simp only [host, bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact cache_post.run
  · have hge : idx.val = s.nd.own_len.val := by scalar_tac
    have hnone_both : q.nd.test (ip6Of target) = none ∧ q.nd.assigned (ip6Of target) = false := by
      apply (own_mem_iff_of_stateInv inv target).1.mpr
      intro i hi o ho ha
      have hne := hidx_ne i (by omega)
      rw [ho] at hne; exact absurd ha (by simpa using hne)
    obtain ⟨s', es, q', cache_post⟩ := hcache_branch hnone_both.1 hnone_both.2
    refine ⟨s', es, q', advertisedSpecPost_of_cache cache_post ?_⟩
    unfold discovery.Link.advertised
    rw [hidx_ok, Std.bind_ok]
    simp only [hlt, ↓reduceIte]
    exact cache_post.run

/-- What `redirected_spec` gives about `s'`, `es`, `q'`. -/
structure RedirectedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (target : U128) (destination : U128) (tlla : Option (Std.Array U8 6#usize)) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.redirected Mem s s.now target destination tlla = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

/-- Refinement of `discovery.Link.redirected` against `Step.nd (.accept (.redirect ...) os)`. -/
theorem redirected_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (target destination : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.redirect (ip6Of target) (ip6Of destination)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os) :
    ∃ s' es q', RedirectedSpecPost c s q b target destination tlla s' es q' := by
  obtain ⟨_, hdst_nm_b, htar_ll_or_eq, hfh⟩ := receives_accept_redirect hrec
  have hdest_some : q.nd.dest (ip6Of destination) = some ip.src := by
    unfold _root_.Link.Calls.NdState.firstHopRouter at hfh
    cases hd : q.nd.dest (ip6Of destination) with
    | none => rw [hd] at hfh; cases hfh
    | some h =>
      rw [hd] at hfh; simp only [Option.bind_some] at hfh
      split at hfh
      · exact Option.some.inj hfh ▸ rfl
      · cases hfh
  have hdst_in_dests : ∃ d ∈ s.nd.dests.val, d.destination ≠ 0#u128 ∧ d.destination = destination := by
    rw [inv.dests_eq] at hdest_some
    cases hf : s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = ip6Of destination)) with
    | none => rw [hf] at hdest_some; cases hdest_some
    | some d =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      exact ⟨d, hm, hp.1, ip6Of_inj hp.2⟩
  obtain ⟨d0, hd0_mem, hd0_nz, hd0_eq⟩ := hdst_in_dests
  have hdst_nz : destination ≠ 0#u128 := hd0_eq ▸ hd0_nz
  have hdst_nm : destination.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff destination).mp hdst_nm_b
  have htar_nz_nm : target ≠ 0#u128 ∧ target.val / 2 ^ 120 ≠ 0xff := by
    rcases htar_ll_or_eq with hll | heq
    · have hp := isLinkLocal_props hll; exact ⟨hp.1, hp.2.2⟩
    · have hteq : target = destination := ip6Of_inj heq
      subst hteq; exact ⟨hdst_nz, hdst_nm⟩
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd target
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of target) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of target))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hrl_ok, hrl_eq⟩ := redirect_learn_rfc target destination tlla before
  rw [hbefore_map, htlla] at hrl_eq
  have hafter_lb : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → target ≠ 1#u128 := by
    intro en ha hact h1; subst h1
    have hbefore_nonact : ∀ en0, q.nd.cache (ip6Of 1#u128) = some en0 →
        en0.reach = .reachable ∨ en0.reach = .stale := by
      intro en0 hc1
      rw [inv.cache_eq] at hc1
      cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 1#u128)) with
      | none => rw [hf] at hc1; cases hc1
      | some nb =>
        rw [hf] at hc1; simp only [Option.bind_some] at hc1
        split at hc1
        · cases hc1
        simp only [Option.some.injEq] at hc1
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
        have hnb1 : nb.address = 1#u128 := ip6Of_inj hpred.2
        have hcf := inv.cache_fields nb hmem hpred.1
        rw [← hc1]
        cases hr : nb.entry.reach with
        | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
        | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
        | Incomplete => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inl hr))
        | Delay => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inr (Or.inl hr)))
        | Probe => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inr (Or.inr hr)))
    rw [ha] at hrl_eq
    have hre_not : (readEntry en).reach = .reachable ∨ (readEntry en).reach = .stale := by
      cases hc1 : q.nd.cache (ip6Of 1#u128) with
      | none =>
        rw [hc1] at hrl_eq; unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
        cases ht : _root_.Link.Calls.tlla os <;> simp [ht] at hrl_eq
        rw [hrl_eq]; exact Or.inr rfl
      | some en0 =>
        have hrs := hbefore_nonact en0 hc1
        rw [hc1] at hrl_eq; unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
        cases ht : _root_.Link.Calls.tlla os <;> simp [ht] at hrl_eq
        · rw [hrl_eq]; exact hrs
        · split at hrl_eq
          · rw [Option.some.inj hrl_eq]; exact hrs
          · rw [Option.some.inj hrl_eq]; exact Or.inr rfl
    simp only [readEntry, readReach] at hre_not
    rcases hact with h | h | h <;> rw [h] at hre_not <;> simp at hre_not
  have inv_m : StateInv c s { q with nd := { q.nd with missedDeadline := m } } :=
    inv.with_missedDeadline m hm_mono
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = target ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rw [ha, Option.map_some, ← hbefore_map] at hrl_eq
    unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
    cases ht : _root_.Link.Calls.tlla os with
    | none =>
      rw [ht] at hrl_eq
      cases hb : before with
      | none => rw [hb] at hrl_eq; cases hrl_eq
      | some en0 =>
        rw [hb] at hrl_eq; simp only [Option.map_some, Option.some.injEq] at hrl_eq
        exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach hrl_eq)).symm⟩)
    | some mac =>
      rw [ht] at hrl_eq
      cases hb : before with
      | none =>
        rw [hb] at hrl_eq; simp only [Option.map_none, Option.map_some, Option.some.injEq] at hrl_eq
        exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach hrl_eq))
      | some en0 =>
        rw [hb] at hrl_eq; simp only [Option.map_some] at hrl_eq
        split at hrl_eq
        · exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hrl_eq))).symm⟩)
        · exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hrl_eq)))
  obtain ⟨s1, es2, q1, happ_ok, hs1_eq, hs1_noact, hrun2, hkind2, inv1⟩ :=
    deps.apply6_spec inv_m (fun h => hm.mpr (Or.inr h)) target after nd.NO_ACTIONS .No
      (fun _ => htar_nz_nm) hafter_lb (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) hafter_existing
      (fun _ _ _ => rfl)
  obtain ⟨hs1_routers, hs1_dests, -, -, -, -, -⟩ := hs1_noact rfl
  let dest_new := q.nd.dest.redirect (ip6Of destination) (ip6Of target)
  have hq1_dest_eq : q1.nd.dest = q.nd.dest := by
    have hq_app_dest : ({ q with nd := { q.nd with missedDeadline := m } }).nd.dest = q.nd.dest := rfl
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of target) act)) →
        qb.nd.dest = qa.nd.dest := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; rfl
      | snoc _ hst ih =>
        have hprev := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hprev
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hprev
    have h := haux hrun2 hkind2
    simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using h
  obtain ⟨nd', at2, hset_ok, hat2, hnd'_eq, hnext', hdests', hother, hcase⟩ :=
    deps.set_dest_pure s1.nd destination target inv1.dest_next_lt hdst_nz inv1.dests_nodup
  let s' : ArrayLink := { s1 with nd := nd' }
  let q_nd : _root_.Link.Calls.State :=
    { q with nd :=
        { (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
            (after.map readEntry) false) with dest := dest_new } }
  let q' : _root_.Link.Calls.State := { q1 with nd := { q1.nd with dest := dest_new } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.redirect (ip6Of target) (ip6Of destination)) os) false) q_nd := by
    have hm_or : (q.nd.missedDeadline || m) = m := by
      cases hqm : q.nd.missedDeadline
      · simp
      · simp [hm_mono hqm]
    refine LinkStep.nd_iff.mpr ⟨m,
      { clock_le := by rw [inv.clock_eq]
        ethernet := inv.bareIp_false
        carries := hcarries
        recognized := hrecog
        receives := ?_
        missed := hm
        outcome := ⟨{ (q.nd.setObservedEntry s.now.val (ip6Of target)
            (_root_.Link.Nd.Host.redirectLearn (ip6Of target) (ip6Of destination) (_root_.Link.Calls.tlla os)
              (q.nd.cache (ip6Of target))) false) with dest := dest_new }, rfl, by simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_⟩ }⟩
    · simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
    · rw [hqat]
      simp only [q_nd, hrl_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or]
  have hrun2_lift : Machines.Rfc.Runs (fun x => x = q_nd) (_root_.Link.Calls.Step c) es2 q' := by
    have hq_app_eq :
        { q with nd :=
            ((({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
              (after.map readEntry) false).act (ip6Of target) []) } =
        { q with nd :=
            (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
              (after.map readEntry) false) } := by
      simp [_root_.Link.Calls.NdState.act]
    have hrun2' : Machines.Rfc.Runs
        (fun x => x = { q with nd :=
          (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
            (after.map readEntry) false) })
        (_root_.Link.Calls.Step c) es2 q1 := by
      simpa [hq_app_eq] using hrun2
    exact lift_runs_dest dest_new hrun2' (fun e he => by
      rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨ip6Of target, act, rfl⟩)
  -- Prove `StateInv c s' q'` from `inv1` + `set_dest_pure` (in-place update, no eviction)
  have hat2_dest : s1.nd.dests.val[at2.val]? = some d0 := by
    have hd0_in_s1 : d0 ∈ s1.nd.dests.val := by rw [hs1_dests]; exact hd0_mem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hd0_in_s1
    have hj8 : j < 8 := by rw [s1.nd.dests.property] at hj; exact hj
    have hja : j = at2.val := by
      by_contra hne
      exact hother j hj8 hne d0 (hjeq ▸ List.getElem?_eq_getElem hj) hd0_eq
    subst hja; exact hjeq ▸ List.getElem?_eq_getElem hj
  have hlen8 : s1.nd.dests.val.length = 8 := s1.nd.dests.property
  have inv' : StateInv c s' q' := by
    have hnd_f : LinkLayerNdCore.DestUpdateFields s1.nd nd' := by
      rw [hnd'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine
      { medium := inv1.medium
        bareIp_false := inv1.bareIp_false
        maxAddrs4_eq := inv1.maxAddrs4_eq
        maxAddrs6_eq := inv1.maxAddrs6_eq
        maxOwedUp_eq := inv1.maxOwedUp_eq
        maxResolutionOwedUp_eq := inv1.maxResolutionOwedUp_eq
        supportsLifetimes_eq := inv1.supportsLifetimes_eq
        station_hrd := inv1.station_hrd
        station_hw := inv1.station_hw
        station_mac := inv1.station_mac
        station_active := inv1.station_active
        station_promisc := inv1.station_promisc
        station_timeout := inv1.station_timeout
        keep_ms_eq := inv1.keep_ms_eq
        transmits_eq := by simp only [s']; rw [hnd_f.dad_transmits]; exact inv1.transmits_eq
        dad_one := by simp only [s']; rw [hnd_f.dad_transmits]; exact inv1.dad_one
        loopback_c := inv1.loopback_c
        loopback_s := by simp only [s']; rw [hnd_f.loopback]; exact inv1.loopback_s
        timerSlack_eq := inv1.timerSlack_eq
        clock_eq := inv1.clock_eq
        addrs4_len := inv1.addrs4_len
        addrs4_nodup := inv1.addrs4_nodup
        addrs4_eq := inv1.addrs4_eq
        nb_nodup := inv1.nb_nodup
        nb_resolved_in_table := inv1.nb_resolved_in_table
        table_in_nb := inv1.table_in_nb
        table_pro := inv1.table_pro
        table_nodup := inv1.table_nodup
        asked_bound := inv1.asked_bound
        asked_spacing := inv1.asked_spacing
        nb_asked_le := inv1.nb_asked_le
        unheld_le := inv1.unheld_le
        arp_due_bound := inv1.arp_due_bound
        nb_want_unicast := inv1.nb_want_unicast
        station_broadcasts := inv1.station_broadcasts
        nb_arp_unresolved_wanted := inv1.nb_arp_unresolved_wanted
        nb_arp_attempts := inv1.nb_arp_attempts
        nb_arp_waiting := inv1.nb_arp_waiting
        nb_arp_cooldown := inv1.nb_arp_cooldown
        owed_start_lt := inv1.owed_start_lt
        owed_len_le := inv1.owed_len_le
        owed_arp_rel := inv1.owed_arp_rel
        owed_nd_rel := inv1.owed_nd_rel
        owed_up_start_lt := inv1.owed_up_start_lt
        owed_up_len_le := inv1.owed_up_len_le
        owed_up_eq := inv1.owed_up_eq
        ipv6_enabled := inv1.ipv6_enabled
        own_len_le := by simp only [s']; rw [hnd_f.own_len]; exact inv1.own_len_le
        own_nonzero := by simp only [s']; rw [hnd_f.own, hnd_f.own_len]; exact inv1.own_nonzero
        own_nodup := by simp only [s']; rw [hnd_f.own, hnd_f.own_len]; exact inv1.own_nodup
        own_eq := by simp only [s']; rw [hnd_f.own, hnd_f.own_len]; exact inv1.own_eq
        dups_mem := by simp only [s']; rw [hnd_f.own, hnd_f.own_len]; exact inv1.dups_mem
        dups_false := inv1.dups_false
        own_dad_inv := by simp only [s']; rw [hnd_f.own, hnd_f.own_len, hnd_f.retrans_ms]; exact inv1.own_dad_inv
        own_refused_inv := by simp only [s']; (try rw [hnd_f.own]); (try rw [hnd_f.own_len]); (try rw [hnd_f.retrans_ms]); exact inv1.own_refused_inv
        active_count_lt := by simp only [s']; rw [hnd_f.cache]; exact inv1.active_count_lt
        cache_nodup := by simp only [s']; rw [hnd_f.cache]; exact inv1.cache_nodup
        cache_nonmcast := by simp only [s']; rw [hnd_f.cache]; exact inv1.cache_nonmcast
        cache_failed := by simp only [s']; rw [hnd_f.cache]; exact inv1.cache_failed
        nd_cooldown := by simp only [s']; rw [hnd_f.cache]; exact inv1.nd_cooldown
        cache_eq := by simp only [s']; rw [hnd_f.cache]; exact inv1.cache_eq
        cache_fields := by
          simp only [s']; rw [hnd_f.cache]
          intro nb hnb hnz
          have hcf := inv1.cache_fields nb hnb hnz
          have hdl : cacheDeadline nd' nb = cacheDeadline s1.nd nb := by
            simp [cacheDeadline, hnd_f.reachable_ms, hnd_f.retrans_ms]
          rw [hdl]; exact hcf
        owedNs_perm := by simp only [s']; rw [hnd_f.cache]; exact inv1.owedNs_perm
        nsTimes_bound := by simp only [s']; rw [hnd_f.cache, hnd_f.ns_unheld]; exact inv1.nsTimes_bound
        ns_unheld_le := by simp only [s']; rw [hnd_f.ns_unheld]; exact inv1.ns_unheld_le
        cache_spaced_le_since := by simp only [s']; rw [hnd_f.cache]; exact inv1.cache_spaced_le_since
        retransChangedAt_le := inv1.retransChangedAt_le
        routers_nodup := by simp only [s']; rw [hnd_f.routers]; exact inv1.routers_nodup
        routers_eq := by simp only [s']; rw [hnd_f.routers]; exact inv1.routers_eq
        routers_fields := by simp only [s']; rw [hnd_f.routers]; exact inv1.routers_fields
        dests_nodup := by
          intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
          simp only [s'] at hd1 hd2; rw [hdests'] at hd1 hd2
          by_cases hi2 : i = at2.val
          · subst hi2
            rw [List.getElem?_set_self (by omega)] at hd1; cases hd1
            rw [List.getElem?_set_ne hij] at hd2
            exact Ne.symm (hother j hj (Ne.symm hij) d2 hd2)
          · by_cases hj2 : j = at2.val
            · subst hj2
              rw [List.getElem?_set_self (by omega)] at hd2; cases hd2
              rw [List.getElem?_set_ne (Ne.symm hij)] at hd1
              exact hother i hi hi2 d1 hd1
            · rw [List.getElem?_set_ne (Ne.symm hi2)] at hd1
              rw [List.getElem?_set_ne (Ne.symm hj2)] at hd2
              exact inv1.dests_nodup i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        dests_nonmcast := by
          intro d hd hnz
          simp only [s'] at hd; rw [hdests'] at hd
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hd
          have hj8 : j < 8 := by rw [List.length_set, hlen8] at hj; exact hj
          by_cases hj2 : j = at2.val
          · subst hj2
            rw [List.getElem_set_self] at hjeq; subst hjeq
            exact ⟨hdst_nm, htar_nz_nm.1, htar_nz_nm.2⟩
          · rw [List.getElem_set_ne (Ne.symm hj2)] at hjeq; subst hjeq
            exact inv1.dests_nonmcast _ (List.getElem_mem (by omega)) hnz
        dest_next_lt := hnext'
        dests_eq := by
          intro a
          simp only [q', s', dest_new, _root_.Link.Nd.Host.DestinationCache.redirect]
          rw [hdests']
          by_cases ha : a = ip6Of destination
          · subst ha
            simp only [↓reduceIte]
            have hf : (s1.nd.dests.val.set at2.val { destination := destination, hop := target }).find?
                (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = ip6Of destination)) =
                some { destination := destination, hop := target } := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by simp [hdst_nz], at2.val, by rw [List.length_set, hlen8]; exact hat2,
                by rw [List.getElem_set_self], ?_⟩
              intro j hj
              have hj8 : j < 8 := by omega
              rw [List.getElem_set_ne (by omega)]
              rw [Bool.not_eq_true']
              by_contra h
              simp only [Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
              exact hother j hj8 (by omega) _ (List.getElem?_eq_getElem (by omega)) (ip6Of_inj h.2)
            rw [hf]; rfl
          · simp only [ha, ↓reduceIte]
            rw [← hq1_dest_eq, inv1.dests_eq a]
            have hpred : ∀ (l : List nd.Dest6) (k : Nat),
                l[at2.val]? = some d0 →
                (l.set at2.val { destination := destination, hop := target }).find?
                  (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) =
                l.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) := by
              intro l _ hget
              have hne_d0 : (d0.destination != 0#u128 && decide (ip6Of d0.destination = a)) = false := by
                simp [hd0_eq, Ne.symm ha]
              have hne_new : (destination != 0#u128 && decide (ip6Of destination = a)) = false := by
                simp [Ne.symm ha]
              have haux : ∀ (xs : List nd.Dest6) (idx : Nat), xs[idx]? = some d0 →
                  (xs.set idx { destination := destination, hop := target }).find?
                    (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) =
                  xs.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) := by
                intro xs
                induction xs with
                | nil => intro idx h; simp at h
                | cons y ys ihy =>
                  intro idx h
                  cases idx with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
                    simp [List.set_cons_zero, hne_d0, hne_new]
                  | succ k =>
                    simp only [List.getElem?_cons_succ] at h
                    simp only [List.set_cons_succ, List.find?_cons]
                    split <;> [rfl; exact ihy k h]
              exact haux l at2.val hget
            rw [hpred s1.nd.dests.val 0 hat2_dest]
        vars_eq := by
          simp only [s']
          rw [hnd_f.base_reachable_ms, hnd_f.reachable_ms, hnd_f.retrans_ms,
            hnd_f.cur_hop_limit, hnd_f.link_mtu]
          exact inv1.vars_eq
        mtu_bounds := by simp only [s']; rw [hnd_f.link_mtu]; exact inv1.mtu_bounds
        retrans_bounds := by simp only [s']; rw [hnd_f.retrans_ms]; exact inv1.retrans_bounds
        reachable_bounds := by
          simp only [s']; rw [hnd_f.base_reachable_ms, hnd_f.reachable_ms]; exact inv1.reachable_bounds
        enabled_eq := by
          simp only [s']; rw [hnd_f.enabled, hnd_f.enabled_at]
          exact inv1.enabled_eq
        enabled_inv := by
          simp only [s']
          rw [hnd_f.solicitations, hnd_f.enabled,
            hnd_f.enabled_at, hnd_f.rs_delay]
          exact inv1.enabled_inv
        rs_len := by simp only [s']; rw [hnd_f.solicitations]; exact inv1.rs_len
        rs_last := by
          simp only [s']; rw [hnd_f.solicitations, hnd_f.last_rs]
          exact inv1.rs_last
        rs_solicit_at := by
          simp only [s']; rw [hnd_f.solicit_at, hnd_f.enabled,
            hnd_f.enabled_at, hnd_f.rs_delay]
          exact inv1.rs_solicit_at
        due_bound := by
          simp only [dueBound, s']
          rw [hnd_f.own, hnd_f.own_len, hnd_f.cache, hnd_f.routers, hnd_f.retrans_ms,
            hnd_f.solicit_at]
          exact inv1.due_bound }
  have hsil2 : ∀ e ∈ es2, SilentAt c s.now.val e := by
    intro e he
    rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (.redirect (ip6Of target) (ip6Of destination)) os) false
  refine ⟨s', [ev_nd] ++ es2, q',
    { run := ?_, runs := runs_append (runs_single hstep_nd) hrun2_lift,
      below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
      above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
      up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl,
      down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl,
      time_ok := ?_, clean := ?_, preserved := ?_, inv := inv' }⟩
  · unfold discovery.Link.redirected
    rw [hbefore_ok, Std.bind_ok, hrl_ok, Std.bind_ok, happ_ok, Std.bind_ok, hset_ok, Std.bind_ok]
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil2 e h2).time_eq
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases hkind2 e h2 with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl
  · exact {
      solicitations := by dsimp only [s']; rw [hnd'_eq]; dsimp only; rw [hs1_eq]
      enabled_at := by dsimp only [s']; rw [hnd'_eq]; dsimp only; rw [hs1_eq]
      rs_delay := by dsimp only [s']; rw [hnd'_eq]; dsimp only; rw [hs1_eq]
      last_rs := by dsimp only [s']; rw [hnd'_eq]; dsimp only; rw [hs1_eq]
      solicit_at := Or.inl (by dsimp only [s']; rw [hnd'_eq]; dsimp only; rw [hs1_eq]) }

/-! ## Section 4: `router_advertised_spec` -/

theorem drop_router_loop_congr (router : U128) :
    ∀ (rem : Nat) (k : Usize) (n1 n2 : ArrayNd),
      8 - k.val = rem → k.val ≤ 8 → n1.dests = n2.dests →
      ∀ n1', nd.Nd.drop_router_loop n1 router k = ok n1' →
        nd.Nd.drop_router_loop n2 router k = ok { n2 with dests := n1'.dests } ∧
        n1' = { n1 with dests := n1'.dests } := by
  intro rem
  induction rem with
  | zero =>
    intro k n1 n2 hrem hk hdeq n1' hok
    have hk8 : k = nd.DESTS6 := UScalar.eq_of_val_eq (by
      have : (nd.DESTS6 : Usize).val = 8 := by simp [nd.DESTS6]
      omega)
    rw [nd.Nd.drop_router_loop] at hok ⊢
    rw [hk8] at hok ⊢
    simp only [lt_irrefl, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  | succ rem ih =>
    intro k n1 n2 hrem hk hdeq n1' hok
    have hklt : k < nd.DESTS6 := by
      have : (nd.DESTS6 : Usize).val = 8 := by simp [nd.DESTS6]
      scalar_tac
    have hidx : ∃ d, Array.index_usize n1.dests k = ok d := by
      have hlen : n1.dests.val.length = 8 := n1.dests.property
      have hk8 : k.val < 8 := by omega
      refine ⟨n1.dests.val[k.val]'(by omega), ?_⟩
      simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega : k.val < n1.dests.val.length)]
    obtain ⟨d, hd⟩ := hidx
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    rw [nd.Nd.drop_router_loop] at hok ⊢
    simp only [hklt, ↓reduceIte] at hok ⊢
    rw [← hdeq]
    rw [hd, Std.bind_ok] at hok ⊢
    by_cases hhit : d.hop = router
    · simp only [hhit, ↓reduceIte] at hok ⊢
      obtain ⟨d', hd', _⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n1.dests k nd.NO_DEST6 (by simp; omega))
      rw [hd', Std.bind_ok, hk1, Std.bind_ok] at hok ⊢
      obtain ⟨h2, h1⟩ := ih k1 { n1 with dests := d' } { n2 with dests := d' }
        (by omega) (by omega) rfl n1' hok
      refine ⟨h2, ?_⟩
      rw [h1]
    · simp only [hhit, ↓reduceIte] at hok ⊢
      rw [hk1, Std.bind_ok] at hok ⊢
      exact ih k1 n1 n2 (by omega) (by omega) hdeq n1' hok

theorem drop_router_congr (n1 n2 : ArrayNd) (router : U128) (hdeq : n1.dests = n2.dests)
    {n1' : ArrayNd} (hok : nd.Nd.drop_router Mem n1 router = ok n1') :
    nd.Nd.drop_router Mem n2 router = ok { n2 with dests := n1'.dests } ∧
    n1' = { n1 with dests := n1'.dests } := by
  unfold nd.Nd.drop_router at hok ⊢
  by_cases h0 : router = 0#u128
  · simp only [h0, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  · simp only [h0, ↓reduceIte] at hok ⊢
    exact drop_router_loop_congr router 8 0#usize n1 n2 rfl (by decide) hdeq n1' hok

theorem router_lifetime_congr (s1 s2 : ArrayLink) (now : U64) (router : U128) (seconds : U16)
    (hr : s1.nd.routers = s2.nd.routers) (hd : s1.nd.dests = s2.nd.dests)
    (hg : s1.nd.generation = s2.nd.generation) (hdue : s1.due = s2.due)
    {s1' : ArrayLink}
    (hok : discovery.Link.router_lifetime Mem s1 now router seconds = ok s1')
    (heq1 : s1' = { s1 with
      nd := { s1.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
      due := s1'.due }) :
    discovery.Link.router_lifetime Mem s2 now router seconds =
      ok { s2 with
        nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
        due := s1'.due } := by
  have hplace : ∀ x, discovery.Link.router_place Mem s2 x = discovery.Link.router_place Mem s1 x := by
    intro x
    unfold discovery.Link.router_place
    simp only [mem_routers_ref, array_as_ref_eq, hr]
  have hlen : nd.Nd.routers_len Mem s2.nd = nd.Nd.routers_len Mem s1.nd := by
    unfold nd.Nd.routers_len
    simp only [mem_routers_ref, array_as_ref_eq, hr]
  have hvic : discovery.Link.router_victim Mem s2 = discovery.Link.router_victim Mem s1 := by
    unfold discovery.Link.router_victim
    simp only [hplace, hlen, mem_routers_ref, array_as_ref_eq, hr]
  unfold discovery.Link.router_lifetime at hok ⊢
  rw [hplace]
  obtain ⟨at0, hp, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
  rw [hp, Std.bind_ok]
  by_cases hsec : seconds = 0#u16
  · simp only [hsec, ↓reduceIte] at hok ⊢
    rw [hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    by_cases hlt : at0 < rl
    · simp only [hlt, ↓reduceIte, mem_routers_mut, array_as_mut_eq, bind_ok_pair] at hok ⊢
      rw [← hr]
      obtain ⟨sl1, hu, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      rw [hu, Std.bind_ok]
      obtain ⟨n1', hdr, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr
        { s1.nd with routers := arrayMutBack s1.nd.routers sl1 }
        { s2.nd with routers := arrayMutBack s1.nd.routers sl1 } router hd hdr
      rw [hdr2, Std.bind_ok]
      simp only [lift, Std.bind_ok, ok.injEq] at hok ⊢
      rw [← hok]
      have hgen_eq : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
      have hrou_eq : n1'.routers = arrayMutBack s1.nd.routers sl1 := by rw [hn1'_eq]
      simp [hgen_eq, hrou_eq, hdue]
    · simp only [hlt, ↓reduceIte, ok.injEq] at hok ⊢
      subst hok; cases s2; simp [hr, hd, hg, hdue]
  · simp only [hsec, ↓reduceIte, lift, Std.bind_ok] at hok ⊢
    obtain ⟨lms, hm, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hm, Std.bind_ok]
    obtain ⟨unt, ha, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [ha, Std.bind_ok, hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    have hstep_tail : ∀ (n1' n2' : ArrayNd) (at1 : Usize),
        n1'.routers = n2'.routers → n1'.dests = n2'.dests → n1'.generation = n2'.generation →
        n2' = { s2.nd with routers := n2'.routers, dests := n2'.dests, generation := n2'.generation } →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n1'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s1 with nd := { n1' with routers := t } } unt) = ok s1' →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n2'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s2 with nd := { n2' with routers := t } } unt) =
        ok { s2 with nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }, due := s1'.due } := by
      intro n1' n2' at1 hr' hd' hg' hn2' htail
      simp only [mem_routers_mut, array_as_mut_eq, bind_ok_pair] at htail ⊢
      rw [← hr']
      obtain ⟨sl1, hu, htail⟩ := LinkLayerReceive.bind_eq_ok_iff htail
      rw [hu, Std.bind_ok]
      unfold fictionet_layer_link.Link.schedule at htail ⊢
      simp only [← hdue] at htail ⊢
      by_cases hlt_d : unt < s1.due
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg']
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg', hdue]
    by_cases heq_at : at0 = rl
    · simp only [heq_at, ↓reduceIte, hvic] at hok ⊢
      obtain ⟨⟨n_res, at_res⟩, hbranch, htail⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      obtain ⟨at2, hv, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
      rw [hv, Std.bind_ok]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hbranch ⊢
      rw [← hr]
      obtain ⟨r, hi, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
      rw [hi, Std.bind_ok]
      by_cases hrz : r.address != 0#u128
      · simp only [hrz, ↓reduceIte] at hbranch ⊢
        obtain ⟨n1', hdr, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
        obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr s1.nd s2.nd r.address hd hdr
        rw [hdr2, Std.bind_ok]
        simp only [lift, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hbranch
        rcases hbranch with ⟨rfl, rfl⟩
        simp only [lift, Std.bind_ok]
        have hr1 : n1'.routers = s2.nd.routers := by rw [hn1'_eq]; exact hr
        have hg1 : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
        exact hstep_tail { n1' with generation := core.num.U64.wrapping_add n1'.generation 1#u64 }
          { s2.nd with dests := n1'.dests, generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
          at2 hr1 rfl (by simp [hg1]) rfl htail
      · simp only [hrz, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hbranch
        rcases hbranch with ⟨rfl, rfl⟩
        simp only [hrz, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok]
        exact hstep_tail { s1.nd with generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 }
          { s2.nd with generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
          at2 hr hd (by simp [hg]) rfl htail
    · simp only [heq_at, ↓reduceIte, Std.bind_ok] at hok ⊢
      exact hstep_tail s1.nd s2.nd at0 hr hd hg rfl hok

theorem lift_runs_collectRouter_ra {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : q₁.nd.Overdue c t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, ∃ a, e = .collectRouter t a) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
  have haux :
      ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
        (q₂.nd.Overdue c t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
        Machines.Rfc.Runs
          (fun x => x = { q₁ with nd := { q₁.nd with
            vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
          (_root_.Link.Calls.Step c) es
          { q₂ with nd := { q₂.nd with
            vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
    induction hrun with
    | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
    | snoc hpre hstep ih =>
      have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
      obtain ⟨a, rfl⟩ := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
      replace hstep := LinkStep.collectRouter_iff.mp hstep
      obtain ⟨m, hstep⟩ := hstep
      have hclk := hstep.clock_le
      have htwo := hstep.others_live
      have hmiss := hstep.missed
      have hq' := hstep.next
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 (LinkStep.collectRouter_iff.mpr ⟨m2, { clock_le := hclk, others_live := htwo, missed := hm2, next := ?_ }⟩)⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        refine hmiss.mpr (Or.inr ?_)
        rcases hovn with ⟨hen, h1 | h2 | h3 | h4 | ⟨b, dd, hb, hlt⟩⟩
        · exact ⟨hen, Or.inl h1⟩
        · exact ⟨hen, Or.inr (Or.inl h2)⟩
        · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
        · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
        · simp only at hb; split at hb
          · cases hb
          · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr ⟨b, dd, hb, hlt⟩)))⟩
      · subst hq'; rfl
  obtain ⟨m2, hm2, -, hrun2⟩ := haux
  exact ⟨m2, hm2, hrun2⟩

theorem foldl_mtu_range (ms : List Nat) (cur : Nat) (hcur : cur = 0 ∨ (1280 ≤ cur ∧ cur ≤ 1500)) :
    let res := ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) cur
    res = 0 ∨ (1280 ≤ res ∧ res ≤ 1500) := by
  induction ms generalizing cur with
  | nil => exact hcur
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i h; exact ih x (Or.inr h)
    · exact ih cur hcur

/-- The interface's addresses after their deadlines were recomputed for the
`RetransTimer` `r` (`refresh_deadlines`, or none changed): the address
fields of `StateInv` hold of the new state, whose reading keeps the tests'
start times, solicitation times and refusals. -/
theorem own_inv_after_refresh {c : _root_.Link.Calls.Config} {s1 sf : ArrayLink}
    {q1 qf : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1) (r : U64)
    (hlen : sf.nd.own_len = s1.nd.own_len) (hnow : sf.now = s1.now) (hrn : sf.nd.retrans_ms = r)
    (hstarted : qf.nd.started = q1.nd.started) (hdt : qf.nd.dadTimes = q1.nd.dadTimes)
    (hdr : qf.nd.dadRefused = q1.nd.dadRefused)
    (hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
      ∃ o, s1.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
        (j < s1.nd.own_len.val ∧ o.state = .Tentative → o'.deadline.val = dadDeadlineVal o r) ∧
        (¬ (j < s1.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) :
    (∀ i < sf.nd.own_len.val, ∀ o, sf.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val ≤ 1 ∧
      o.dad.received = 0#u32 ∧
      qf.nd.started (ip6Of o.address) ≤ sf.now.val ∧
      (o.dad.sent.val = 0 → qf.nd.dadTimes (ip6Of o.address) = [] ∧
        o.deadline.val = activeAt (max (qf.nd.started (ip6Of o.address))
          (ownRetryAt o sf.nd.retrans_ms))) ∧
      (o.dad.sent.val = 1 →
        qf.nd.dadTimes (ip6Of o.address) = [o.last.val] ∧
        o.last.val ≤ sf.now.val ∧
        o.deadline.val = activeAt (o.last.val + sf.nd.retrans_ms.val))) ∧
    (∀ i < sf.nd.own_len.val, ∀ o, sf.nd.own.val[i]? = some o → o.state = .Tentative →
      qf.nd.dadRefused (ip6Of o.address) =
        (match o.refused with | .Never => none | .At t => some t.val) ∧
      (∀ t : U64, o.refused = .At t →
        o.dad.sent.val = 0 ∧ qf.nd.started (ip6Of o.address) ≤ t.val ∧ t.val ≤ sf.now.val)) := by
  rw [hstarted, hdt, hdr, hnow, hlen, hrn]
  constructor
  · intro i hi o' ho' htent'
    have hi4 : i < 4 := by have := inv1.own_len_le; omega
    obtain ⟨o, ho, heq, hdl1, -⟩ := hown_get i hi4 o' ho'
    have htent : o.state = .Tentative := by rw [heq] at htent'; exact htent'
    have hdi := inv1.own_dad_inv i hi o ho htent
    have hri := inv1.own_refused_inv i hi o ho htent
    have hdl := hdl1 ⟨hi, htent⟩
    have haddr : o'.address = o.address := by rw [heq]
    have hsent' : o'.dad = o.dad := by rw [heq]
    have hlast' : o'.last = o.last := by rw [heq]
    have href' : o'.refused = o.refused := by rw [heq]
    rw [haddr, hsent', hlast']
    refine ⟨hdi.1, hdi.2.1, hdi.2.2.1, ?_, ?_⟩
    · intro hs0
      refine ⟨(hdi.2.2.2.1 hs0).1, ?_⟩
      rw [hdl]
      unfold dadDeadlineVal ownRetryAt
      rw [href']
      cases href : o.refused with
      | At t =>
        obtain ⟨-, hst, -⟩ := hri.2 t href
        rw [Nat.max_eq_right (show q1.nd.started (ip6Of o.address) ≤ t.val + r.val by omega)]
      | Never =>
        simp only [hs0, ↓reduceIte]
        have h2 := (hdi.2.2.2.1 hs0).2
        unfold ownRetryAt at h2
        rw [href] at h2
        exact h2
    · intro hs1
      have h1 := hdi.2.2.2.2 hs1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have hnv : o.refused = .Never := by
        cases href : o.refused with
        | Never => rfl
        | At t => have := (hri.2 t href).1; omega
      rw [hdl]
      unfold dadDeadlineVal
      simp only [hnv, hs1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  · intro i hi o' ho' htent'
    have hi4 : i < 4 := by have := inv1.own_len_le; omega
    obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
    have htent : o.state = .Tentative := by rw [heq] at htent'; exact htent'
    have hri := inv1.own_refused_inv i hi o ho htent
    have haddr : o'.address = o.address := by rw [heq]
    have hsent' : o'.dad = o.dad := by rw [heq]
    have href' : o'.refused = o.refused := by rw [heq]
    rw [haddr, href', hsent']
    exact hri

structure RouterRefreshFields (sf s1_rl s2 s4 : ArrayLink)
    (base_new reach_new retrans_new : U64) (hop_new : U8) (mtu_new : U32) : Prop where
  medium : sf.medium = s1_rl.medium
  address : sf.address = s1_rl.address
  addresses : sf.addresses = s1_rl.addresses
  addresses_len : sf.addresses_len = s1_rl.addresses_len
  neighbours : sf.neighbours = s1_rl.neighbours
  keep_ms : sf.keep_ms = s1_rl.keep_ms
  owed : sf.owed = s1_rl.owed
  owed_start : sf.owed_start = s1_rl.owed_start
  owed_len : sf.owed_len = s1_rl.owed_len
  owed_up_start : sf.owed_up_start = s1_rl.owed_up_start
  owed_up : sf.owed_up = s2.owed_up
  owed_up_len : sf.owed_up_len = s2.owed_up_len
  now : sf.now = s1_rl.now
  unheld_since : sf.unheld_since = s1_rl.unheld_since
  arp_due : sf.arp_due = s1_rl.arp_due
  nd_own_len : sf.nd.own_len = s1_rl.nd.own_len
  nd_routers : sf.nd.routers = s1_rl.nd.routers
  nd_base_reachable_ms : sf.nd.base_reachable_ms = base_new
  nd_reachable_ms : sf.nd.reachable_ms = reach_new
  nd_retrans_ms : sf.nd.retrans_ms = retrans_new
  nd_cur_hop_limit : sf.nd.cur_hop_limit = hop_new
  nd_link_mtu : sf.nd.link_mtu = mtu_new
  nd_dad_transmits : sf.nd.dad_transmits = s1_rl.nd.dad_transmits
  nd_loopback : sf.nd.loopback = s1_rl.nd.loopback
  nd_solicitations : sf.nd.solicitations = s1_rl.nd.solicitations
  nd_solicit_at : sf.nd.solicit_at = s4.nd.solicit_at
  nd_dests : sf.nd.dests = s1_rl.nd.dests
  nd_enabled : sf.nd.enabled = s1_rl.nd.enabled
  nd_enabled_at : sf.nd.enabled_at = s1_rl.nd.enabled_at
  nd_rs_delay : sf.nd.rs_delay = s1_rl.nd.rs_delay
  nd_last_rs : sf.nd.last_rs = s1_rl.nd.last_rs
  nd_ns_unheld : sf.nd.ns_unheld = s1_rl.nd.ns_unheld
  nd_dest_next : sf.nd.dest_next = s1_rl.nd.dest_next

end LinkLayerNdRecv
