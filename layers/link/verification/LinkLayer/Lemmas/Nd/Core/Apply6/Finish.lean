import LinkLayer.Lemmas.Nd.Core.Apply6.SomeFresh

/-! # Neighbor Discovery `apply6` finishing tail -/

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

theorem apply6_finish {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hpre : Apply6Pre c s q address en actions confirmed m observed h12) :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' ∧
      s' = { s with
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address (some en) actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, Apply6SilentEvent c s q address e) ∧
      ((en.reach = .Incomplete → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
        (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true)) ∧
       (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a)) ∧
      StateInv c s' q' := by
    intro q_base
    obtain ⟨s1, s2, hs1_eq, hs2_eq, _, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
      at0, _, _, _, _, _, _, _, _, hqb_places⟩ := h12
    obtain ⟨at1, s3, place, serial, es_col, q_col, hpre_run, hat1_lt8, hs3_eq, hs3_ulen, hs3_up_le,
      hs3_up_step, hs3_upeq, hpl_addr, hpl_entry,
      hruns_col, hsil_col, hes_col_le, hqcol_f, hact_le', hother_ne, hcache_eq', hfields', hns_perm',
      hns_t, hnu_b, hpl_spaced, hpl_since, hpl_want, hpl_live, serialMatches, serialNonzero, tokenNonzero, hcooldown_col⟩ := hpre
    have hs3_eq' : s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := hs3_eq
    have hs3_nd_f : Apply6PlacementFields s s1 s3 s3 := by
      rw [hs3_eq']
      exact ⟨hs2_keep.nd_own, hs2_keep.nd_own_len, hs2_keep.nd_cache, hs2_keep.nd_retrans_ms,
        hs2_keep.nd_reachable_ms, hs12_keep.nd_routers,
        hs12_keep.nd_dests,
        hs2_keep.now, hs2_keep.due, hs2_keep.address, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs3_owed_s2 : s3.owed = s2.owed ∧ s3.owed_start = s2.owed_start ∧ s3.owed_len = s2.owed_len ∧
        s3.owed_up_start = s2.owed_up_start := by
      rw [hs3_eq']; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨owedBeforeWrite, owedStartBeforeWrite, owedLenBeforeWrite, upStartBeforeWrite⟩ := hs3_owed_s2
    have hpl_mem : place ∈ s.nd.cache.val.set at1.val place := by
      have hms : (s.nd.cache.val.set at1.val place)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place :=
        List.getElem_set_self _
      have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val) (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
      rw [hms] at hmem; exact hmem
    have hpl_cf := hfields' place hpl_mem (hpl_addr ▸ haddr_nz)
    -- Analyze `finish_apply6`
    obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s3.nd (by rw [hs3_nd_f.nd_own_len]; exact inv.own_len_le)
      (fun i hi o ho => (inv.own_nonzero i (by rw [← hs3_nd_f.nd_own_len]; exact hi) o (by rw [← hs3_nd_f.nd_own]; exact ho)).1)
    have hno_ass : asrc = 0#u128 → ¬ ∃ a, q_col.nd.assigned a = true := by
      intro haz; rintro ⟨a, ha⟩
      unfold _root_.Link.Calls.NdState.assigned at ha
      rw [hqcol_f.own, inv.own_eq, List.any_eq_true] at ha
      obtain ⟨x, hx, hxp⟩ := ha
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hxp
      · exact hasrc_z haz o (by rw [hs3_nd_f.nd_own, hs3_nd_f.nd_own_len]; exact ho) hst
    -- Branch in `finish_apply6`: `want_ns ≠ Nothing ∧ asrc = 0` vs not
    have hns_branch : ∃ (place1 : nd.Neighbour6) (es_ns : List _root_.Link.Calls.Ev) (q_ns : _root_.Link.Calls.State),
        (∀ {α : Type} (K : ArrayNd × nd.Entry × U64 × U64 × U8 × nd.Solicit → Result α),
          (do
            let (s_, b) ← match place.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i ← nd.Nd.assigned_source Mem s3.nd
            let res ← if (¬ b) && (i = 0#u128) then do
                let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
                let (r, b1) ← match place.entry.reach with
                  | .Incomplete => ok (nd.Reach.Incomplete, true) | .Reachable => ok (nd.Reach.Reachable, false)
                  | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, true)
                let (n1, i5) ← if b1 then do let i6 ← lift (core.num.U64.saturating_add s.now s3.nd.retrans_ms); let i7 ← discovery.active_at i6; ok (s3.nd, i7)
                  else ok (s3.nd, place.deadline)
                ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
              else ok (s3.nd, place.entry, place.since, place.deadline, place.sent, s_)
            K res) = K (s3.nd, place1.entry, place1.since, place1.deadline, place1.sent, place1.want_ns)) ∧
        place1 = { place with since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } ∧
        Machines.Rfc.Runs (fun x => x = q_col) (_root_.Link.Calls.Step c) es_ns q_ns ∧
        (∀ e ∈ es_ns, (∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
          ¬ ∃ a, q.nd.assigned a = true) ∧
        (Apply6ProtocolFields q q_base q_ns (q_col.nd.missedDeadline = true) ∧
          q_ns.nd.cache = q_col.nd.cache ∧ q_ns.nd.owedUp = q_col.nd.owedUp ∧
          q_ns.nd.failedUntil = q_col.nd.failedUntil) ∧
        (∀ n ∈ s.nd.cache.val.set at1.val place1, n.address ≠ 0#u128 →
          CacheFields s.now.val (cacheDeadline s.nd n) (q_ns.nd.since (ip6Of n.address)) (q_ns.nd.sent (ip6Of n.address)) n) ∧
        q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) ∧
        (asrc ≠ 0#u128 → place1 = place) ∧
        (place1 = place ∨ place1.since = s.now) := by
      by_cases huns : place.want_ns ≠ .Nothing ∧ asrc = 0#u128
      · obtain ⟨hwn_nz, hasrc0⟩ := huns
        obtain ⟨hsent_lt3, hreach_ip⟩ := hpl_cf.want_ns_sent hwn_nz
        obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit place.want_ns = some act := by
          cases h : place.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
        obtain ⟨dl1, hdl1, hdl1v, _⟩ := active_at_val (core.num.U64.saturating_add s.now s3.nd.retrans_ms)
        have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
          rw [hdl1v, Library.u64_saturating_add_val, hs3_nd_f.nd_retrans_ms]; unfold activeAt; simp only [u64_max_nat]; omega
        let sent1 : U8 := core.num.U8.saturating_add place.sent 1#u8
        have hsent1_val : sent1.val = place.sent.val + 1 := by
          have h := UScalar.saturating_add_val_eq place.sent 1#u8
          change sent1.val = min (UScalar.max .U8) (place.sent.val + (1#u8).val) at h
          have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [U8.max, U8.numBits]
          have h1 : (1#u8).val = 1 := rfl
          omega
        let place1 : nd.Neighbour6 := { place with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
        obtain ⟨m_ns, hm_ns⟩ := _root_.Link.Calls.exists_missedAt c q_col.nd s.now.val
        have hm_ns_mono : q_col.nd.missedDeadline = true → m_ns = true := by
          intro h; unfold _root_.Link.Calls.missedAt at hm_ns; exact hm_ns.mpr (Or.inl h)
        let q_ns : _root_.Link.Calls.State :=
          { q_col.at s.now.val with nd := { q_col.nd with
              owedNs := q_col.nd.owedNs.erase (ip6Of address, act),
              sent := fun x => if x = ip6Of address then q_col.nd.sent x + 1 else q_col.nd.sent x,
              since := fun x => if x = ip6Of address then s.now.val else q_col.nd.since x,
              missedDeadline := m_ns } }
        have hmem_ns : (ip6Of address, act) ∈ q_col.nd.owedNs := by
          apply hns_perm'.symm.subset
          apply List.mem_filterMap.mpr
          exact ⟨place, hpl_mem, by simp [hpl_addr, haddr_nz, hact_eq]⟩
        have hstep_ns : _root_.Link.Calls.Step c q_col (.nsUnsendable s.now.val (ip6Of address) act) q_ns :=
          LinkStep.nsUnsendable_iff.mpr ⟨m_ns, { clock_le := by rw [hqcol_f.arp, inv.clock_eq], ipv6_on := hqcol_f.ipv6_enabled, owed := hmem_ns, unassigned := hno_ass hasrc0, missed := hm_ns, next := rfl }⟩
        have hqcol_at : q_col.at s.now.val = q_col :=
          state_at_self q_col s.now.val (by rw [hqcol_f.arp]; exact inv.clock_eq)
        have hns_perm1 : q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm0 := filterMap_set_perm f s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          have hfm1 := filterMap_set_perm f s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          have hf0 : (f place).toList = [(ip6Of address, act)] := by simp [f, hpl_addr, haddr_nz, hact_eq]
          have hf1 : (f place1).toList = [] := by simp [f, place1, readSolicit]
          dsimp only [q_ns]
          have hper : q_col.nd.owedNs.Perm (((ip6Of address, act)) ::
              ((s.nd.cache.val.take at1.val).filterMap f ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f)) := by
            refine hns_perm'.trans ?_
            rw [hfm0.1, hf0]; simp only [List.append_assoc, List.singleton_append]
            exact List.perm_middle
          have her := hper.erase (ip6Of address, act)
          rw [List.erase_cons_head] at her
          rw [hfm1.1, hf1, List.append_nil]; exact her
        refine ⟨place1, [.nsUnsendable s.now.val (ip6Of address) act], q_ns, ?_, rfl,
          runs_single_step hstep_ns,
          fun e he => by
            simp at he; subst he
            exact ⟨⟨_, rfl⟩, fun ⟨a, ha⟩ => hno_ass hasrc0 ⟨a, by
              unfold _root_.Link.Calls.NdState.assigned at ha ⊢
              rw [hqcol_f.own]; exact ha⟩⟩,
          ⟨⟨by dsimp only [q_ns]; rw [hqcol_at]; exact hqcol_f.arp,
            hqcol_f.addrs4, hqcol_f.dups, hqcol_f.own, hqcol_f.started, hqcol_f.dad_times,
            hqcol_f.routers, hqcol_f.dest, hqcol_f.vars, hqcol_f.owed_na,
            hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            hm_ns_mono, hqcol_f.router_told, hqcol_f.router_places, hqcol_f.router_next⟩, rfl, rfl, rfl⟩, ?_, hns_perm1, fun h => absurd hasrc0 h, Or.inr rfl⟩
        · intro α K
          have hd_asrc : decide (asrc = 0#u128) = true := decide_eq_true hasrc0
          have hd_nf : decide (¬ false = true) = true := by decide
          cases hws : place.want_ns with
          | Nothing => exact absurd hws hwn_nz
          | Multicast | Unicast =>
            simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nf, Bool.true_and, ↓reduceIte]
            rcases hreach_ip with hrc | hrc <;>
              (cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc ⊢; subst hrc;
               simp only [lift, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rfl)
        · intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            refine { since_eq := fun _ => by simp [place1, q_ns, hpl_addr]
                     since_le := by simp [place1]
                     sent_eq := fun _ => by simp [place1, q_ns, hpl_addr, hsent1_val, hpl_cf.sent_eq hpl_live]
                     sent_le := by simp [place1, hsent1_val]; omega
                     unicast_resolved := by simp [place1]
                     multicast_incomplete := by simp [place1]
                     want_ns_sent := by simp [place1]
                     not_loopback := fun h => hpl_cf.not_loopback h
                     deadline_eq := fun _ => by dsimp only [place1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val]
                     spaced_le := hpl_cf.spaced_le }
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a := hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hms : (s.nd.cache.val.set at1.val place)[j]'(by rw [List.length_set, cache_len_8]; exact hj8) = s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8) :=
              List.getElem_set_ne (Ne.symm hja) _
            have hcf := hfields' _ (hms ▸ List.getElem_mem (by rw [List.length_set, cache_len_8]; exact hj8)) hnz
            simpa [q_ns, hne_ip] using hcf
      · -- No `nsUnsendable`
        refine ⟨place, [], q_col, ?_, rfl, .nil rfl, by simp,
          ⟨⟨hqcol_f.arp,
            hqcol_f.addrs4, hqcol_f.dups, hqcol_f.own, hqcol_f.started, hqcol_f.dad_times,
            hqcol_f.routers, hqcol_f.dest, hqcol_f.vars, hqcol_f.owed_na,
            hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            id, hqcol_f.router_told, hqcol_f.router_places, hqcol_f.router_next⟩, rfl, rfl, rfl⟩, hfields', hns_perm', fun _ => rfl, Or.inl rfl⟩
        intro α K
        have hd_nT : decide (¬ True) = false := by decide
        have hd_nF : decide (¬ False) = true := by decide
        cases hws : place.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | Multicast | Unicast =>
          have hne0 : asrc ≠ 0#u128 := fun h => huns ⟨by simp [hws], h⟩
          have hd_asrc : decide (asrc = 0#u128) = false := decide_eq_false hne0
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nF, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨place1, es_ns, q_ns, hns_exec, hpl1_eq, hruns_ns, hsil_ns,
      ⟨hqns_f, hqns_cache, hqns_up, hqns_cd⟩, hfields1, hns_perm1, hpl1_asrc, hpl1_since⟩ := hns_branch
    have hpl1_addr : place1.address = address := by rw [hpl1_eq]; exact hpl_addr
    have hpl1_entry : place1.entry = en := by rw [hpl1_eq]; exact hpl_entry
    have hpl1_live : place1.failed = false := by rw [hpl1_eq]; exact hpl_live
    have hpl1_last : place1.ns_spaced_from = place.ns_spaced_from := by rw [hpl1_eq]
    obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s3.nd.cache.to_slice at1 place1 (by simp [Slice.length, Array.val_to_slice]; exact hat1_lt8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl3
    have hc_val : c_arr.val = s.nd.cache.val.set at1.val place1 := by
      have hb : sl3.val = s.nd.cache.val.set at1.val place1 := by
        rw [hsl3v, slice_set_val, Array.val_to_slice, hs3_nd_f.nd_cache]
      rw [arrayMutBack_val s3.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
    let s4_pre : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr }, resolution_serial := serial }
    have hsch1 := schedule_spec s4_pre place1.deadline
    let s4 : ArrayLink := { s4_pre with due := if place1.deadline < s4_pre.due then place1.deadline else s4_pre.due }
    have hs4_due : s4.due.val = min s.due.val place1.deadline.val := by
      change (if place1.deadline < s3.due then place1.deadline else s3.due).val = _
      rw [hs3_nd_f.due]
      by_cases h : place1.deadline < s.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : place1.deadline.val < s.due.val := h; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s.due.val ≤ place1.deadline.val := Nat.not_lt.mp h; omega
    -- Second `schedule` when `place1.want_ns ≠ Nothing`
    have hsch2 : ∃ s5 : ArrayLink,
        (∀ {α : Type} (K : ArrayLink → Result α),
          (do let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              let self2 ← if b1 then ok s4 else do let i4 ← discovery.Link.ns_ready_at Mem s4 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem s4 i5
              K self2) = K s5) ∧
        s5 = { s4 with due := s5.due } ∧
        s5.due.val ≤ s.due.val ∧ s5.due.val ≤ place1.deadline.val ∧
        (place1.want_ns ≠ .Nothing → s5.due.val ≤ activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val)) := by
      cases hwn : place1.want_ns with
      | Nothing =>
        exact ⟨s4, fun K => by simp [Std.bind_ok], rfl, by omega, by omega, fun h => absurd rfl h⟩
      | Multicast | Unicast =>
        obtain ⟨r, hr, hrv⟩ := ns_ready_at_spec s4 place.ns_spaced_from
        obtain ⟨ready, hready, hreadyv, _⟩ := active_at_val r
        have hs5_sch := schedule_spec s4 ready
        let s5 : ArrayLink := { s4 with due := if ready < s4.due then ready else s4.due }
        have hs5_due : s5.due.val = min s4.due.val ready.val := by
          change (if ready < s4.due then ready else s4.due).val = _
          by_cases h : ready < s4.due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : ready.val < s4.due.val := h; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s4.due.val ≤ ready.val := Nat.not_lt.mp h; omega
        have hready_act : ready.val = activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val) := by
          unfold activeAt; rw [hreadyv, hrv]
          have h2 : s4.nd.retrans_ms = s.nd.retrans_ms := hs3_nd_f.nd_retrans_ms
          rw [h2]
        refine ⟨s5, fun K => by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hr, hready, hs5_sch]; rfl, rfl, by omega, by omega, fun _ => by omega⟩
    obtain ⟨s5, hs5_exec, hs5_eq, hs5_due_s, hs5_due_dl, hs5_due_ns⟩ := hsch2
    -- Repair `owed_nd_rel` via `resolve_owed_na_repair_spec`!
    have hs5_nd : s5.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs5_eq]; change { s3.nd with cache := c_arr } = _
      rw [hs3_eq', hs2_eq, hs1_eq]
    have hs5_owed : s5.owed = s2.owed ∧ s5.owed_start = s2.owed_start ∧ s5.owed_len = s2.owed_len ∧
        s5.owed_up = s3.owed_up ∧ s5.owed_up_start = s2.owed_up_start ∧ s5.owed_up_len = s3.owed_up_len ∧
        s5.now = s.now ∧ s5.address = s.address := by
      rw [hs5_eq]; exact ⟨hs3_nd_f.owed.trans owedBeforeWrite, hs3_nd_f.owed_start.trans owedStartBeforeWrite,
        hs3_nd_f.owed_len.trans owedLenBeforeWrite, hs3_nd_f.owed_up,
        hs3_nd_f.owed_up_start.trans upStartBeforeWrite, hs3_nd_f.owed_up_len,
        hs3_nd_f.now, hs3_nd_f.address⟩
    obtain ⟨owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, _, _, _, nowAfterWrite, addressAfterWrite⟩ :=
      hs5_owed
    have hqns_cache_addr : q_ns.nd.cache (ip6Of address) = some (readEntry en) := by
      rw [hqns_cache, hcache_eq']
      have hne_other : ∀ j < 8, j ≠ at1.val → ∀ nb, (s.nd.cache.val.set at1.val place)[j]? = some nb → nb.address ≠ address := by
        intro j hj hne nb hnb; rw [List.getElem?_set_ne (Ne.symm hne)] at hnb; exact hother_ne j hj hne nb hnb
      have hf : (s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of address)) = some place := by
        rw [find?_set_key nd.Neighbour6.address s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) (ip6Of address)]
        simp [hpl_addr, haddr_nz]
      rw [hf]; simp [hpl_entry, hpl_live]
    have hqns_cache_eq : ∀ a, q_ns.nd.cache a =
        (c_arr.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
      intro a
      rw [hqns_cache, hcache_eq', hc_val]
      rw [cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a,
        cache_find?_set_other s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl1_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a]
      rw [hpl_addr, hpl_entry, hpl1_addr, hpl1_entry, hpl_live, hpl1_live]
    obtain ⟨dr2, lv2, hp2, hd2, hl2⟩ := hs2_nd
    have hmd_ns : m = true → q_ns.nd.missedDeadline = true := fun h => hqns_f.missed_deadline (hqcol_f.missed_deadline h)
    have cache_away (a : _root_.Link.Nd.Ip6) (other : a ≠ ip6Of address) :
        q_ns.nd.cache a = none ∨ q_ns.nd.cache a = q.nd.cache a := by
      rw [hqns_cache, hcache_eq',
        cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j
            (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a]
      simp only [hpl_addr, other, and_false, ↓reduceIte]
      split
      · exact Or.inl rfl
      · exact Or.inr (inv.cache_eq a).symm
    have hnd_full : ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, (q_ns.nd.assigned x.target = true ∧
            (q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
          (q_ns.nd.missedDeadline = true ∨
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val ∧
          ∀ t, s5.now.val ≤ t + 1 → q_ns.nd.deferrals t = none)) ∧
        List.Forall₂ (NdNaRelPending q_ns (ip6Of address) s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      refine ⟨dr2, lv2, by rw [hqns_f.owed_na]; exact hp2,
        fun x hx => ⟨by unfold _root_.Link.Calls.NdState.assigned; rw [hqns_f.own]; exact (hd2 x hx).1,
          Or.inl (hmd_ns (hd2 x hx).2)⟩, ?_⟩
      rw [owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, addressAfterWrite]
      refine hl2.imp fun out _ hrel => ?_
      refine (hrel.with_frame (congrArg (·.clock) hqns_f.arp) hqns_f.own rfl).with_cache ?_
      intro entry link found reach macEq
      by_cases same : ip6Of out.destination = ip6Of address
      · simp [same] at found
      · simp only [same, ↓reduceIte] at found
        rcases cache_away (ip6Of out.destination) same with missing | sameCache
        · rw [missing] at found
          cases found
        · exact ⟨entry, sameCache ▸ found, reach, macEq⟩
    have hqns_def : q_ns.nd.deferrals = q.nd.deferrals :=
      (runs_preserve_field (fun q => q.nd.deferrals) hruns_ns (fun e he _ _ hs => by
        obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
        replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain rfl := hs.next; rfl)).trans
      ((runs_preserve_field (fun q => q.nd.deferrals) hruns_col (fun e he _ _ hs => by
        obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
        obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hs; exact read.frame.2.2.2)).trans
        (by simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]))
    have hs5_l : s5.last_deferral = s2.last_deferral := by
      rw [hs5_eq]; show s3.last_deferral = s2.last_deferral; rw [hs3_eq']
    have hs5_p : s5.prior_deferral = s2.prior_deferral := by
      rw [hs5_eq]; show s3.prior_deferral = s2.prior_deferral; rw [hs3_eq']
    have hs5_n : s5.now = s2.now := by
      rw [hs5_eq]; show s3.now = s2.now; rw [hs3_eq']
    have hs5_dnf : DeferredNowFresh s5 :=
      deferredNowFresh_of_sublist hs2_dnf hs5_n hs5_l hs5_p (fun o ho => by
        rwa [owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite] at ho)
    obtain ⟨s', es_ret, q_fin, resolve_owed_na_repair_post⟩ :=
      resolve_owed_na_repair_spec address place1.entry
        inv.answerOnlyKnownNs_eq hqns_f.ipv6_enabled
        (by rw [hqns_f.arp, nowAfterWrite]; exact inv.clock_eq)
        (by rw [owedStartAfterWrite]; exact hs2_ost) (by rw [owedLenAfterWrite]; exact hs2_olen.1)
        (by rw [hqns_f.arp, owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, addressAfterWrite]; exact hs2_arp)
        hnd_full (by rw [hpl1_entry]; exact hqns_cache_addr) haddr_nm
        hs5_dnf
        (by rw [hqns_def, hs5_n, hs5_l, hs5_p, hs2_keep.now, hs2_keep.last_deferral, hs2_keep.prior_deferral]
            exact inv.deferrals_rel)
        (by rw [hs5_n, hs5_l, hs2_keep.now, hs2_keep.last_deferral]; exact inv.last_deferral_le)
        (by rw [hs5_l, hs5_p, hs2_keep.last_deferral, hs2_keep.prior_deferral]; exact inv.prior_deferral_lt)
    have hs'_res := resolve_owed_na_repair_post.run
    have hruns_ret := resolve_owed_na_repair_post.runs
    have hsil_ret := resolve_owed_na_repair_post.silent
    have hinc_ret := resolve_owed_na_repair_post.incomplete_nil
    have hs'_eq := resolve_owed_na_repair_post.frame
    have hqfin_eq := resolve_owed_na_repair_post.model_frame
    have hmd_ret := resolve_owed_na_repair_post.missed_mono
    have hs'_ost := resolve_owed_na_repair_post.owed_start_lt
    have hs'_olen := resolve_owed_na_repair_post.owed_len_le
    have hs'_arp := resolve_owed_na_repair_post.arp_rel
    have hs'_nd_rel := resolve_owed_na_repair_post.nd_rel
    -- Stitch the full execution of `apply6`
    have hfin_exec : discovery.Link.finish_apply6 Mem
        { s3 with resolution_serial := serial } s.now at1 place = ok s' := by
      unfold discovery.Link.finish_apply6
      refine (hns_exec _).trans ?_
      simp only [uncurry_apply_pair]
      have hpl_rec : { place with entry := place1.entry, since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } = place1 := by
        have hpe : place1.entry = place.entry := by rw [hpl1_eq]
        conv_rhs => rw [hpl1_eq]
        rw [hpe]
      rw [hpl_rec, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl3, Std.bind_ok]
      change (do
        let self1 ← Link.schedule Mem s4_pre place1.deadline
        let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s.now place.address place1.entry) = ok s'
      rw [hsch1, Std.bind_ok]
      refine (hs5_exec _).trans ?_
      rw [hpl_addr, ← nowAfterWrite]; exact hs'_res
    have happly_exec : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' :=
      hpre_run s' hfin_exec
    have hs'_nd : s'.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs'_eq]; exact hs5_nd
    have hs'_keep : LinkRecord.Keeps [.resolutionSerial, .owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .due, .ndCache, .ndRouters, .ndDests, .ndGeneration, .ndNsUnheld] s s' := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]
      rw [hs3_eq', hs2_eq, hs1_eq]; frame_same
    have hs'_keep3 : LinkRecord.Keeps [.resolutionSerial, .owed, .owedStart, .owedLen, .due, .ndCache] s3 s' := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; frame_same
    have hs'_keep5 : LinkRecord.Keeps [.owed, .owedStart, .owedLen] s5 s' := by frame_same [hs'_eq]
    have hsil_all : ∀ e ∈ es_col ++ (es_ns ++ es_ret), Apply6SilentEvent c s q address e := by
      intro e he
      rcases List.mem_append.mp he with h1 | h23
      · obtain ⟨cl, a, hne, rfl⟩ := hsil_col e h1
        exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inl ⟨cl, a, hne, rfl⟩⟩
      · rcases List.mem_append.mp h23 with h2 | h3
        · obtain ⟨⟨act, rfl⟩, hna⟩ := hsil_ns e h2
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inr (Or.inr ⟨⟨act, rfl⟩, hna⟩)⟩
        · have hs5n : s5.now = s.now := nowAfterWrite
          obtain ⟨hsil_e, sol, mac, he_eq⟩ := hsil_ret e h3
          rw [hs5n] at hsil_e
          exact ⟨hsil_e, Or.inr (Or.inl ⟨sol, mac, he_eq⟩)⟩
    have hinc_ev : en.reach = .Incomplete → ∀ e ∈ es_col ++ (es_ns ++ es_ret),
        (∃ a, e = .collect s.now.val a) ∨ (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true) := by
      intro hinc e he
      have hret_nil : es_ret = [] := hinc_ret (by rw [hpl1_entry]; exact hinc)
      rw [hret_nil, List.append_nil] at he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨cl, a, _, h⟩ := hsil_col e h1
        exact Or.inr (Or.inl ⟨cl, a, h⟩)
      · exact Or.inr (Or.inr (hsil_ns e h2))
    have htail_no_ev : ∀ e ∈ (es_col ++ (es_ns ++ es_ret)).tail, ¬ ∃ cl a, e = .evict s.now.val cl a := by
      intro e he
      have hmem : e ∈ es_ns ++ es_ret := by
        cases hes_c : es_col with
        | nil => rw [hes_c] at he; exact List.mem_of_mem_tail he
        | cons _ tl =>
          rw [hes_c] at hes_col_le he
          have htl : tl = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hes_col_le; omega)
          subst htl; simpa using he
      rcases List.mem_append.mp hmem with h2 | h3
      · obtain ⟨⟨_, rfl⟩, -⟩ := hsil_ns e h2; rintro ⟨_, _, h⟩; cases h
      · obtain ⟨-, _, _, he_eq⟩ := hsil_ret e h3; rw [he_eq]; rintro ⟨_, _, h⟩; cases h
    refine ⟨s', es_col ++ (es_ns ++ es_ret), q_fin, happly_exec, ?_, ?_,
      runs_append hruns_col (runs_append hruns_ns hruns_ret), hsil_all, ⟨hinc_ev, htail_no_ev⟩, ?_⟩
    · rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]
    · refine ⟨by rw [hs'_keep5.due]; exact hs5_due_s, ?_, ?_, ?_, ?_, ?_,
        by have h1 := hs'_olen.2; rw [owedLenAfterWrite] at h1; exact Nat.le_trans h1 hs2_olen.2,
        (fun hr hq => by
          obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
          refine ⟨by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id],
            by rw [hs'_keep3.owed_up_len, ← hs2_id]; exact hs3_up_le, ?_⟩
          rcases hs3_up_step with ⟨hu1, hu2⟩ | ⟨hu_len, nb, hnb_mem, hnb_pend, hnb_get, hnb_ne⟩
          · exact Or.inl ⟨(hs'_keep3.owed_up.trans hu1).trans (congrArg Link.owed_up hs2_id),
              (hs'_keep3.owed_up_len.trans hu2).trans (congrArg Link.owed_up_len hs2_id)⟩
          · right
            refine ⟨by rw [hs'_keep3.owed_up_len, hu_len, congrArg Link.owed_up_len hs2_id], nb, hnb_mem, hnb_pend, ?_⟩
            intro nb' hnb' heq
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hnb'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
            have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_addr] at heq; exact hnb_ne heq.symm
            · rw [List.getElem_set_ne (Ne.symm hja)] at heq
              have hnb_nz : nb.address ≠ 0#u128 := ((pending_nd_fields nb).mp hnb_pend).1
              exact inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ nb
                (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_get (heq ▸ hnb_nz) hnb_nz heq),
        (fun en' hen' _ => by
          have hen_eq : en = en' := Option.some.inj hen'
          subst hen_eq
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          refine ⟨at1.val, hat1_lt8, place1, by rw [hcs, hc_val], hpl1_addr, hpl1_entry, hother_ne⟩),
        fun nb' hnb' hna => by
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]; exact hpl1_live
          · rw [List.getElem_set_ne (Ne.symm hja)] at hna
            exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)))⟩
      · intro hnu hinc
        have hrc_inc : place1.entry.reach = .Incomplete := by rw [hpl1_entry]; exact hinc en rfl
        have hres_id : discovery.Link.resolve_owed_na Mem s5 s5.now address place1.entry = ok s5 :=
          LinkEffect.resolve_owed_na_skip Mem _ (.inl hrc_inc)
        rw [hres_id, ok.injEq] at hs'_res; subst hs'_res
        obtain ⟨ho1, ho2, ho3⟩ := hs2_no_unr.1 hnu
        exact ⟨owedAfterWrite.trans ho1, owedStartAfterWrite.trans ho2, owedLenAfterWrite.trans ho3⟩
      · intro nb' hnb' _ hne_a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self] at hne_a; exact absurd hpl1_addr hne_a
        · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
      · intro nb' hnb' hna
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          refine ⟨en, rfl, hpl1_entry, ?_, ?_⟩
          · rcases hpl1_since with hpeq | hsn
            · rwa [hpeq]
            · exact Or.inr hsn
          · intro hass hsol_nz
            obtain ⟨i_a, hi_a, o_a, ho_a, hst_a⟩ := hass
            have hasrc_nz : asrc ≠ 0#u128 := by
              intro h0
              apply hno_ass h0
              refine ⟨ip6Of o_a.address, ?_⟩
              unfold _root_.Link.Calls.NdState.assigned
              rw [hqcol_f.own, inv.own_eq]
              exact List.any_eq_true.mpr ⟨⟨ip6Of o_a.address, o_a.anycast, .assigned false, none, none⟩,
                List.mem_filterMap.mpr ⟨o_a, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi_a]; exact ho_a), by simp [hst_a]⟩,
                by simp⟩
            rw [hpl1_asrc hasrc_nz]
            exact hpl_want hsol_nz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hna
          exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)))
      · intro r hr hrz
        rw [hs'_nd] at hr
        exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · intro _ _ _
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        refine ⟨place1, ?_, hpl1_addr⟩
        have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
          List.getElem_set_self _
        have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place1) (n := at1.val)
          (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
        rw [hms] at hmem; exact hmem
    · have hact_le1 : activeCount s'.nd.cache.val ≤ 8 :=
        activeCount_le_eight _ (cache_len_8 _)
      have hcnodup1 : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
          s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hn1 hn2
        by_cases hi1 : i = at1.val
        · subst hi1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn1; cases hn1
          rw [List.getElem?_set_ne hij] at hn2
          exact Ne.symm (hpl1_addr ▸ hother_ne j hj (Ne.symm hij) n2 hn2)
        · rw [List.getElem?_set_ne (Ne.symm hi1)] at hn1
          by_cases hj1 : j = at1.val
          · subst hj1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn2; cases hn2
            exact hpl1_addr ▸ hother_ne i hi hi1 n1 hn1
          · rw [List.getElem?_set_ne (Ne.symm hj1)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hdue' : dueBound s' := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨by rw [hs'_nd, hs'_keep5.due]; exact Nat.le_trans hs5_due_s d1,
          fun i hi o ho ht => by rw [hs'_nd] at hi ho; rw [hs'_keep5.due]; exact Nat.le_trans hs5_due_s (d2 i hi o ho ht),
          fun n hn hnz => ?_,
          fun r hr hnz => by rw [hs'_nd] at hr; rw [hs'_keep5.due]; exact Nat.le_trans hs5_due_s (hr_due1 r hr hnz)⟩
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hcs, hc_val] at hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          rw [hs'_keep5.due, hrt, hpl1_last]
          exact ⟨hs5_due_dl, hs5_due_ns⟩
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
          rw [hs'_keep5.due, hrt]
          exact ⟨Nat.le_trans hs5_due_s ha, fun hwn => Nat.le_trans hs5_due_s (hb hwn)⟩
      have hinv_m := inv.with_missedDeadline q_fin.nd.missedDeadline (fun h => hmd_ret (hmd_ns (by unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))))
      have hq_f4 : q_fin.failed4 = q.failed4 := by
        rw [hqfin_eq]
        exact
          (runs_preserve_failed4 hruns_ns (fun e he _ _ hs => by
            obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_failed4 hs)).trans
          ((runs_preserve_failed4 hruns_col (fun e he _ _ hs => by
            obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
            exact step_evict_failed4 hs)).trans rfl)
      have hqfin_arp : q_fin.arp = q.arp := by rw [hqfin_eq]; exact hqns_f.arp
      have hqfin_rt : q_fin.nd.routerTold = q.nd.routerTold := by rw [hqfin_eq]; exact hqns_f.router_told
      have hqfin_addrs4 : q_fin.addrs4 = q.addrs4 := by rw [hqfin_eq]; exact hqns_f.addrs4
      have hqfin_dups : q_fin.dups = q.dups := by rw [hqfin_eq]; exact hqns_f.dups
      have hqfin_own : q_fin.nd.own = q.nd.own := by rw [hqfin_eq]; exact hqns_f.own
      have hqfin_started : q_fin.nd.started = q.nd.started := by rw [hqfin_eq]; exact hqns_f.started
      have hqfin_dad : q_fin.nd.dadTimes = q.nd.dadTimes := by rw [hqfin_eq]; exact hqns_f.dad_times
      have hqfin_nst : q_fin.nd.nsTimes = q.nd.nsTimes := by rw [hqfin_eq]; exact hqns_f.ns_times
      have hqfin_ret : q_fin.nd.retransChangedAt = q.nd.retransChangedAt := by rw [hqfin_eq]; exact hqns_f.retrans_changed_at
      have hqfin_routers : q_fin.nd.routers = q_base.nd.routers := by rw [hqfin_eq]; exact hqns_f.routers
      have hqfin_places : q_fin.nd.routerPlaces = q_base.nd.routerPlaces := by
        rw [hqfin_eq]; exact hqns_f.router_places
      have hqfin_next : q_fin.nd.routerNext = q.nd.routerNext := by
        rw [hqfin_eq]; exact hqns_f.router_next
      have hqfin_dest : q_fin.nd.dest = q_base.nd.dest := by rw [hqfin_eq]; exact hqns_f.dest
      have hqfin_vars : q_fin.nd.vars = q.nd.vars := by rw [hqfin_eq]; exact hqns_f.vars
      have hqfin_enabled : q_fin.nd.enabled = q.nd.enabled := by rw [hqfin_eq]; exact hqns_f.enabled
      have hqfin_rs : q_fin.nd.rs = q.nd.rs := by rw [hqfin_eq]; exact hqns_f.rs
      have hqfin_ras : q_fin.nd.ras = q.nd.ras := by rw [hqfin_eq]; exact hqns_f.ras
      have hqfin_up : q_fin.nd.owedUp = q_col.nd.owedUp := by rw [hqfin_eq]; exact hqns_up
      have hq_dn : q_fin.nd.dadNonce = q.nd.dadNonce := by
        rw [hqfin_eq]
        exact
          (runs_preserve_field (fun q => q.nd.dadNonce) hruns_ns (fun e he _ _ hs => by
          obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
          replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain rfl := hs.next; rfl)).trans
          ((runs_preserve_field (fun q => q.nd.dadNonce) hruns_col (fun e he _ _ hs => by
          obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
          obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hs; exact read.frame.2.2.1)).trans
          (by simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]))
      have hq_def : q_fin.nd.deferrals = q.nd.deferrals := by
        rw [hqfin_eq]; exact hqns_def
      have harpf := arp_fields_congr (q' := q_fin) inv
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        hs'_keep.neighbours hs'_keep.now hs'_keep.keep_ms hq_f4 hqfin_arp
      have serialOut : s'.resolution_serial = serial := by rw [hs'_eq, hs5_eq]
      have modelSerial : q_fin.nd.resolutionSerial = serial.val := by
        have collect := runs_preserve_field (fun state => state.nd.resolutionSerial) hruns_col
          (fun e he _ _ step => by
            obtain ⟨_, _, _, rfl⟩ := hsil_col e he
            obtain ⟨_, facts⟩ := LinkStep.evict_iff.mp step
            exact facts.keeps_resolution_serial)
        have unsendable := runs_preserve_field (fun state => state.nd.resolutionSerial) hruns_ns
          (fun e he _ _ step => by
            obtain ⟨⟨_, rfl⟩, _⟩ := hsil_ns e he
            obtain ⟨_, facts⟩ := LinkStep.nsUnsendable_iff.mp step
            rw [facts.next])
        rw [hqfin_eq]
        exact unsendable.trans (collect.trans serialMatches)
      exact
        (LinkStateFrame.inv_frame hinv_m [.resolutionSerial, .medium, .addresses, .addressesLen, .ipv4Broadcasts, .neighbours, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .now, .due, .arpDue, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndDadTransmits, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext] [.ndResolutionSerial, .failed4, .ndCache, .ndFailedUntil, .ndSince, .ndSent, .ndOwn, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedNs, .ndEnabled, .ndOwedUp, .ndIpv6Disabled, .ndDadFinished, .ndDadRefused]
          (by frame_same using hs'_keep)
          (by frame_same [hqfin_arp, hqfin_addrs4, hqfin_own, hqfin_dups, hqfin_started, hqfin_dad, hqfin_nst, hqfin_ret, hqfin_routers, hqfin_dest, hqfin_vars, hqfin_enabled, hqfin_rs, hqfin_ras, hq_dn, hq_def, hqfin_rt, hqfin_next])
          (by
            state_frame_rest
            case resolutionSerialEq => rw [serialOut]; exact modelSerial
            case resolutionSerialNonzero => rw [serialOut]; exact serialNonzero
            case cacheTokens =>
              have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [cache, hc_val]
              refine cacheTokens_set _ _ _ inv.cache_tokens (fun _ _ incomplete => ?_)
              have entryIncomplete : en.reach = .Incomplete := by rw [hpl1_entry] at incomplete; exact incomplete
              rw [hpl1_eq]
              exact tokenNonzero entryIncomplete
            case ownNonceInv =>
              rw [hs'_nd, hq_dn]; exact inv.own_nonce_inv
            case medium =>
              exact hs'_keep.medium.trans inv.medium
            case stationBroadcasts =>
              rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.station_broadcasts
            case transmitsEq =>
              rw [hs'_nd]; exact inv.transmits_eq
            case dadOne =>
              rw [hs'_nd]; exact inv.dad_one
            case clockEq =>
              rw [hqfin_arp, hs'_keep.now]; exact inv.clock_eq
            case deferredLe =>
              rw [hs'_keep.deferred, hs'_keep.now]; exact inv.deferred_le
            case lastDeferralLe =>
              rw [hs'_keep.last_deferral, hs'_keep.now]; exact inv.last_deferral_le
            case deferralsRel =>
              rw [hs'_keep.last_deferral, hs'_keep.prior_deferral, hs'_keep.now, hq_def]
              exact inv.deferrals_rel
            case addrs4Len =>
              rw [hs'_keep.addresses_len]; exact inv.addrs4_len
            case addrs4Nodup =>
              rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
            case addrs4Perm =>
              rw [hqfin_addrs4, hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_perm
            case nbNodup =>
              rw [hs'_keep.neighbours]; exact inv.nb_nodup
            case nbClaimsDistinct =>
              rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_claims_distinct
            case nbResolvedInTable =>
              rw [hqfin_arp, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
            case tablePro =>
              rw [hqfin_arp, hs'_keep.now]; exact inv.table_pro
            case askedBound =>
              rw [hqfin_arp, hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
            case nbAskedLe =>
              rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
            case nbEmptySpaced =>
              rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_empty_spaced
            case arpDueBound =>
              rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.arp_due]; exact inv.arp_due_bound
            case nbWantUnicast =>
              rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
            case nbArpUnresolvedWanted =>
              rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
            case nbArpAttempts =>
              exact harpf.attempts
            case nbArpWaiting =>
              exact harpf.waiting
            case nbArpCooldown =>
              exact harpf.cooldown
            case nbUsedBound =>
              rw [hs'_keep.neighbours, hs'_keep.neighbours_used]; exact inv.nb_used_bound
            case nbHintValid =>
              rw [hs'_keep.neighbours, hs'_keep.neighbours_used, hs'_keep.neighbour_hint]; exact inv.nb_hint_valid
            case owedStartLt =>
              exact hs'_ost
            case owedLenLe =>
              exact hs'_olen.1
            case owedArpRel =>
              exact hs'_arp
            case deferredNowFresh =>
              exact resolve_owed_na_repair_post.dnf
            case owedNdRel =>
              exact hs'_nd_rel
            case owedUpStartLt =>
              rw [hs'_keep3.owed_up_start, upStartBeforeWrite]; exact hs2_ust
            case owedUpLenLe =>
              rw [hs'_keep3.owed_up_len]; exact hs3_ulen
            case owedUpEq =>
              rw [hqfin_up, hs'_keep3.owed_up, hs'_keep3.owed_up_start, hs'_keep3.owed_up_len]; exact hs3_upeq
            case ipv6Enabled =>
              rw [hqfin_eq]; exact hqns_f.ipv6_enabled
            case random =>
              rw [hs'_nd]; exact inv.random
            case ownLenLe =>
              rw [hs'_nd]; exact inv.own_len_le
            case ownNonzero =>
              rw [hs'_nd]; exact inv.own_nonzero
            case ownNodup =>
              rw [hs'_nd]; exact inv.own_nodup
            case ownEq =>
              rw [hqfin_own, hs'_nd]; exact inv.own_eq
            case dupsMem =>
              rw [hqfin_dups, hs'_nd]; exact inv.dups_mem
            case ownDadInv =>
              rw [hqfin_started, hqfin_dad, hs'_nd, hs'_keep.now]; exact inv.own_dad_inv
            case ownRefusedInv =>
              have hdr : q_fin.nd.dadRefused = q.nd.dadRefused := by
                rw [hqfin_eq]
                exact
                  (runs_preserve_dadRefused hruns_ns (fun e he _ _ hs => by
                    obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_dadRefused hs)).trans
                  ((runs_preserve_dadRefused hruns_col (fun e he _ _ hs => by
                    obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
                    exact step_evict_dadRefused hs)).trans rfl)
              rw [hdr, hqfin_started]; (try rw [hs'_nd]); (try rw [hs'_keep.now])
              exact inv.own_refused_inv
            case activeCountLt =>
              exact hact_le1
            case cacheNodup =>
              exact hcnodup1
            case cacheNonmcast =>
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self, hpl1_addr]; exact haddr_nm
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
            case cacheEq =>
              intro a; rw [hqfin_eq, hs'_nd]; exact hqns_cache_eq a
            case cacheFields =>
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              rw [hqfin_eq, hs'_keep.now]
              have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
              rw [hdl]; exact hfields1 n hn hnz
            case cacheFailed =>
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val]
              refine cacheFailed_set _ _ _ inv.cache_failed (fun _ hf => ?_)
              rw [hpl1_live] at hf; cases hf
            case ndCooldown =>
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hclock : s'.now = s.now := hs'_keep.now
              rw [hcs, hc_val, hclock]
              intro a hanz dl hdl
              have hfu : q_fin.nd.failedUntil (ip6Of a) = q_col.nd.failedUntil (ip6Of a) := by
                rw [hqfin_eq]; exact congrFun hqns_cd (ip6Of a)
              rw [hfu, hcooldown_col a hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; rw [hpl_live] at hrf; cases hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  have hms : (s.nd.cache.val.set at1.val place1)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact ⟨_, hms ▸ List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; rw [hpl1_live] at hrf; cases hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  have hms : (s.nd.cache.val.set at1.val place)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact ⟨_, hms ▸ List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
            case owedNsPerm =>
              rw [hqfin_eq, hs'_nd]; dsimp only; rw [hc_val]; exact hns_perm1
            case nsTimesBound =>
              intro a t ht
              rw [hqfin_nst] at ht
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hnu : s'.nd.ns_unheld = s3.nd.ns_unheld := by rw [hs'_nd]
              rcases hns_t a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hnbz hnba hnl
                  left; refine ⟨place1, ?_, hpl1_addr ▸ haddr_nz, by rw [hpl1_addr, ← hpl_addr]; exact hnba, l, hpl1_last ▸ hnl, htl⟩
                  rw [hcs, hc_val]
                  have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
                    List.getElem_set_self _
                  have hmem : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) ∈ s.nd.cache.val.set at1.val place1 :=
                    List.getElem_mem _
                  rw [hms] at hmem; exact hmem
                · rw [List.getElem_set_ne (Ne.symm hja)] at hnbz hnba hnl
                  left; refine ⟨s.nd.cache.val[j]'(by simpa using hj), ?_, hnbz, hnba, l, hnl, htl⟩
                  rw [hcs, hc_val]
                  have hms : (s.nd.cache.val.set at1.val place1)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by simpa using hj)
              · refine Or.inr ⟨fun n hn hnz => ?_, u, hnu.trans hu, htu⟩
                rw [hcs, hc_val] at hn
                rcases mem_set_swap (y := place) hn with rfl | hn'
                · rw [hpl1_addr, ← hpl_addr]; exact hnc place hpl_mem (hpl_addr ▸ haddr_nz)
                · exact hnc n hn' hnz
            case nsUnheldLe =>
              intro u hu; rw [hs'_nd] at hu; rw [hs'_keep.now]; exact hnu_b u hu
            case cacheSpacedLeSince =>
              intro n hn hnz l hl
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self, hpl1_last] at hl; rw [List.getElem_set_self]
                have h1 := hpl_spaced l hl
                rcases hpl1_since with hpeq | hsn
                · rw [hpeq]; exact h1
                · rw [hsn]; exact Nat.le_trans h1 hpl_cf.since_le
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
                exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
            case retransChangedAtLe =>
              rw [hqfin_ret, hs'_keep.now]; exact inv.retransChangedAt_le
            case routersNodup =>
              rw [hs'_nd]; exact hr_nodup1
            case routersEq =>
              intro a; rw [hs'_nd, hqfin_routers]; exact hr_eq1 a
            case routerPlaces =>
              rw [hs'_nd, hqfin_places, hqb_places, hs12_keep.nd_routers]
            case routersFields =>
              rw [hs'_nd, hs'_keep.now]; exact hr_f1
            case destsNodup =>
              rw [hs'_nd]; exact hd_nodup1
            case destsNonmcast =>
              rw [hs'_nd]; exact hd_nm1
            case destNextLt =>
              rw [hs'_nd]; exact inv.dest_next_lt
            case destsEq =>
              intro a; rw [hs'_nd, hqfin_dest]; exact hd_eq1 a
            case varsEq =>
              rw [hqfin_vars, hs'_nd]; exact inv.vars_eq
            case mtuBounds =>
              rw [hs'_nd, hs'_keep.device_mtu]; exact inv.mtu_bounds
            case retransBounds =>
              rw [hs'_nd]; exact inv.retrans_bounds
            case reachableBounds =>
              rw [hs'_nd]; exact inv.reachable_bounds
            case enabledEq =>
              rw [hqfin_enabled, hs'_nd]; exact inv.enabled_eq
            case enabledInv =>
              rw [hs'_nd, hs'_keep.now]; exact inv.enabled_inv
            case rsLen =>
              rw [hqfin_rs, hqfin_ras, hs'_nd, hs'_keep.now]; exact inv.rs_len
            case rsLast =>
              rw [hqfin_rs, hs'_nd, hs'_keep.now]; exact inv.rs_last
            case rsSolicitAt =>
              rw [hqfin_rs, hqfin_ras, hs'_nd]; exact inv.rs_solicit_at
            case rsAsked =>
              rw [hqfin_ras, hs'_nd]; exact inv.rs_asked
            case dueBoundFld =>
              exact hdue'))


end LinkLayerNdCore
