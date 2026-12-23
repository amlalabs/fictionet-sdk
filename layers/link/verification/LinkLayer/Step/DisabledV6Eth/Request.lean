import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Step.DisabledV6Eth.Output
import LinkLayer.Effect.Constants


/-! # Disabled Ethernet proof: Request -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

/-- `MeetsRfc.call` for `DisabledV6EthRel`. -/
theorem disabled_call {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : DisabledV6EthRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      DisabledV6EthRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hq1_at : q1.at now1.val = q1 := by
    cases q1 with | mk arp _ _ _ _ => cases arp; simp only at hclk1; subst hclk1; rfl
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  cases call with
  | Address4 rq =>
    obtain ⟨s2_sh, q2_sh, post_a4⟩ := address4_spec inv1.shadow rq
    let s2 : ArrayLink := withMtu s.device_mtu s2_sh
    obtain ⟨ha4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      address4_withMtu s.device_mtu (shadowLink s1) rq s2_sh post_a4.run
    have hs1_eq : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq] at ha4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    obtain ⟨hstep2, hdis2, hmiss2, hmtu2, hown2, hdups2, hcache2, hrouters2, hona2, hons2, hen2, hrs2⟩ :=
      unshadow_address4 inv1 post_a4.step
    let q2 := unshadowState s.device_mtu.val q2_sh
    have hsh_q2 : shadowState q2 = q2_sh := shadowState_unshadowState hdis2 hmiss2 hmtu2
    have hnow2 : s2.now = s1.now := by
      have h1 := post_a4.inv.clock_eq
      have hst_a4 := post_a4.step
      have h2 : q2_sh.arp = q1.arp := by
        cases rq with
        | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; rw [hst_a4]; split <;> rfl
        | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; rw [hst_a4]; rfl
      have h3 : s2_sh.now.val = s1.now.val := by rw [← h1, h2, hclk1]
      exact UScalar.eq_of_val_eq h3
    have hfresh2 : ∀ ea ∈ q2.arp.table, q2.arp.clock < ea.2 + c.station.timeout := by
      have hst_a4 := post_a4.step
      have h2 : q2.arp = q1.arp := by
        cases rq with
        | Install a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; dsimp only [q2, unshadowState]; rw [hst_a4]; split <;> rfl
        | Withdraw a => simp [_root_.Link.Calls.Step, readAddress4Request] at hst_a4; dsimp only [q2, unshadowState]; rw [hst_a4]; rfl
      rw [h2]; exact inv1.fresh
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]
      have hnb_eq : s2_sh.neighbours = (shadowLink s1).neighbours ∧
          s2_sh.nd = (shadowLink s1).nd ∧ s2_sh.owed_up_len = (shadowLink s1).owed_up_len := by
        cases rq with
        | Install a =>
          have ha := post_a4.run; unfold Link.address4 at ha; dsimp only at ha
          obtain ⟨b, -, ha⟩ := bind_ok_elim ha
          by_cases hb : b = true
          · rw [ite_eq_left hb, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right hb] at ha
            simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at ha
            by_cases hlt : (shadowLink s1).addresses_len < (shadowLink s1).addresses.to_slice.len
            · rw [ite_eq_left hlt] at ha
              obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
              obtain ⟨_, -, ha⟩ := bind_ok_elim ha; rw [ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hlt, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
        | Withdraw a =>
          have ha := post_a4.run; unfold Link.address4 Link.withdraw4 at ha; dsimp only at ha
          obtain ⟨at', -, ha⟩ := bind_ok_elim ha
          by_cases hat : at' = (shadowLink s1).addresses_len
          · rw [ite_eq_left hat, ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
          · rw [ite_eq_right hat] at ha
            simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at ha
            obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
            obtain ⟨_, -, ha⟩ := bind_ok_elim ha; obtain ⟨_, -, ha⟩ := bind_ok_elim ha
            rw [ok.injEq] at ha; subst ha; exact ⟨rfl, rfl, rfl⟩
      exact inv1.cap.frame hnb_eq.1 (congrArg (·.cache) hnb_eq.2.1) (by rw [hnb_eq.2.2])
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢
      cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2 :=
      mk_disabled_inv inv1 rfl hs2_nd
        hdue2 (by rw [hnow2]; exact hlt_max)
        (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        rfl rfl rfl hown2 hdups2 hcache2 hrouters2 hona2 hons2 hen2 hrs2
        (by rw [hsh_s2, hsh_q2]; exact post_a4.inv) hcap2 hfresh2
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change Link.call Mem s now (.Address4 rq) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← Link.address4 Mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [ha4_real, bind_tc_ok]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.address4 (readAddress4Request rq)]) q2 := .snoc hrun_t hstep2
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Address4 rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append]
        cases rq <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append]
        exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s2, es_t ++ [.address4 (readAddress4Request rq)], hcall, ⟨q2, hrun2, hkept2, inv2⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv2 _ _⟩
  | Address rq =>
    have hreq_run : discovery.Link.request Mem s1 s1.now rq = ok s1 := by
      unfold discovery.Link.request
      cases rq with
      | Install addr anyc pref val =>
        dsimp only
        by_cases hlife : (core.option.Option.is_some pref || core.option.Option.is_some val) = true
        · simp only [hlife, ↓reduceIte]
        · have hlf : (core.option.Option.is_some pref || core.option.Option.is_some val) = false :=
            Bool.eq_false_iff.mpr hlife
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          unfold discovery.Link.install
          obtain ⟨hmc, -⟩ := LinkLayerNdCore.is_multicast_spec addr
          rw [inv1.ipv6_disabled_true, Std.bind_ok, hmc, Std.bind_ok]
          simp only [Bool.true_or, ↓reduceIte]
      | Withdraw addr =>
        dsimp only
        unfold discovery.Link.withdraw
        -- `drop_owed_na` is a no-op since `owed_no_nd`, and `withdraw_own` is a no-op since `own_len = 0`
        have hdrop : discovery.Link.drop_owed_na Mem s1 addr = ok s1 := by
          have hloop : ∀ (m : Nat) (k : Usize), k.val ≤ s1.owed_len.val → s1.owed_len.val - k.val = m →
              discovery.Link.drop_owed_na_loop Mem s1 addr 8#usize k =
              ok (s1.medium, s1.receive_limit, s1.device_mtu, s1.address, s1.addresses, s1.addresses_len,
                s1.ipv4_broadcasts, s1.broadcasts_capacity, s1.broadcasts_len, s1.neighbours,
                s1.neighbours_used, s1.neighbour_hint, s1.keep_ms, s1.unreachable_ms, s1.resolution_serial, s1.nd, s1.owed,
                s1.owed_start, s1.owed_len, s1.owed_up, s1.owed_up_start, s1.owed_up_len,
                s1.upward_notices, s1.now, s1.due, s1.arp_due, s1.deferred, s1.last_deferral, s1.prior_deferral) := by
            intro m; induction m with
            | zero =>
              intro k hk hm
              have hge : ¬ (k < s1.owed_len) := fun hlt => by have : k.val < s1.owed_len.val := hlt; omega
              rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_right hge]
            | succ m ih =>
              intro k hk hm
              have hklt : k.val < s1.owed_len.val := by omega
              have hlt : k < s1.owed_len := hklt
              have hlen_le : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le
              have hk8 : k.val < 8 := by omega
              obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s1.owed_start k 8#usize inv1.shadow.owed_start_lt hk8 (by decide)
              have hidx8 : idx.val < 8 := by have h8v : (8#usize).val = 8 := rfl; rw [h8v] at hidxv; omega
              obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s1.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, s1.owed.property]; exact hidx8))
              have hmem : item ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 := by
                have hlt8 : (s1.owed_start.val + k.val) % 8 < s1.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
                have hidx_eq : idx.val = (s1.owed_start.val + k.val) % 8 := by simpa using hidxv
                have hget : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[k.val]? = some item := by
                  simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
                  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
                  rw [ok.injEq] at hitem; rw [hitem]
                exact List.mem_of_getElem? hget
              cases hitem_c : item with
              | Nd out => rw [hitem_c] at hmem; exact absurd hmem (inv1.nd_empty.owed_no_nd out)
              | Arp a =>
                obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
                have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
                rw [discovery.Link.drop_owed_na_loop.eq_1, ite_eq_left hlt, hidx, Std.bind_ok]
                simp only [array_as_ref_eq, Std.bind_ok]
                rw [hitem, Std.bind_ok, hitem_c]
                simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
                exact ih k1 (by omega) (by omega)
          have h8 : s1.owed.to_slice.len = 8#usize :=
            UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.owed.property])
          unfold discovery.Link.drop_owed_na
          simp only [array_as_ref_eq, Std.bind_ok, h8]
          rw [hloop s1.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
          simp only [uncurry_apply_pair]
        have hwo : discovery.Link.withdraw_own Mem s1 addr = ok s1 := by
          unfold discovery.Link.withdraw_own
          obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s1.nd addr (by rw [inv1.nd_empty.own_len_zero]; decide)
          have hpl_eq : pl = s1.nd.own_len := by
            have hle : pl.val ≤ s1.nd.own_len.val := post_pl.le
            have h0v : s1.nd.own_len.val = 0 := by rw [inv1.nd_empty.own_len_zero]; rfl
            exact UScalar.eq_of_val_eq (by omega)
          rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
        rw [hdrop, Std.bind_ok, hwo]
    have hst_req : _root_.Link.Calls.Step c q1 (.request now1.val (readAddressRequest rq) q1.nd.own []) q1 := by
      refine ⟨by rw [hclk1], false, missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val), ?_⟩
      cases rq with
      | Install addr anyc pref val =>
        left
        refine ⟨Or.inl inv1.q_ipv6_disabled, rfl, rfl, ?_⟩
        rw [hq1_at]; cases q1 with | mk _ _ _ nd0 _ => cases nd0; have hm := inv1.q_missed_false; simp only at hm; subst hm; rfl
      | Withdraw addr =>
        right
        refine ⟨by simp [readAddressRequest, _root_.Link.Nd.Host.AddressRequestAllowed, _root_.Link.Nd.Host.without, inv1.nd_empty.q_own_nil]; exact Or.inl ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr⟩,
          trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩
        rw [hq1_at]
        cases q1 with | mk _ _ dups nd0 _ =>
          cases nd0
          have hm := inv1.q_missed_false; have hd := inv1.nd_empty.q_dups_nil
          have hna := inv1.nd_empty.q_owedNa_nil
          simp only [readAddressRequest] at hm hd hna ⊢
          subst hm hd hna
          simp [_root_.Link.Calls.filterAssignedNa]
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s1) := by
      change Link.call Mem s now (.Address rq) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.request Mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hreq_run, bind_tc_ok]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.request now1.val (readAddressRequest rq) q1.nd.own []]) q1 := .snoc hrun_t hst_req
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Address rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by
        rw [List.flatMap_append, ht_a, List.nil_append]
        cases rq <;> rfl)
      (by
        rw [List.flatMap_append, ht_u, List.nil_append]
        exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s1, es_t ++ [.request now1.val (readAddressRequest rq) q1.nd.own []], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          exact Option.some.inj ht'.symm,
      disabled_onTime hrun2 inv1 _ _⟩
  | Confirm cf =>
    have hcf_run : discovery.Link.confirm6 Mem s1 s1.now cf = ok s1 := by
      unfold discovery.Link.confirm6
      rw [inv1.ipv6_disabled_true, Std.bind_ok]; simp only [↓reduceIte]
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s1) := by
      change Link.call Mem s now (.Confirm cf) = _
      unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 Mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hcf_run, bind_tc_ok]
    let a_cf := ip6Of cf.neighbor
    let q2 : _root_.Link.Calls.State :=
      { q1 with nd := { q1.nd with failedUntil := fun x => if x = a_cf then none else q1.nd.failedUntil x } }
    have hst_cf : _root_.Link.Calls.Step c q1 (.confirm now1.val ⟨bytes16 cf.neighbor⟩) q2 := by
      refine ⟨by rw [hclk1], false, missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val), ?_⟩
      left
      refine ⟨a_cf, LinkLayerState.ip6Of_toList cf.neighbor, ?_⟩
      rw [hq1_at]
      have hca := inv1.nd_empty.q_cache_none
      have hm := inv1.q_missed_false
      have hna := inv1.nd_empty.q_owedNa_nil
      have hns := inv1.nd_empty.q_owedNs_nil
      dsimp only [q2]
      cases q1 with | mk arp addrs4 dups nd0 failed4 =>
        cases nd0
        simp only [_root_.Link.Nd.Host.nudStep, _root_.Link.Nd.Host.Confirm.event,
          _root_.Link.Calls.NdState.act,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] at hca hm hna hns ⊢
        have hca_a := hca a_cf
        subst hm hns
        simp [hca_a]
        exact funext fun x => by
          by_cases hx : x = a_cf
          · rw [ite_eq_left hx]; exact hca x
          · rw [ite_eq_right hx]
    have hsh_q2 : StateInv (shadowCfg c) (shadowLink s1) (shadowState q2) :=
      LinkStateFrame.inv_frame inv1.shadow [] [.ndFailedUntil]
        (by frame_same)
        (by frame_same)
        (by
          state_frame_rest
          case ndCooldown =>
            intro addr hnz dl hlt
            dsimp only [shadowState, q2]
            by_cases heq : ip6Of addr = a_cf
            · rw [ite_eq_left heq]
              constructor
              · intro hc; cases hc
              · rintro ⟨row, hmem, haddr, -, -⟩
                exact absurd (haddr.symm.trans (inv1.nd_empty.cache_empty row hmem)) hnz
            · rw [ite_eq_right heq]
              exact inv1.shadow.nd_cooldown addr hnz dl hlt)
    have inv2 : DisabledV6EthInv c s1 q2 :=
      mk_disabled_inv inv1 rfl rfl rfl hlt_max inv1.nd_empty.owed_no_nd
        inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
        inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
        inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
        inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil hsh_q2 inv1.cap inv1.fresh
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.confirm now1.val ⟨bytes16 cf.neighbor⟩]) q2 := .snoc hrun_t hst_cf
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Confirm cf)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Done, s1, es_t ++ [.confirm now1.val ⟨bytes16 cf.neighbor⟩], hcall,
      ⟨q2, hrun2, hkept2, inv2⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2
          exact Option.some.inj ht'.symm),
      disabled_onTime hrun2 inv2 _ _⟩
  | Report addr =>
    have hrep_run : discovery.Link.report Mem s1 addr = ok none := by
      unfold discovery.Link.report
      obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s1.nd addr (by rw [inv1.nd_empty.own_len_zero]; decide)
      have hpl_eq : pl = s1.nd.own_len := by
        have hle : pl.val ≤ s1.nd.own_len.val := post_pl.le
        have h0v : s1.nd.own_len.val = 0 := by rw [inv1.nd_empty.own_len_zero]; rfl
        exact UScalar.eq_of_val_eq (by omega)
      rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
    have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
      change Link.call Mem s now (.Report addr) = _
      unfold Link.call; dsimp only; rw [hadv, Std.bind_ok, hrep_run, Std.bind_ok]
    have hst_rep : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) none) q1 := by
      refine ⟨?_, rfl⟩
      simp [_root_.Link.Calls.State.reportOf, inv1.nd_empty.q_own_nil, inv1.nd_empty.q_dups_nil]
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.queryReport (bytes16 addr) none]) q1 := .snoc hrun_t hst_rep
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call (.Report addr)), .up (.answer fictionet_interface_packets.LinkAnswer.Unreported)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Unreported, s1, es_t ++ [.queryReport (bytes16 addr) none], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv1 _ _⟩
  | Parameters =>
    let router := LinkLayerNdCore.selectedRouter s1.nd
    let p : fictionet_interface_packets.LinkParameters :=
      { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit, router := router }
    have parameters : discovery.Link.parameters Mem s1 = ok p :=
      LinkEffect.parameters_run Mem
        (LinkLayerNdCore.default_router_eq _ (by rw [inv1.nd_empty.router_next_zero]; decide))
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change Link.call Mem s now .Parameters = _
      unfold Link.call
      rw [hadv, Std.bind_ok]
      change (do let lp ← discovery.Link.parameters Mem s1
                 ok (fictionet_interface_packets.LinkAnswer.Parameters lp, s1)) = _
      rw [parameters, bind_tc_ok]
    have hp_eq : readParameters p = q1.nd.vars.parameters (routerOf router) := by
      have hhop : q1.nd.vars.curHopLimit = s1.nd.cur_hop_limit.val :=
        congrArg _root_.Link.Nd.Host.Variables.curHopLimit inv1.shadow.vars_eq
      have hlm : s1.nd.link_mtu = s1.device_mtu := inv1.s_link_mtu
      have hqm : q1.nd.vars.linkMtu = s1.device_mtu.val := inv1.q_link_mtu
      simp only [readParameters_eq, p, _root_.Link.Nd.Host.Variables.parameters, hhop, hlm, hqm]
    have selected := LinkLayerNdCore.selectedRouter_default inv1.shadow
    have hst_p : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨⟨routerOf router, selected, hp_eq⟩, rfl⟩
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (es_t ++ [.queryParameters (readParameters p)]) q1 := .snoc hrun_t hst_p
    have hrun2 := runs_append hrun hrun_es
    have hkept2 := disabled_kept_extend hrun hrun_es hkept
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact List.Forall₂.cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact List.Forall₂.nil)
    exact ⟨.Parameters p, s1, es_t ++ [.queryParameters (readParameters p)], hcall,
      ⟨q1, hrun2, hkept2, inv1⟩,
      (fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · simp at h2; subst h2; cases ht'),
      disabled_onTime hrun2 inv1 _ _⟩

private theorem destination_slot_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination_slot Mem (withMtu mtu s) (.V4 a) = Link.destination_slot Mem s (.V4 a) := by
  simp only [Link.destination_slot]; rfl

private theorem destination_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    Link.destination Mem (withMtu mtu s) (.V4 a) = Link.destination Mem s (.V4 a) := by
  unfold Link.destination; rw [destination_slot_v4_withMtu]

private theorem destination_for_send_v4_withMtu (mtu : U32) (s : ArrayLink) (a : Std.Array U8 4#usize) :
    ∀ o s_sh, Link.destination_for_send Mem (withMtu mtu s) (.V4 a) = ok (o, s_sh) →
      Link.destination_for_send Mem s (.V4 a) = ok (o, { s with neighbour_hint := s_sh.neighbour_hint }) := by
  intro o s_sh h
  unfold Link.destination_for_send at h ⊢
  rw [destination_slot_v4_withMtu] at h
  obtain ⟨dst, slot, hslot, h⟩ := bind_pair_ok_elim h
  rw [hslot, Std.bind_ok]
  simp only [uncurry_apply_pair] at h ⊢
  by_cases hne : (slot != core.num.Usize.MAX) = true
  · rw [ite_eq_left hne] at h ⊢
    obtain ⟨s1_sh, hrem_sh, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    unfold Link.remember_neighbour at hrem_sh ⊢
    simp only [withMtu, array_as_ref_eq, Std.bind_ok] at hrem_sh ⊢
    obtain ⟨nb, hnb, hrem_sh⟩ := bind_ok_elim hrem_sh
    rw [hnb, Std.bind_ok]
    rw [ok.injEq] at hrem_sh; subst hrem_sh
    rw [Std.bind_ok]
  · rw [ite_eq_right hne] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

/-- `MeetsRfc.header` for `DisabledV6EthRel`. -/
private theorem disabled_header_answer {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthRel c s l h) :
    ∃ o, LinkEffect.headerAnswer Mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            DisabledV6EthRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer s hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, DisabledV6EthRel c s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ LinkEffect.headerAnswer Mem s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        DisabledV6EthRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
  have hnever_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal)
      (href : _root_.Link.Calls.SendRefusable c q (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f))
      (now : U64),
      ∃ es, DisabledV6EthRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    intro f href now
    let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
    have hrun' := runs_append hrun (runs_single hst)
    have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
      (xs := [.above (.request rq), .up (.never f)])
      (by rfl)
      (by cases rq.next_hop <;> rfl)
      (by exact List.Forall₂.cons (by cases f <;> rfl) .nil)
      (by exact List.Forall₂.nil)
    exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
      (fun e he t' ht' => by simp at he; subst he; cases ht'),
      disabled_onTime hrun' inv _ _⟩
  cases hhop : rq.next_hop with
  | V6 a =>
    have hdis : LinkEffect.v6DisabledHop s rq.next_hop :=
      ⟨⟨a, hhop⟩, by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [LinkEffect.min_link_mtu_eq]; exact inv.device_mtu_lt⟩
    have ho : LinkEffect.headerAnswer Mem s rq = ok (.Never .LocalNetwork) :=
      (LinkEffect.header_effect Mem s rq _).mpr (.disabledV6 hdis)
    refine ⟨.Never .LocalNetwork, ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
    cases hf
    exact hnever_emit .LocalNetwork (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [readAddress, hhop, a.property], inv.q_ipv6_disabled⟩))) now
  | V4 a =>
    have hnot_dis : ¬ LinkEffect.v6DisabledHop s rq.next_hop := by
      rintro ⟨⟨_, h'⟩, -⟩; rw [hhop] at h'; cases h'
    by_cases hbig : rq.bytes > s.device_mtu
    · have ho : LinkEffect.headerAnswer Mem s rq = ok (.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop))) :=
        (LinkEffect.header_effect Mem s rq _).mpr (.tooLarge hnot_dis (by rw [hhop]; exact hbig))
      refine ⟨.Never (.TooLarge (LinkEffect.sendMtu s rq.next_hop)), ho, (fun _ hc => by cases hc), (fun hc => by cases hc), fun f hf now => ?_⟩
      cases hf
      have hgt : c.deviceMtu < rq.bytes.val := by rw [inv.device_mtu_eq]; exact hbig
      exact hnever_emit (.TooLarge (LinkEffect.sendMtu s rq.next_hop)) (Or.inl ⟨rfl, Or.inl ⟨by simp [readAddress, hhop, a.property], hgt⟩⟩) now
    · -- `rq.bytes ≤ s.device_mtu < 1280 ≤ 1500`: `header` matches `shadowLink s` identically!
      have hle_mtu : rq.bytes.val ≤ s.device_mtu.val := Nat.not_lt.mp hbig
      have hnot_big_sh : ¬ rq.bytes > LinkEffect.sendMtu (shadowLink s) rq.next_hop := by
        rw [hhop]; intro hgt; have : 1500 < rq.bytes.val := hgt; have := inv.device_mtu_lt; omega
      obtain ⟨o, post_h4⟩ := header_v4_spec inv.shadow rq a hhop
      have ho_sh := post_h4.run
      have ho_real : LinkEffect.headerAnswer Mem s rq = ok o := by
        cases (LinkEffect.header_effect Mem (shadowLink s) rq o).mp ho_sh with
        | disabledV6 dis => obtain ⟨⟨_, h'⟩, -⟩ := dis; rw [hhop] at h'; cases h'
        | tooLarge _ big => exact absurd big hnot_big_sh
        | bare _ _ hip => rw [inv.shadow.medium] at hip; cases hip
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ eth hop' send =>
          rw [hhop] at hop'; cases hop'
          have hdest_eq : ∀ res, Link.destination Mem (shadowLink s) (.V4 a) = ok res → Link.destination Mem s (.V4 a) = ok res :=
            fun _ h => by rw [← destination_v4_withMtu 1500#u32 s a]; exact h
          exact (LinkEffect.header_effect Mem s rq o).mpr (.v4 (by rw [hhop]; exact hbig) eth hhop
            (by cases send with
              | resolved d f => exact .resolved (hdest_eq _ d) f
              | failed d f => exact .failed (hdest_eq _ d) f
              | unaddressed d f u => exact .unaddressed (hdest_eq _ d) f u
              | waiting d f u => exact .waiting (hdest_eq _ d) f u))
      refine ⟨o, ho_real, ?_, ?_, ?_⟩
      · intro hd heq; subst heq
        obtain ⟨rfl, hwrap_sh⟩ := post_h4.now_case _ rfl
        refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, ?_⟩
        · intro now out hout_ge hout_eq
          obtain ⟨s'_sh, out', q_step, hwr_sh, hs'_sh_eq, inv'_sh, hlen', hdrop, hstep_sh, hq_eq⟩ :=
            hwrap_sh now out hout_ge hout_eq
          rw [hq_eq] at hstep_sh inv'_sh
          let s' : ArrayLink := { s with neighbour_hint := s'_sh.neighbour_hint }
          have hs'_sh : shadowLink s' = s'_sh := by rw [hs'_sh_eq]; rfl
          have hwr : linkLayer.wrap s now rq out = ok (s', out') := by
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem (shadowLink s) now rq out = _ at hwr_sh
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
            have hm_eth : s.medium = .Ethernet := inv.shadow.medium
            have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
            have hsh_eth : { shadowLink s with medium := Medium.Ethernet } = shadowLink s := by
              change withMtu 1500#u32 { s with medium := Medium.Ethernet } = withMtu 1500#u32 s; rw [hs_eth]
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at hwr_sh ⊢
            rw [show (shadowLink s).medium = .Ethernet from hm_eth] at hwr_sh
            rw [hm_eth]
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hsh_eth, hhop, Std.bind_ok] at hwr_sh ⊢
            obtain ⟨odst, s1_sh, hdst, hwr_sh⟩ := bind_pair_ok_elim hwr_sh
            have hdst_real : Link.destination_for_send Mem s (.V4 a) =
                ok (odst, { s with neighbour_hint := s1_sh.neighbour_hint }) :=
              destination_for_send_v4_withMtu 1500#u32 s a odst s1_sh hdst
            rw [hdst_real, Std.bind_ok]
            simp only [uncurry_apply_pair] at hwr_sh ⊢
            cases odst with
            | none =>
              rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
            | some dst =>
              have h1m_eth : s1_sh.medium = .Ethernet := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; exact hm_eth
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; exact hm_eth
              have hs1_sh_eth : { s1_sh with medium := Medium.Ethernet } = s1_sh := by
                cases s1_sh; simp only at h1m_eth ⊢; rw [h1m_eth]
              have hs1_eth : { { s with neighbour_hint := s1_sh.neighbour_hint } with medium := Medium.Ethernet } =
                  { s with neighbour_hint := s1_sh.neighbour_hint } := by
                cases s; simp only at hm_eth ⊢; rw [hm_eth]
              unfold Link.wrap_resolved at hwr_sh ⊢
              rw [h1m_eth] at hwr_sh
              dsimp only at hwr_sh ⊢
              rw [hm_eth]
              simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                hs1_eth, hs1_sh_eth, hhop] at hwr_sh ⊢
              obtain ⟨et, het, hwr_sh⟩ := bind_ok_elim hwr_sh; rw [het, Std.bind_ok]
              obtain ⟨out1, hout1, hwr_sh⟩ := bind_ok_elim hwr_sh
              have haddr_eq : s1_sh.address = s.address := by
                unfold Link.destination_for_send at hdst
                obtain ⟨_, slot, -, hdst⟩ := bind_pair_ok_elim hdst
                split_ifs at hdst
                · obtain ⟨s2, hrem, hdst⟩ := bind_ok_elim hdst
                  rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]
                  unfold Link.remember_neighbour at hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  obtain ⟨_, -, hrem⟩ := bind_ok_elim hrem
                  rw [ok.injEq] at hrem; rw [← hrem]; rfl
                · rw [ok.injEq, Prod.mk.injEq] at hdst; rw [← hdst.2]; rfl
              rw [haddr_eq] at hout1
              rw [hout1, Std.bind_ok]
              rw [ok.injEq, Prod.mk.injEq] at hwr_sh; rcases hwr_sh with ⟨rfl, rfl⟩; rfl
          have inv' : DisabledV6EthInv c s' q :=
            mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
              inv.q_link_mtu inv.q_ipv6_disabled inv.q_missed_false
              inv.nd_empty.q_own_nil inv.nd_empty.q_dups_nil inv.nd_empty.q_cache_none
              inv.nd_empty.q_routers_none inv.nd_empty.q_owedNa_nil inv.nd_empty.q_owedNs_nil
              inv.nd_empty.q_enabled_none inv.nd_empty.q_rs_nil
              (by rw [hs'_sh]; exact inv'_sh) inv.cap inv.fresh
          have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
            rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
            change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
            rw [hlen']; rw [h14] at hout_ge hout_eq; omega
          let ev := _root_.Link.Calls.Ev.station (.send
            ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
            ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
          have hstep : _root_.Link.Calls.Step c q ev q := by
            obtain ⟨_, _, hs_sh, -⟩ := LinkStep.station_iff.mp hstep_sh
            obtain ⟨hhrd, dst, src, hsrc, hres, -, ⟨hgrp, hllc, htyp, hnt, hvid, hpad⟩, hzp⟩ := hs_sh.1
            have hbytes_le : ((out.val.drop 14).map _root_.Link.ofWire).length ≤ c.station.deviceMtu := by
              rw [List.length_map, List.length_drop, inv.station_device_mtu_eq]
              change out.length - 14 ≤ s.device_mtu.val
              rw [h14] at hout_eq; omega
            refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline,
              { station := ⟨⟨hhrd, dst, src, hsrc, hres, hbytes_le, ⟨hgrp, hllc, ?_, hnt, hvid, hpad⟩, hzp⟩, rfl⟩,
                missed := rfl, next := by cases q; rfl,
                ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv.shadow.bareIp_false }⟩
            intro et d hbody
            obtain ⟨hmin, hlt, -⟩ := htyp et d hbody
            cases hbody; exact ⟨hmin, hlt, hbytes_le⟩
          have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q := runs_single hstep
          have hrun' := runs_append hrun hrun_es
          have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
              (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
            rw [pad_map_ofWire, h60]; have : out'.val.length = out.length := hlen'; rw [this]
          have hkept' := disabled_kept_extend hrun hrun_es hkept
            (xs := [.above (.unit rq (out.val.drop HEADER.val)), .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
            (by rfl)
            (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf, hhop, h14])
            (by exact List.Forall₂.nil)
            (by exact List.Forall₂.cons (by simp [_root_.Link.Calls.linkReading, hpad_eq]) .nil)
          exact ⟨s', out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
            ⟨q, hrun', hkept', inv'⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabled_onTime hrun' inv' _ _⟩
        · intro f selected
          refine ⟨f, by cases selected <;> rfl, fun now => ?_⟩
          let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
          have hst : _root_.Link.Calls.Step c q ev q := rfl
          have hrun' := runs_append hrun (runs_single hst)
          have hkept' := disabled_kept_extend hrun (runs_single hst) hkept
            (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
            (by rfl)
            (by cases rq.next_hop <;> rfl)
            (by exact List.Forall₂.cons (by cases f <;> rfl) .nil)
            (by exact List.Forall₂.cons rfl .nil)
          exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
            (fun e he t' ht' => by simp at he; subst he; cases ht'),
            disabled_onTime hrun' inv _ _⟩
      · intro hlat now s' hwant hguard
        subst hlat
        obtain ⟨sourceGroup, sourceFailure⟩ := LinkLayerTop.later_v4_guards inv.shadow rq a hhop ho_sh
        obtain ⟨hcond, hne_max, hne_14, hnot⟩ := post_h4.later_case rfl
        let now1 : U64 := if callNow now > s.now then callNow now else s.now
        let s1 : ArrayLink := { s with now := now1 }
        have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
        have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
        have hlt_max : now1.val < U64.max := by
          have h1 := inv.now_lt_max
          have h2 : min now.val (U64.max - 1) < U64.max := by have := u64_max_nat; omega
          omega
        have hm_eth : s.medium = .Ethernet := inv.shadow.medium
        have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
        let target := core.num.U32.from_be_bytes a
        have hres4 : Link.resolve4 Mem s1 s1.now target = ok s' := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
          rw [hm_eth] at hwant
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, advance_spec, Std.bind_ok, hhop, lift] at hwant
          have hs1_eth : { s1 with medium := Medium.Ethernet } = s1 := by
            cases s; simp only [s1] at hm_eth ⊢; rw [hm_eth]
          change Link.resolve4 Mem { s1 with medium := Medium.Ethernet } s1.now target = ok s' at hwant
          rw [hs1_eth] at hwant
          exact hwant
        have inv1_sh : StateInv (shadowCfg c) (shadowLink s1) (shadowState (q.at now1.val)) := inv.shadow.tick now1 hle
        have unicast : Link.arp_group4 Mem (shadowLink s1) target = ok false := by
          have first := arp_group4_matches_station (shadowLink s) (shadowCfg c).station inv.shadow.station_broadcasts target
          have second := arp_group4_matches_station (shadowLink s1) (shadowCfg c).station inv1_sh.station_broadcasts target
          exact second.trans (first.symm.trans sourceGroup)
        have fresh4 : Link.failed4 Mem (shadowLink s1) (shadowLink s1).now target = ok false := by
          obtain ⟨before, original, reflected⟩ := failed4_read_at (shadowLink s) (shadowLink s).now target
          rw [sourceFailure, ok.injEq] at original
          obtain ⟨read, result, witnessed⟩ := failed4_read_at (shadowLink s1) (shadowLink s1).now target
          cases read with
          | false => exact result
          | true =>
            obtain ⟨row, member, empty, address, live⟩ := witnessed.mp rfl
            have earlier := reflected.mpr ⟨row, member, empty, address, Nat.lt_of_le_of_lt hle live⟩
            rw [← original] at earlier; cases earlier
        have hcond1 : (shadowLink s1).addresses_len.val > 0 := hcond
        have hnot1 : ∀ n ∈ (shadowLink s1).neighbours.val, n.address = target →
            ¬ (n.kept = .Resolved ∧ (shadowLink s1).now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_sh, post_r4⟩ := resolve4_spec inv1_sh target
        obtain ⟨hr4_sh, hd', hnd', hdue', ho', hos', hol'⟩ := resolve4_withMtu 1500#u32 s1 s1.now target s' hres4
        have hs'_sh_eq : s'_sh = shadowLink s' := ok.injEq.mp (post_r4.run.symm.trans hr4_sh)
        subst hs'_sh_eq
        have progress := post_r4.scheduled hcond1 unicast fresh4 hnot1
        have hwake_of_arp : ∀ (st : ArrayLink),
            (st.arp_due.val < U64.max ∨ 0 < st.owed_up_len.val) → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st hlt
          apply LinkEffect.wake_ne_max_of_plain Mem st
          unfold LinkEffect.plainWake
          split
          · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
          · rename_i noOutput
            have noUpper : ¬ 0 < st.owed_up_len.val := fun positive => by
              apply noOutput
              have count : st.owed_up_len > 0#usize := positive
              rw [decide_eq_true count, Bool.or_true]
            have deadline : st.arp_due.val < U64.max := hlt.resolve_right noUpper
            split <;> rename_i hc
            · omega
            · have : st.due.val ≤ st.arp_due.val := by have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h; omega
              omega
        have wakeNow : s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val :=
          progress.elim Or.inr (fun scheduled => Or.inl scheduled.1)
        refine ⟨Or.inl (hwake_of_arp s' wakeNow), ?_⟩
        intro s'' hprep
        have hs'_now : s'.now = now1 := congrArg (·.now) post_r4.frame
        have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
        rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
        change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
        have hnot_gt : ¬ (callNow s'.now > s'.now) := not_callNow_gt (Nat.min_le_left _ _)
        have hadv' : Link.advance Mem s' s'.now = ok s' := by rw [advance_spec]; simp only [hnot_gt, ↓reduceIte]
        have hnot_due' : ¬ (s'.now >= s'.due) := by
          rw [hs'_now, hdue', inv.nd_empty.due_max]
          intro hge
          have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
          rw [u64_max_val] at hge'; omega
        have hno_nd' : ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 := by
          rw [ho', hos', hol']; exact inv.nd_empty.owed_no_nd
        have hpr' : LinkEffect.PreparePrune Mem s' s'.now s' := by
          by_cases hpos_o : s'.owed_len > 0#usize
          · exact .owed hpos_o (prune_owed_noop hnot_due' post_r4.inv.owed_start_lt post_r4.inv.owed_len_le hno_nd')
          · exact .empty hpos_o
        have hsettle' : LinkEffect.PrepareSettle Mem s' s'.now s' s' s' :=
          { advance := hadv', timers := .early hnot_due', prune := hpr' }
        have hrun_p := (LinkEffect.prepare_effect Mem s' s'.now none s'').mp hprep
        by_cases hheld' : LinkEffect.deferredAt s'.deferred s'.now = true
        · obtain ⟨-, held⟩ := hrun_p.held_of hsettle' hheld'
          rw [held.eq_of_not_due hnot_due']
          exact hwake_of_arp s' wakeNow
        have hdef' : LinkEffect.deferredAt s'.deferred s'.now = false := by simpa using hheld'
        have h0_o := hrun_p.owed_len_of_none hsettle' hdef'
        cases hrun_p.idle_of hsettle' hdef' h0_o hnot_due' with
        | quiet _ =>
          exact hwake_of_arp s' wakeNow
        | request hge_arp hreq =>
          obtain ⟨hreq_sh, -, -, -, -, -, -⟩ := request_header_withMtu 1500#u32 s' none s'' hreq
          have hup_le := request_header_upward_length_le post_r4.inv hreq_sh
          have hup_le' : s'.owed_up_len.val ≤ s''.owed_up_len.val := hup_le
          rcases progress with hup_pos | ⟨harp_lt, hpost⟩
          · have hup_pos' : 0 < s'.owed_up_len.val := hup_pos
            exact hwake_of_arp s'' (Or.inr (by omega))
          · have hge_a : s'.arp_due.val ≤ s'.now.val := by
              have : ¬ (s'.now.val < s'.arp_due.val) := fun h => hge_arp h
              omega
            have hcond3 : (shadowLink s').addresses_len.val > 0 ∧
                ((∃ n ∈ (shadowLink s').neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
                  ((shadowLink s').now.val ≥ U64.max - 1 ∧
                    Link.free_place Mem (shadowLink s') (shadowLink s').now = ok 8#usize)) := by
              obtain ⟨hpos, hunres | ⟨capacity, hfp8, hlt_m1⟩⟩ := hpost
              · exact ⟨hpos, Or.inl hunres⟩
              · refine ⟨hpos, Or.inr ⟨?_, ?_⟩⟩
                · change s'.now.val ≥ U64.max - 1
                  by_contra hlt_n
                  have h1 : (shadowLink s').now.val < U64.max - 1 := by change s'.now.val < U64.max - 1; omega
                  have h2 : s'.now.val < s'.arp_due.val := hlt_m1 h1
                  omega
                · obtain ⟨index, read, bound, reusable, _⟩ := free_place_spec (shadowLink s') (shadowLink s').now
                  have atEnd : index.val = 8 := by
                    by_contra smaller
                    obtain ⟨row, found, eligible⟩ := reusable (by omega)
                    have member := List.mem_of_getElem? found
                    have hnow_eq : (shadowLink s').now = (shadowLink s1).now := congrArg (·.now) post_r4.frame
                    rw [hnow_eq] at eligible
                    rcases eligible with freshSlot | old
                    · exact (capacity row member).1 freshSlot
                    · exact (capacity row member).2 old
                  have eight : index = 8#usize := UScalar.eq_of_val_eq atEnd
                  rwa [eight] at read
            have hbusy_r := request_header_busy_of_resolve4 post_r4.inv harp_lt hreq_sh hcond3
            exact hwake_of_arp s'' hbusy_r
      · intro f hf now
        subst hf
        have hdest_v4_cases : ∃ hnone : Link.destination Mem (shadowLink s) (.V4 a) = ok none,
            (∃ row ∈ (shadowLink s).neighbours.val, row.kept = .Empty ∧
              row.address = core.num.U32.from_be_bytes a ∧ (shadowLink s).now.val < row.until.val) ∨
            (shadowLink s).addresses_len = 0#usize := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, LinkEffect.min_link_mtu_eq] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with
            | failed hnone hfail =>
              obtain ⟨b_f, hread_f, hrefl_f⟩ := resolution_failed4_read (shadowLink s) a
              rw [hfail, ok.injEq] at hread_f; subst b_f
              exact ⟨hnone, Or.inl (hrefl_f.mp rfl)⟩
            | unaddressed hnone _ hzero =>
              exact ⟨hnone, Or.inr hzero⟩
        have hf_eq : f = .LocalNetwork := by
          cases (LinkEffect.header_effect Mem (shadowLink s) rq (.Never f)).mp ho_sh with
          | disabledV6 dis => have hdis := dis.2; simp [shadowLink, withMtu, LinkEffect.min_link_mtu_eq] at hdis
          | tooLarge _ big => exact absurd big hnot_big_sh
          | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
          | v4 _ _ hop' send =>
            rw [hhop] at hop'; cases hop'
            cases send with
            | failed _ _ => rfl
            | unaddressed _ _ _ => rfl
        subst hf_eq
        obtain ⟨hnone, heligible⟩ := hdest_v4_cases
        obtain ⟨hne_bc, hne_mc, hnot_held⟩ :=
          destination_v4_none_spec (shadowLink s) a inv.shadow.nb_nodup
            inv.shadow.nb_used_bound inv.shadow.nb_hint_valid hnone
        obtain ⟨esU, q1_sh, post_u⟩ :=
          inv.shadow.forget_unkept (core.num.U32.from_be_bytes a)
            (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) inv.fresh
        have hnd_u : q1_sh.nd = (shadowState q).nd := post_u.nd_eq
        have hou_u : q1_sh.nd.owedUp = q.nd.owedUp := by rw [hnd_u]; rfl
        obtain ⟨esU', hrun_u, hb_u, ha_u, hu_u, hd_u, ht_u⟩ :=
          project_arp_runs (c := c) inv.shadow.bareIp_false inv.q_ipv6_disabled inv.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).up_nil)
            (fun e he => Or.inl (post_u.quiet e he).below_nil)
            (fun e he => Or.inl (post_u.quiet e he).down_nil)
            (by rw [hou_u, List.drop_length]; simp)
            post_u.runs
        let q1 : _root_.Link.Calls.State := { q1_sh with nd := { q.nd with owedUp := q1_sh.nd.owedUp } }
        have hq1_nd : q1.nd = q.nd := by dsimp only [q1]; rw [hou_u]
        have hq1_sh : shadowState q1 = q1_sh := by
          cases q1_sh with | mk arp addrs4 dups nd0 failed4 =>
            dsimp only [shadowState, q1] at hnd_u ⊢
            congr 1; rw [hnd_u]
        have hdups1 : q1.dups = [] := by
          dsimp only [q1]
          cases hd : q1_sh.dups with
          | nil => rfl
          | cons p _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_u.inv.dups_mem p.1).mp ⟨p.2, by rw [hd]; exact List.mem_cons_self⟩
            simp [shadowLink, withMtu, inv.nd_empty.own_len_zero] at ho
        have inv1 : DisabledV6EthInv c s q1 :=
          mk_disabled_inv inv rfl rfl rfl inv.now_lt_max inv.nd_empty.owed_no_nd
            (by rw [hq1_nd]; exact inv.q_link_mtu)
            (by rw [hq1_nd]; exact inv.q_ipv6_disabled)
            (by rw [hq1_nd]; exact inv.q_missed_false)
            (by rw [hq1_nd]; exact inv.nd_empty.q_own_nil) hdups1
            (by rw [hq1_nd]; exact inv.nd_empty.q_cache_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_routers_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_owedNa_nil)
            (by rw [hq1_nd]; exact inv.nd_empty.q_owedNs_nil)
            (by rw [hq1_nd]; exact inv.nd_empty.q_enabled_none)
            (by rw [hq1_nd]; exact inv.nd_empty.q_rs_nil)
            (by rw [hq1_sh]; exact post_u.inv) inv.cap post_u.fresh
        have hbytes_a := bytes4_from_be_bytes a
        have hno_tbl : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
            ea.1.spa = a.val.map _root_.Link.ofWire := by
          rintro ⟨ea, hea, -, hspa⟩
          exact post_u.spa_ne ea hea (by rw [hspa, hbytes_a])
        have hpermitted : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
          rcases heligible with hlive | hzero
          · right
            rw [← hbytes_a]
            exact (post_u.inv.arp_coolingDown_iff _).mpr hlive
          · left
            change q1_sh.addrs4 = []
            simp [post_u.inv.addrs4_eq, hzero]
        have href : _root_.Link.Calls.SendRefusable c q1 (readAddress rq.next_hop) rq.bytes.val .localNetwork := by
          rw [hhop]
          exact Or.inr (Or.inl ⟨rfl, by simp [readAddress, a.property], hne_bc, hne_mc, hno_tbl, hpermitted⟩)
        let ev := _root_.Link.Calls.Ev.sendRefused (readAddress rq.next_hop) rq.bytes.val .localNetwork
        have hst : _root_.Link.Calls.Step c q1 ev q1 := ⟨href, rfl⟩
        have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (esU' ++ [ev]) q1 :=
          .snoc hrun_u hst
        have hrun' := runs_append hrun hrun_es
        have hb_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).below = [] := by
          rw [hb_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).below_nil
        have hd_u_nil : esU'.flatMap (_root_.Link.Calls.rfc c).down = [] := by
          rw [hd_u]; exact List.flatMap_eq_nil_iff.mpr fun e he => (post_u.quiet e he).down_nil
        have hkept' := disabled_kept_extend hrun hrun_es hkept
          (xs := [.above (.request rq), .up (.never .LocalNetwork)])
          (by rw [List.flatMap_append, hb_u_nil]; rfl)
          (by rw [List.flatMap_append, ha_u]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress, _root_.Link.Calls.linkAddressOf, hhop])
          (by rw [List.flatMap_append, hu_u]; exact List.Forall₂.cons rfl .nil)
          (by rw [List.flatMap_append, hd_u_nil]; exact List.Forall₂.nil)
        exact ⟨esU' ++ [ev], ⟨q1, hrun', hkept', inv1⟩,
          (fun e he t' ht' => by
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨e0, he0, hte0⟩ := ht_u e h1
              rw [hte0, (post_u.quiet e0 he0).time_eq] at ht'; cases ht'
            · simp at h2; subst h2; cases ht'),
          disabled_onTime hrun' inv1 _ _⟩


theorem disabled_header {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthRel c s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ DisabledV6EthRel c prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            DisabledV6EthRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, DisabledV6EthRel c prepared (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        DisabledV6EthRel c prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨answer, readAnswer, _⟩ := disabled_header_answer rq hrel
  have read := (LinkEffect.header_effect Mem s rq answer).mp readAnswer
  obtain ⟨q, runs, kept, inv⟩ := hrel
  have shadowCoherent := LinkLayerArp.LinkCoherent.of_stateInv inv.shadow
  have initial : LinkLayerArp.LinkCoherent s :=
    ⟨shadowCoherent.used_le, shadowCoherent.tail_empty, shadowCoherent.hint_valid⟩
  obtain ⟨prepared, actual, repeated, frame, coh⟩ :=
    LinkLayerArp.header_from_run_stable s rq initial answer read
  have related : DisabledV6EthRel c prepared l h := by
    refine ⟨q, runs, kept, ?_⟩
    have shadowFrame : shadowLink prepared =
        { shadowLink s with neighbour_hint := prepared.neighbour_hint } := by
      conv_lhs => rw [frame]
      rfl
    have shadowCoherent' : LinkLayerArp.LinkCoherent (shadowLink prepared) :=
      ⟨coh.used_le, coh.tail_empty, coh.hint_valid⟩
    have shadow : StateInv (shadowCfg c) (shadowLink prepared) (shadowState q) := by
      rw [shadowFrame]
      exact LinkLayerArp.stateInv_with_hint inv.shadow _ (by rwa [← shadowFrame])
    rw [frame] at shadow ⊢
    refine { inv with shadow, nd_empty := ?_ }
    cases inv.nd_empty
    constructor <;> assumption
  obtain ⟨answer', returned, nowCase, laterCase, neverCase⟩ := disabled_header_answer rq related
  have same := LinkEffect.header_answer_of_ok Mem prepared prepared rq answer repeated
  rw [same, ok.injEq] at returned
  subst answer'
  refine ⟨answer, prepared, actual, related, repeated, nowCase, ?_, neverCase⟩
  intro later now wanted want condition
  have leave := LinkEffect.header_without_destination Mem s rq answer read (by
    intro hd h
    rw [later] at h
    cases h)
  rw [leave, ok.injEq, Prod.mk.injEq] at actual
  obtain ⟨-, rfl⟩ := actual
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok Mem wanted waiting rq .Later checked)

end LinkLayerDisabledV6Eth
