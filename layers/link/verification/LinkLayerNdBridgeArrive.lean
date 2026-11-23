import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerNdRecv
import LinkLayerNdBridgeBase
import LinkLayerEthArrive
import LinkLayerProgress
import LinkStationSend
import LinkNdHostRfc
import LinkRfc
import RfcFormLinkCalls
import LayerRfc

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

Bridges `LinkLayerNdCore`, `LinkLayerNdWire`, `LinkLayerNdRecv`, `LinkLayerArp`,
`LinkLayerEthArrive`, and `LinkLayerProgress` into the 7 clean exported theorems
consumed by `LinkLayerTop`:

1. `ndRecvDeps`: instantiates all 17 fields of `LinkLayerNdRecv.NdRecvDeps`.
2. `request_top_spec`: `discovery.Link.request` with `CleanAt` preservation.
3. `confirm6_top_spec`: `discovery.Link.confirm6` with `CleanAt` preservation.
4. `timers_top_spec`: `discovery.Link.timers` (for `s.due ≤ s.now`) with `CleanAt` preservation.
5. `prune_owed_top_spec`: `discovery.Link.prune_owed` with `CleanAt` and post-prune invariants.
6. `resolve6_top_spec`: `discovery.Link.resolve6` with `CleanAt`, `Busy`, and `wake ≠ U64.max`.
7. `arrive_dispatch_top_spec`: `linkTakes.arrive` with `CleanAt` and `Owes` on full queues. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerEthArrive LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge
/-! ## Section 7: `arrive_dispatch_top_spec` (`CleanAt` + `Owes` on full queues) -/

/-- `Eth.Receives b (.ok f1)` and `Eth.Receives b (.ok f2)` determine `f1 = f2`. -/
private theorem eth_receives_ok_det {b : _root_.Link.Bytes} {f1 f2 : _root_.Link.Eth.Frame}
    (h1 : _root_.Link.Eth.Receives b (.ok f1)) (h2 : _root_.Link.Eth.Receives b (.ok f2)) :
    f1 = f2 := by
  obtain ⟨lim1, enf1, hd1⟩ := h1
  obtain ⟨lim2, enf2, hd2⟩ := h2
  unfold _root_.Link.Eth.decodeFor at hd1 hd2
  split_ifs at hd1 hd2 <;> simp_all

/-- Every `Owed` item has a valid frame length `Link.owed_len_of Mem o = ok len`. -/
private theorem owed_len_of_ok (o : Owed) : ∃ len : Usize, Link.owed_len_of Mem o = ok len := by
  unfold Link.owed_len_of
  cases o with
  | Arp _ => exact ⟨MIN_FRAME, rfl⟩
  | Nd out =>
    unfold ndwire.packet_len
    have hopt : ∃ op : Usize, (match out.option with
        | .Nothing => ok 0#usize | .Source => ok 8#usize | .Target => ok 8#usize) = ok op ∧ op.val ≤ 8 := by
      cases out.option <;> exact ⟨_, rfl, by decide⟩
    have hfix : ∃ fl : Usize, ndwire.fixed_len out.header = ok fl ∧ fl.val ≤ 40 := by
      unfold ndwire.fixed_len; cases out.header <;> exact ⟨_, rfl, by decide⟩
    obtain ⟨op, hop, hop_le⟩ := hopt
    obtain ⟨fl, hfl, hfl_le⟩ := hfix
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := fl) (by simp [ndwire.IPV6_HEADER]; scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := op) (by have : i1.val = 40 + fl.val := (by simpa [ndwire.IPV6_HEADER] using hi1v); scalar_tac))
    obtain ⟨i3, hi3, -⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := i2)
        (by have : i2.val = i1.val + op.val := by simpa using hi2v
            have : i1.val = 40 + fl.val := by simpa [ndwire.IPV6_HEADER] using hi1v
            simp [HEADER]; scalar_tac))
    refine ⟨i3, ?_⟩
    cases ho : out.option <;> simp only [ho, ok.injEq] at hop <;> subst hop <;>
      simp only [ho, Std.bind_ok, bind_tc_ok, hfl, hi1, hi2, hi3]

/-- `finish_apply6` leaves `owed_up_len` unchanged and does not increase `owed_len`. -/
private theorem finish_apply6_owed_le (s0 : ArrayLink) (p : nd.Neighbour6) (pl0 : Usize)
    (hol : s0.nd.own_len.val ≤ 4) (hos : s0.owed_start.val < 8) (hole : s0.owed_len.val ≤ 8)
    (hpl0 : pl0.val < 8) (s_out : ArrayLink)
    (hf : discovery.Link.finish_apply6 Mem s0 s0.now pl0 p = ok s_out) :
    s_out.owed_up_len = s0.owed_up_len ∧ s_out.owed_len.val ≤ s0.owed_len.val := by
  unfold discovery.Link.finish_apply6 at hf
  obtain ⟨as0, has0⟩ := assigned_source_pure s0.nd hol
  have hd_nt : decide (¬ true = true) = false := by decide
  have hd_nf : decide (¬ false = true) = true := by decide
  have hd_nT : decide (¬ True) = false := by decide
  have hd_nF : decide (¬ False) = true := by decide
  have htail_none : ∀ (e : nd.Entry) (i1 i2 : U64) (i3 : U8),
      (do
        let (s2, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s0.nd.cache
        let s3 ← s2.update pl0 { address := p.address, entry := e, since := i1, deadline := i2, sent := i3, want_ns := nd.Solicit.Nothing, last_ns := p.last_ns }
        let self2 ← Link.schedule Mem
          { medium := s0.medium, address := s0.address, addresses := s0.addresses, addresses_len := s0.addresses_len,
            neighbours := s0.neighbours, keep_ms := s0.keep_ms,
            nd :=
              { own := s0.nd.own, own_len := s0.nd.own_len, cache := as_mut_back s3, routers := s0.nd.routers,
                base_reachable_ms := s0.nd.base_reachable_ms, reachable_ms := s0.nd.reachable_ms,
                retrans_ms := s0.nd.retrans_ms, cur_hop_limit := s0.nd.cur_hop_limit,
                link_mtu := s0.nd.link_mtu, dad_transmits := s0.nd.dad_transmits,
                loopback := s0.nd.loopback, solicitations := s0.nd.solicitations,
                solicit_at := s0.nd.solicit_at, seed := s0.nd.seed, generation := s0.nd.generation,
                dests := s0.nd.dests, enabled := s0.nd.enabled, enabled_at := s0.nd.enabled_at,
                rs_delay := s0.nd.rs_delay, last_rs := s0.nd.last_rs, ns_unheld := s0.nd.ns_unheld,
                dest_next := s0.nd.dest_next },
            owed := s0.owed, owed_start := s0.owed_start, owed_len := s0.owed_len,
            owed_up := s0.owed_up, owed_up_start := s0.owed_up_start, owed_up_len := s0.owed_up_len,
            now := s0.now, due := s0.due, unheld_since := s0.unheld_since, arp_due := s0.arp_due } i2
        discovery.Link.resolve_owed_na Mem self2 s0.now p.address e) = ok s_out →
      s_out.owed_up_len = s0.owed_up_len ∧ s_out.owed_len.val ≤ s0.owed_len.val := by
    intro e i1 i2 i3 hch
    obtain ⟨⟨s2, ab⟩, -, hch⟩ := result_bind_eq_ok hch
    obtain ⟨s3, -, hch⟩ := result_bind_eq_ok hch
    obtain ⟨self2, hsch, hch⟩ := result_bind_eq_ok hch
    rw [schedule_spec, ok.injEq] at hsch
    have hs2_now : self2.now = s0.now := by rw [← hsch]
    have hs2_os : self2.owed_start.val < 8 := by rw [← hsch]; exact hos
    have hs2_ol : self2.owed_len.val ≤ 8 := by rw [← hsch]; exact hole
    obtain ⟨so, hso, hso_eq, -, hso_len⟩ := resolve_owed_na_pure self2 p.address e hs2_os hs2_ol
    rw [← hs2_now] at hch
    rw [hso, ok.injEq] at hch; subst hch
    exact ⟨by rw [hso_eq, ← hsch], by rw [← hsch] at hso_len; exact hso_len⟩
  have htail_sol : ∀ (s1 : nd.Solicit) (e : nd.Entry) (i1 i2 : U64) (i3 : U8),
      (do
        let (s2, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s0.nd.cache
        let s3 ← s2.update pl0 { address := p.address, entry := e, since := i1, deadline := i2, sent := i3, want_ns := s1, last_ns := p.last_ns }
        let self1 ← Link.schedule Mem
          { medium := s0.medium, address := s0.address, addresses := s0.addresses, addresses_len := s0.addresses_len,
            neighbours := s0.neighbours, keep_ms := s0.keep_ms,
            nd :=
              { own := s0.nd.own, own_len := s0.nd.own_len, cache := as_mut_back s3, routers := s0.nd.routers,
                base_reachable_ms := s0.nd.base_reachable_ms, reachable_ms := s0.nd.reachable_ms,
                retrans_ms := s0.nd.retrans_ms, cur_hop_limit := s0.nd.cur_hop_limit,
                link_mtu := s0.nd.link_mtu, dad_transmits := s0.nd.dad_transmits,
                loopback := s0.nd.loopback, solicitations := s0.nd.solicitations,
                solicit_at := s0.nd.solicit_at, seed := s0.nd.seed, generation := s0.nd.generation,
                dests := s0.nd.dests, enabled := s0.nd.enabled, enabled_at := s0.nd.enabled_at,
                rs_delay := s0.nd.rs_delay, last_rs := s0.nd.last_rs, ns_unheld := s0.nd.ns_unheld,
                dest_next := s0.nd.dest_next },
            owed := s0.owed, owed_start := s0.owed_start, owed_len := s0.owed_len,
            owed_up := s0.owed_up, owed_up_start := s0.owed_up_start, owed_up_len := s0.owed_up_len,
            now := s0.now, due := s0.due, unheld_since := s0.unheld_since, arp_due := s0.arp_due } i2
        let self2 ← do let i4 ← discovery.Link.ns_ready_at Mem self1 p.last_ns; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s0.now p.address e) = ok s_out →
      s_out.owed_up_len = s0.owed_up_len ∧ s_out.owed_len.val ≤ s0.owed_len.val := by
    intro s1 e i1 i2 i3 hch
    obtain ⟨⟨s2, ab⟩, -, hch⟩ := result_bind_eq_ok hch
    obtain ⟨s3, -, hch⟩ := result_bind_eq_ok hch
    obtain ⟨self1, hsch1, hch⟩ := result_bind_eq_ok hch
    rw [schedule_spec, ok.injEq] at hsch1
    obtain ⟨self2, hsch2, hch⟩ := result_bind_eq_ok hch
    obtain ⟨i4, -, hsch2⟩ := result_bind_eq_ok hsch2
    obtain ⟨i5, -, hsch2⟩ := result_bind_eq_ok hsch2
    rw [schedule_spec, ok.injEq] at hsch2
    have hs2_now : self2.now = s0.now := by rw [← hsch2, ← hsch1]
    have hs2_os : self2.owed_start.val < 8 := by rw [← hsch2, ← hsch1]; exact hos
    have hs2_ol : self2.owed_len.val ≤ 8 := by rw [← hsch2, ← hsch1]; exact hole
    obtain ⟨so, hso, hso_eq, -, hso_len⟩ := resolve_owed_na_pure self2 p.address e hs2_os hs2_ol
    rw [← hs2_now] at hch
    rw [hso, ok.injEq] at hch; subst hch
    exact ⟨by rw [hso_eq, ← hsch2, ← hsch1], by rw [← hsch2, ← hsch1] at hso_len; exact hso_len⟩
  cases hpw : p.want_ns with
  | Nothing =>
    simp only [hpw, has0, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hf
    exact htail_none _ _ _ _ hf
  | Multicast | Unicast =>
    by_cases h0 : as0 = 0#u128
    · simp only [hpw, has0, h0, decide_true, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nf, hd_nF, Bool.true_and, ↓reduceIte, lift] at hf
      cases hrc : p.entry.reach with
      | Incomplete | Probe =>
        obtain ⟨d, hd, -, _⟩ := active_at_val (core.num.U64.saturating_add s0.now s0.nd.retrans_ms)
        simp only [hrc, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, lift, hd] at hf
        exact htail_none _ _ _ _ hf
      | Reachable | Stale | Delay =>
        simp only [hrc, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hf
        exact htail_none _ _ _ _ hf
    · simp only [hpw, has0, decide_eq_false h0, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nf, hd_nF, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hf
      exact htail_sol _ _ _ _ _ hf

/-- `apply6` on an existing cache slot increases `owed_up_len` by at most 1 and does not increase `owed_len`. -/
private theorem apply6_owed_le (x x1 : ArrayLink) (hcp : CachePure x) (pl : Usize) (hpl8 : pl.val < 8)
    (n : nd.Neighbour6) (hn_get : x.nd.cache.val[pl.val]? = some n) (hnz : n.address ≠ 0#u128)
    (after : Option nd.Entry) (acts : nd.Actions)
    (hrr : acts.routers = .Keep) (hus : acts.queued = .Unreachable → x.owed_up_len.val < 16)
    (hunr_none : acts.queued = .Unreachable → after = none)
    (ha_ok : discovery.Link.apply6 Mem x x.now n.address after acts discovery.Confirmed.No = ok x1) :
    x1.owed_up_len.val ≤ x.owed_up_len.val + 1 ∧ x1.owed_len.val ≤ x.owed_len.val := by
  cases hqq : acts.queued with
  | Unreachable =>
    have ha_none : after = none := hunr_none hqq
    subst ha_none
    have hlt16 := hus hqq
    unfold discovery.Link.apply6 at ha_ok
    simp only [hrr, hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ha_ok
    obtain ⟨s3, hs3, hs3_st, hs3_len, hs3_eq, -⟩ := owe_up_spec x (OwedUp.Unreachable n.address) hcp.2.2.2.2.2.1 hlt16
    have hs3_ow : s3.owed_start = x.owed_start ∧ s3.owed_len = x.owed_len := by rw [hs3_eq]; exact ⟨rfl, rfl⟩
    obtain ⟨s2, hs2, hs2_eq, _, hs2_len, -⟩ := drop_owed_na_to_spec s3 n.address (by rw [hs3_ow.1]; exact hcp.2.2.2.1) (by rw [hs3_ow.2]; exact hcp.2.2.2.2.1)
    simp only [hs3, Std.bind_ok, bind_tc_ok, uncurry_apply_pair] at ha_ok; rw [hs2, Std.bind_ok] at ha_ok
    obtain ⟨at0, hat0, -, -, -, -⟩ := place_spec s2.nd n.address
    rw [hat0, Std.bind_ok, cache_len_eq, Std.bind_ok] at ha_ok
    have hs2_up : s2.owed_up_len.val = x.owed_up_len.val + 1 := by rw [hs2_eq, hs3_len]
    have hs2_ol : s2.owed_len.val ≤ x.owed_len.val := by rw [hs3_ow.2] at hs2_len; exact hs2_len
    by_cases hlt8 : at0 < 8#usize
    · simp only [ite_eq_left hlt8, array_as_ref_eq, Std.bind_ok, bind_tc_ok] at ha_ok
      obtain ⟨ev, hev, -⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hlt8))
      obtain ⟨sl5, hsl5, -⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hlt8))
      simp only [hev, Std.bind_ok, bind_tc_ok, note_ns_evicted_spec, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl5, ok.injEq] at ha_ok
      subst ha_ok; try dsimp only
      exact ⟨by omega, hs2_ol⟩
    · rw [ite_eq_right hlt8, ok.injEq] at ha_ok; subst ha_ok; exact ⟨by omega, hs2_ol⟩
  | Keep | Send =>
    unfold discovery.Link.apply6 at ha_ok
    simp only [hrr, hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ha_ok
    cases after with
    | none =>
      obtain ⟨at0, hat0, -, -, -, -⟩ := place_spec x.nd n.address
      rw [hat0, Std.bind_ok, cache_len_eq, Std.bind_ok] at ha_ok
      by_cases hlt8 : at0 < 8#usize
      · simp only [ite_eq_left hlt8, array_as_ref_eq, Std.bind_ok, bind_tc_ok] at ha_ok
        obtain ⟨ev, hev, -⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hlt8))
        obtain ⟨sl5, hsl5, -⟩ := LinkStationSend.ok_of_spec (Slice.update_spec x.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hlt8))
        simp only [hev, Std.bind_ok, bind_tc_ok, note_ns_evicted_spec, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl5, ok.injEq] at ha_ok
        subst ha_ok; try dsimp only
        exact ⟨by omega, le_refl _⟩
      · rw [ite_eq_right hlt8, ok.injEq] at ha_ok; subst ha_ok; exact ⟨by omega, le_refl _⟩
    | some en =>
      obtain ⟨at0, hat0, hat0_le, -, hat0_lt, hat0_ne⟩ := place_spec x.nd n.address
      have hat0_eq : at0 = pl := by
        apply UScalar.eq_of_val_eq; by_contra hne
        by_cases hlt : at0.val < 8
        · obtain ⟨hnbz, nb, hnb_get, hnb_a⟩ := hat0_lt hlt
          exact absurd hnb_a (hcp.2.2.2.2.2.2.2.1 at0.val pl.val hlt hpl8 hne nb n hnb_get hn_get (hnb_a ▸ hnbz) hnz)
        · have : at0.val = 8 := by omega
          exact hat0_ne hnz pl.val (by omega) n hn_get rfl
      rw [hat0_eq] at hat0
      have hne8 : pl ≠ 8#usize := fun h => by have : pl.val = 8 := congrArg UScalar.val h; omega
      obtain ⟨bef, hbef, -⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
      rw [hat0, Std.bind_ok] at ha_ok
      dsimp only at ha_ok
      simp only [cache_len_eq, Std.bind_ok, bind_tc_ok, ite_eq_right hne8, mem_cache_ref, array_as_ref_eq, hbef] at ha_ok
      have hcf : ¬ ((decide (pl = 8#usize) && (bef.address != 0#u128)) = true) := by simp [hne8]
      rw [ite_eq_right hcf, Std.bind_ok, same_reach_spec, Std.bind_ok] at ha_ok
      have heval_p : ∃ p0 : nd.Neighbour6, discovery.Link.finish_apply6 Mem x x.now pl p0 = ok x1 := by
        obtain ⟨⟨want_ns, b3⟩, -, ha_ok⟩ := result_bind_eq_ok ha_ok
        obtain ⟨want_ns1, -, ha_ok⟩ := result_bind_eq_ok ha_ok
        obtain ⟨⟨r, b5⟩, -, ha_ok⟩ := result_bind_eq_ok ha_ok
        obtain ⟨b6, -, ha_ok⟩ := result_bind_eq_ok ha_ok
        obtain ⟨⟨self4, i1, i2, i3⟩, hself4, ha_ok⟩ := result_bind_eq_ok ha_ok
        have hself4_eq : self4 = x := by
          split_ifs at hself4 <;> first
            | (rw [ok.injEq, Prod.mk.injEq] at hself4; exact hself4.1.symm)
            | (obtain ⟨i4, -, hself4⟩ := result_bind_eq_ok hself4
               obtain ⟨⟨l, i5⟩, hl, hself4⟩ := result_bind_eq_ok hself4
               simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hself4
               have hl_eq : l = x := by
                 cases r with
                 | Incomplete | Stale | Probe => simp only [ok.injEq, Prod.mk.injEq] at hl; exact hl.1.symm
                 | Reachable | Delay =>
                   obtain ⟨i6, -, hl⟩ := result_bind_eq_ok hl
                   obtain ⟨i7, -, hl⟩ := result_bind_eq_ok hl
                   simp only [ok.injEq, Prod.mk.injEq] at hl; exact hl.1.symm
               exact hself4.1.symm.trans hl_eq)
        subst hself4_eq
        exact ⟨_, ha_ok⟩
      obtain ⟨p0, hp0⟩ := heval_p
      obtain ⟨hu, ho⟩ := finish_apply6_owed_le x p0 pl hcp.2.2.1 hcp.2.2.2.1 hcp.2.2.2.2.1 hpl8 x1 hp0
      rw [hu]; exact ⟨by omega, ho⟩

private theorem timers_loop0_owed_up_le {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {x y : ArrayLink} {qx : _root_.Link.Calls.State} (invx : StateInv c x qx)
      (at' : Usize), at'.val ≤ x.nd.own_len.val → x.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem x x.now at' = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
         y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms,
         y.nd.reachable_ms, y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu,
         y.nd.dad_transmits, y.nd.loopback, y.nd.solicitations, y.nd.solicit_at,
         y.nd.seed, y.nd.generation, y.nd.dests, y.nd.enabled, y.nd.enabled_at,
         y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next,
         y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.owed_up_len.val ≤ x.owed_up_len.val + m := by
  intro m; induction m with
  | zero =>
    intro x y qx _ at' hle hm hlp
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (at' < x.nd.own_len) by scalar_tac), ok.injEq] at hlp
    cases x with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
    cases y with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hup, _, _, _, _⟩
    rw [hup]; try dsimp only
    omega
  | succ m ih =>
    intro x y qx invx at' hle hm hlp
    have hlt : at' < x.nd.own_len := by scalar_tac
    have hat4 : at'.val < 4 := by have := invx.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat4))
    have ho_get : x.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [own_len_4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt, mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hlp
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hlp
      by_cases hdl : o.deadline ≤ x.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
        obtain ⟨x1, -, qx1, hdt, -, -, hx1_eq, _, _, _, _, invx1⟩ :=
          dad_timer_quiescent invx at' hlt o ho_get hst
        have hx1_up : x1.owed_up_len.val ≤ x.owed_up_len.val + 1 := by
          unfold discovery.Link.dad_timer at hdt
          rw [mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hdt
          have htr : core.convert.num.FromU32U8.from x.nd.dad_transmits = 1#u32 := by rw [invx.dad_one]; decide
          obtain ⟨v, hv_exec, -⟩ := LinkStationSend.ok_of_spec
            (LinkNdHostRfc.dad_done_rfc 1#u32 x.nd.retrans_ms o.last x.now o.dad)
          simp only [Std.bind_ok, lift, htr, hv_exec] at hdt
          cases v with
          | Pending | Duplicate => simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdt; subst hdt; omega
          | Unique =>
            by_cases hlt_up : x.owed_up_len < OWED_UP
            · have hlt16 : x.owed_up_len.val < 16 := by simpa [OWED_UP] using hlt_up
              simp only [Std.bind_ok, bind_tc_ok, Bool.true_and, decide_eq_true hlt_up, ↓reduceIte, mem_own_mut, array_as_mut_eq, uncurry_apply_pair] at hdt
              obtain ⟨⟨o1, hb1⟩, hm1, -, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_mut_usize_spec x.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat4))
              let t_mid : Std.Array nd.Own 4#usize := arrayMutBack x.nd.own (hb1 { o1 with state := .Assigned })
              obtain ⟨⟨o2, hb2⟩, hm2, -, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_mut_usize_spec t_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, t_mid.property]; exact hat4))
              obtain ⟨x_up, hxup, -, hlen', -, -⟩ :=
                owe_up_spec { x with nd := { x.nd with own := arrayMutBack t_mid (hb2 { o2 with deadline := core.num.U64.MAX }), generation := core.num.U64.wrapping_add x.nd.generation 1#u64 } }
                  (OwedUp.Address (.Assigned o.address)) invx.owed_up_start_lt hlt16
              simp only [Std.bind_ok, bind_tc_ok, hm1, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, hm2, hxup, lift, ok.injEq, t_mid] at hdt
              subst hdt; try dsimp only at hlen'
              omega
            · simp only [Std.bind_ok, Bool.true_and, hlt_up, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdt; subst hdt; omega
        rw [hdt, Std.bind_ok, hat1, Std.bind_ok] at hlp
        have hx1_now : x1.now = x.now := by rw [hx1_eq]
        have hx1_ownl : x1.nd.own_len = x.nd.own_len := by rw [hx1_eq]
        have := ih invx1 at1 (by rw [hx1_ownl]; omega) (by rw [hx1_ownl]; omega) (hx1_now ▸ hlp)
        omega
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hlp
        have := ih invx at1 (by omega) (by omega) hlp; omega
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hlp
      have := ih invx at1 (by omega) (by omega) hlp; omega

private theorem timers_loop1_owed_up_le :
    ∀ (m : Nat) (x y : ArrayLink) (hcp : CachePure x) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      discovery.Link.timers_loop1 Mem x x.now pl = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.owed_up_len.val ≤ x.owed_up_len.val + m ∧ y.owed_len.val ≤ x.owed_len.val := by
  intro m; induction m with
  | zero =>
    intro x y _ pl hle hm hlp
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hlp
    cases x; cases y; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _, _, hup, _, _, _, _⟩; rw [hup, hol]; try dsimp only
    exact ⟨by omega, le_refl _⟩
  | succ m ih =>
    intro x y hcp pl hle hm hlp
    have hpl8 : pl.val < 8 := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left (show pl < 8#usize by scalar_tac),
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hlp
    by_cases hnz : n.address ≠ 0#u128
    · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
      have hd_nt : decide (¬ true = true) = false := by decide
      have hd_nf : decide (¬ false = true) = true := by decide
      have hd_nT : decide (¬ True) = false := by decide
      have hd_nF : decide (¬ False) = true := by decide
      cases hwn : n.want_ns with
      | Nothing =>
        have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
        simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT,
          Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hlp
        by_cases hdl : n.deadline ≤ x.now
        · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
          obtain ⟨x1, hnt, hcp1, hx1_now, _, _, _, _, _, _, _, _, _, _⟩ :=
            neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
          have hx1_up : x1.owed_up_len.val ≤ x.owed_up_len.val + 1 ∧ x1.owed_len.val ≤ x.owed_len.val := by
            unfold discovery.Link.neighbour_timer at hnt
            cases hrc : n.entry.reach with
            | Stale => simp [hrc] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
            | Reachable =>
              simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
              by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ x.now.val
              · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some { n.entry with reach := .Stale }, nd.NO_ACTIONS) := by
                  unfold nd.nud_step nd.in_state; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS, Std.bind_ok]
                simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun h => by cases h) (fun h => by cases h) hnt
              · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
            | Delay =>
              have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
              simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hnt
              by_cases hel : n.since.val + 5000 ≤ x.now.val
              · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some { n.entry with reach := .Probe }, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                  unfold nd.nud_step nd.in_state nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS, Std.bind_ok]
                simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun h => by cases h) (fun h => by cases h) hnt
              · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
            | Incomplete =>
              simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
              by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
              · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                    unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                  exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun h => by cases h) (fun h => by cases h) hnt
                · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                    unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.true_and] at hnt
                  by_cases hf : x.owed_up_len = OWED_UP
                  · simp only [hf, decide_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
                  · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte] at hnt
                    have hlt16 : x.owed_up_len.val < 16 := by have := hcp.2.2.2.2.2.2.1; have : x.owed_up_len.val ≠ 16 := fun h => hf (UScalar.eq_of_val_eq (by simpa [OWED_UP] using h)); omega
                    exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun _ => hlt16) (fun _ => rfl) hnt
              · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
            | Probe =>
              simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
              by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
              · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                    unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                  exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun h => by cases h) (fun h => by cases h) hnt
                · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                    unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                  exact apply6_owed_le x x1 hcp pl hpl8 n hn_get hnz _ _ rfl (fun h => by cases h) (fun _ => rfl) hnt
              · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact ⟨by omega, le_refl _⟩
          rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hlp
          obtain ⟨hu2, ho2⟩ := ih x1 y hcp1 pl1 (by omega) (by omega) (hx1_now ▸ hlp)
          exact ⟨by omega, Nat.le_trans ho2 hx1_up.2⟩
        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hlp
          obtain ⟨hu2, ho2⟩ := ih x y hcp pl1 (by omega) (by omega) hlp; exact ⟨by omega, ho2⟩
      | Multicast | Unicast =>
        have hrc_ip := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz (by rw [hwn]; intro h; cases h)
        by_cases ha0 : asrc = 0#u128
        · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
          have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
            rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          have hentry_n : entry = n := hentry_eq.trans hnv.symm
          let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
          have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
          rcases hrc_ip with hrc_eq | hrc_eq <;>
            simp only [hnz_b, ↓reduceIte, hwn, hrc_eq, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, ha0, decide_true, hd_nf, hd_nF,
              Bool.and_self, mem_cache_mut, array_as_mut_eq, hidx_mut, lift, hentry_n, hdl_ns, hpl1] at hlp
          all_goals
            have hcp1 : CachePure x1 := by
              obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
              refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = pl.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2; exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline; simp [nb1, x1, hrc_eq, hdl_ns_val]
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            obtain ⟨hu2, ho2⟩ := ih x1 y hcp1 pl1 (by omega) (by omega) hlp
            change y.owed_up_len.val ≤ x.owed_up_len.val + m at hu2
            change y.owed_len.val ≤ x.owed_len.val at ho2
            exact ⟨by omega, ho2⟩
        · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, decide_eq_false ha0,
            hd_nf, hd_nF, Bool.and_false, Bool.false_eq_true, Bool.false_and, hpl1] at hlp
          obtain ⟨hu2, ho2⟩ := ih x y hcp pl1 (by omega) (by omega) hlp; exact ⟨by omega, ho2⟩
    · have hnz_f : (n.address != 0#u128) = false := by have h0 : n.address = 0#u128 := Classical.not_not.mp hnz; simp [h0]
      simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hlp
      obtain ⟨hu2, ho2⟩ := ih x y hcp pl1 (by omega) (by omega) hlp; exact ⟨by omega, ho2⟩

/-- One call to `discovery.Link.timers` increases `owed_up_len` by at most `12` (`≤ 4` DAD + `≤ 8` cache). -/
private theorem timers_owed_up_le_add12 {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s') :
    s'.owed_up_len.val ≤ s.owed_up_len.val + 12 ∧ s'.owed_len.val ≤ s.owed_len.val := by
  obtain ⟨s1, -, q1, hl0, hs1_eq, _, _, _, _, inv1⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hb0 := timers_loop0_owed_up_le s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0
  have hown4 : s.nd.own_len.val ≤ 4 := inv.own_len_le
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_ol : s1.owed_len = s.owed_len := by rw [hs1_eq]
  obtain ⟨s2, hl1, hcp2, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  obtain ⟨hb1_u, hb1_o⟩ := timers_loop1_owed_up_le 8 s1 s2 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl hl1
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  have hs1_repack : ({
      medium := s1.medium, address := s1.address, addresses := s1.addresses,
      addresses_len := s1.addresses_len, neighbours := s1.neighbours, keep_ms := s1.keep_ms,
      nd := {
        own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
        base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
        retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
        link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
        loopback := s1.nd.loopback, solicitations := s1.nd.solicitations,
        solicit_at := s1.nd.solicit_at, seed := s1.nd.seed, generation := s1.nd.generation,
        dests := s1.nd.dests, enabled := s1.nd.enabled, enabled_at := s1.nd.enabled_at,
        rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
        dest_next := s1.nd.dest_next }
      owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
      owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
      now := s1.now, due := s1.due, unheld_since := s1.unheld_since, arp_due := s1.arp_due } : ArrayLink) = s1 := by
    cases s1 with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ => cases nd1; rfl
  simp only [uncurry_apply_pair, hs1_repack, ← hs1_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, hl2, -, hn3_ownl, -, -, -, -, -, -⟩ :=
    timers_loop2_pure 2 s2.nd s1.now 0#usize (by decide) rfl
  rw [hl2, Std.bind_ok] at htim
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
    then core.num.U64.MAX else n3.solicit_at
  have h1001v : (1001#u64).val = 1001 := rfl
  rw [h1001, Std.bind_ok, elapsed_spec, h1001v, Std.bind_ok] at htim
  have hsol_ite : (if (decide (n3.solicit_at ≤ s1.now) && decide (n3.solicitations = 0#u8) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true
      then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
    dsimp only [sol3]; split_ifs <;> rfl
  rw [hsol_ite, Std.bind_ok] at htim
  obtain ⟨d', -, htim⟩ := result_bind_eq_ok htim
  rw [ok.injEq] at htim; subst htim
  change s2.owed_up_len.val ≤ s.owed_up_len.val + 12 ∧ s2.owed_len.val ≤ s.owed_len.val
  exact ⟨by omega, by rw [← hs1_ol]; exact hb1_o⟩

/-- When `0 < s.owed_up_len.val`, `linkTakes.pull s now` ALWAYS skips the fast path and yields `.Up x`,
hence `Owes linkTakes s now` holds unconditionally for every `now : U64`. -/
private theorem owes_of_up_pos {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (hup_pos : 0 < s.owed_up_len.val) :
    Machines.Calls.Owes linkTakes s now := by
  right
  have hne0 : s.owed_up_len ≠ 0#usize := fun h => by have : s.owed_up_len.val = 0 := congrArg UScalar.val h; omega
  have hcond_f : (decide (s.owed_up_len = 0#usize) && decide (now < s.due)) = false := by
    simp [decide_eq_false hne0]
  have hpull_eq : linkTakes.pull s now = Link.pull_owed Mem s now := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
  rw [hpull_eq]
  unfold Link.pull_owed
  rw [advance_spec, Std.bind_ok]
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow_le : s.now.val ≤ now1.val := by have := advance_now_val s now; rw [this]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hnow_le
  have ht_ex : ∃ s_t q_t,
      (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
      0 < s_t.owed_up_len.val ∧ StateInv c s_t q_t := by
    by_cases hdue : s1.due ≤ s1.now
    · obtain ⟨s_t, -, q_t, htim, -, -, -, _, ⟨_, _, _, _, _, _, hup_m, _⟩, inv_t⟩ := LinkLayerNdCore.timers_spec inv1 hdue
      exact ⟨s_t, q_t, by rw [ite_eq_left hdue]; exact htim, by change s.owed_up_len.val ≤ s_t.owed_up_len.val at hup_m; omega, inv_t⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hdue], hup_pos, inv1⟩
  obtain ⟨s_t, q_t, hs_t, hup_t, invt⟩ := ht_ex
  have hs_t' : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t := hs_t
  simp only [s1, now1] at hs_t'
  rw [hs_t', Std.bind_ok]
  have hup_nz : s_t.owed_up_len ≠ 0#usize := fun h => by have : s_t.owed_up_len.val = 0 := congrArg UScalar.val h; omega
  rw [ite_eq_right hup_nz]
  obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec s_t.owed_up s_t.owed_up_start (by simp [invt.owed_up_start_lt]))
  obtain ⟨st1, hst1, -⟩ := after_spec s_t.owed_up_start OWED_UP
    (by simp [OWED_UP]; exact invt.owed_up_start_lt) (by simp [OWED_UP]; scalar_tac)
  obtain ⟨len1, hlen1, -⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s_t.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [hitem, Std.bind_ok, hst1, Std.bind_ok, hlen1, Std.bind_ok]
  cases item with
  | Address rep => exact ⟨.Address rep, _, rfl⟩
  | Parameters par => exact ⟨.Parameters par, _, rfl⟩
  | Unreachable hop =>
    have hempty : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
        EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
    refine ⟨.Unreachable { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := EMPTY_PACKET.to_slice },
      { s_t with owed_up_start := st1, owed_up_len := len1 }, ?_⟩
    simp only [lift, hempty, Std.bind_ok]

/-- When `s1 = { s with now := max s.now now }` has `prune_owed s1 s1.now = ok s2` with `s2.owed_len = 8`,
either `pull` owes an up item (when `s.owed_up_len > 0`) OR `prepare` owes a down header (when `s.owed_up_len = 0`,
since `timers` pushes `≤ 12 < 16` items, so `timers` is idempotent on `s_t`). -/
private theorem owes_of_prune_owed_full {c : _root_.Link.Calls.Config}
    {s s2 : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64)
    (hpr : let s1 : ArrayLink := { s with now := if now > s.now then now else s.now };
      discovery.Link.prune_owed Mem s1 s1.now = ok s2)
    (hfull : s2.owed_len.val = 8) :
    Machines.Calls.Owes linkTakes s now := by
  by_cases hup_pos : 0 < s.owed_up_len.val
  · exact owes_of_up_pos inv now hup_pos
  · left
    have hup0 : s.owed_up_len.val = 0 := by omega
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    have hnow_le : s.now.val ≤ now1.val := by have := advance_now_val s now; rw [this]; exact le_max_left _ _
    have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hnow_le
    -- Extract `s_t = if s1.now ≥ s1.due then timers s1 else s1` with `s_t.owed_up_len ≤ 12 < 16`!
    have ht_exists : ∃ s_t q_t,
        (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
        s_t.now = s1.now ∧ StateInv c s_t q_t ∧ s_t.owed_up_len.val < 16 ∧
        (if s_t.now ≥ s_t.due then discovery.Link.timers Mem s_t s_t.now else ok s_t) = ok s_t := by
      by_cases hdue : s1.due ≤ s1.now
      · obtain ⟨s_t, -, q_t, htim, -, -, hnow_t, _, _, _, _, _, _, _, _, inv_t, _, hidem, _⟩ :=
          timers_quiescent_full inv1 hdue
        have hb12 := (timers_owed_up_le_add12 inv1 htim).1
        have hlt16 : s_t.owed_up_len.val < 16 := by change s_t.owed_up_len.val ≤ s.owed_up_len.val + 12 at hb12; omega
        refine ⟨s_t, q_t, by rw [ite_eq_left hdue]; exact htim, hnow_t, inv_t, hlt16, ?_⟩
        by_cases hdue2 : s_t.due ≤ s_t.now
        · rw [ite_eq_left hdue2]; exact hidem hlt16
        · rw [ite_eq_right hdue2]
      · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hdue], rfl, inv1, by change s.owed_up_len.val < 16; omega,
          by rw [ite_eq_right hdue]⟩
    obtain ⟨s_t, q_t, hs_t, hs_t_now, inv_t, _, hs_t_idem⟩ := ht_exists
    have hpr_st : discovery.Link.prune_owed Mem s_t s1.now = ok s2 := by
      have hpr1 := hpr; dsimp only at hpr1
      unfold discovery.Link.prune_owed at hpr1 ⊢
      rw [hs_t, Std.bind_ok] at hpr1
      rw [← hs_t_now, hs_t_idem, Std.bind_ok, hs_t_now]; exact hpr1
    have hst_owed_pos : s_t.owed_len > 0#usize := by
      by_contra h0
      have hst_zero : s_t.owed_len.val = 0 := by scalar_tac
      obtain ⟨s_e, -, q_e, hexp, -, -, hs_e_eq, hs_e_len, -, -, _⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv_t
      have hse_zero : s_e.owed_len.val = 0 := by omega
      have hlen8 : s_e.owed.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
      have hlt0 : ¬ (0#usize < s_e.owed_len) := fun h => by have : (0#usize).val < s_e.owed_len.val := h; omega
      have hpr_u := hpr_st
      unfold discovery.Link.prune_owed at hpr_u
      rw [← hs_t_now, hs_t_idem, Std.bind_ok, hexp, Std.bind_ok, mem_owed_ref, Std.bind_ok, hlen8] at hpr_u
      dsimp only at hpr_u
      rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hlt0, Std.bind_ok] at hpr_u
      have hrepack_e : ({
          medium := s_e.medium, address := s_e.address, addresses := s_e.addresses,
          addresses_len := s_e.addresses_len, neighbours := s_e.neighbours, keep_ms := s_e.keep_ms,
          nd := s_e.nd, owed := s_e.owed, owed_start := s_e.owed_start, owed_len := s_e.owed_len,
          owed_up := s_e.owed_up, owed_up_start := s_e.owed_up_start, owed_up_len := s_e.owed_up_len,
          now := s_e.now, due := s_e.due, unheld_since := s_e.unheld_since, arp_due := s_e.arp_due } : ArrayLink) = s_e := by cases s_e; rfl
      simp only [uncurry_apply_pair, hrepack_e] at hpr_u
      rw [discovery.Link.prune_owed_loop1.eq_1, ite_eq_right hlt0, Std.bind_ok] at hpr_u
      simp only [uncurry_apply_pair, hrepack_e, ok.injEq] at hpr_u
      have hlen_eq : s_e.owed_len.val = s2.owed_len.val := congrArg (fun z => z.owed_len.val) hpr_u
      omega
    obtain ⟨s2', -, q2, hpr', -, -, -, -, -, -, -, inv2⟩ := LinkLayerNdCore.prune_owed_spec inv1
    have hpr1 : discovery.Link.prune_owed Mem s1 s1.now = ok s2 := hpr
    have hs2_eq : s2' = s2 := by rw [hpr', ok.injEq] at hpr1; exact hpr1
    subst s2'
    obtain ⟨ready, hready, hready_le, hall_res, -⟩ := LinkLayerProgress.ready_owed_offset_spec s2 inv2.owed_start_lt inv2.owed_len_le
    have hready_ne : ready ≠ s2.owed_len := by
      intro heq
      have hrl8 : ready.val = 8 := by rw [heq]; exact hfull
      have hall8 : ∀ x ∈ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8,
          (match x with | .Arp _ => false | .Nd out => match out.target_link with | .Resolve => true | .Known => false) = true := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hj8 : j < 8 := by simp [ringElems, hfull] at hj; exact hj
        obtain ⟨out, hout, hres⟩ := hall_res j (by omega)
        have hge := List.getElem?_eq_getElem hj
        rw [hout, Option.some.injEq] at hge; rw [← hge]; simp [hres]
      have hcnt8 : unresolvedCount (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) = 8 := by
        unfold unresolvedCount
        exact (List.countP_eq_length.mpr hall8).trans (by simp [ringElems, hfull])
      have := inv2.unresolved_owed_lt; omega
    have hready_lt8 : ready.val < 8 := by
      have hne : ready.val ≠ 8 := fun h => hready_ne (UScalar.eq_of_val_eq (by rw [hfull]; exact h))
      omega
    have hlen8 : Slice.len s2.owed.to_slice = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s2.owed_start ready 8#usize inv2.owed_start_lt hready_lt8 (by decide)
    have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s2.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨len, hlen⟩ := owed_len_of_ok o
    refine ⟨{ len := len, requested := (), least := 0#usize }, s2, ?_⟩
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [advance_spec, Std.bind_ok]
    have hs_t' : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t := hs_t
    simp only [s1, now1] at hs_t' hpr_st ⊢
    rw [hs_t', Std.bind_ok, ite_eq_left hst_owed_pos, hpr_st, Std.bind_ok, hready, Std.bind_ok,
      ite_eq_right hready_ne, array_as_ref_eq, Std.bind_ok, hlen8, hidx, Std.bind_ok,
      ho, Std.bind_ok, hlen, Std.bind_ok]

private theorem prune_owed_loop0_owed_up_eq {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {x y : ArrayLink} {qx : _root_.Link.Calls.State} (invx : StateInv c x qx)
      (k : Usize), k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem x x.now 8#usize k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.owed_up_len = x.owed_up_len := by
  intro m; induction m with
  | zero =>
    intro x y qx _ k hk hm hlp
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right (fun h => by have : k.val < x.owed_len.val := h; omega), ok.injEq] at hlp
    cases x; cases y; simp only [Prod.mk.injEq] at hlp; rcases hlp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hup, _, _, _, _⟩; exact hup.symm
  | succ m ih =>
    intro x y qx invx k hk hm hlp
    have hlt_k : k < x.owed_len := show k.val < x.owed_len.val by omega
    have hk8 : k.val < 8 := by have := invx.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec x.owed_start k 8#usize invx.owed_start_lt hk8 (by decide)
    have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1e : k1.val = k.val + 1 := by simpa using hk1v
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_left hlt_k, hidx, Std.bind_ok,
      mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok] at hlp
    cases item with
    | Arp _ => dsimp only at hlp; rw [Std.bind_ok, hk1, Std.bind_ok] at hlp; exact ih invx k1 (by omega) (by omega) hlp
    | Nd out =>
      dsimp only at hlp
      obtain ⟨oe, hoe, -⟩ := entry_spec x.nd out.destination
      rw [hoe, Std.bind_ok] at hlp
      by_cases hc : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oe) = true
      · simp only [hc, ↓reduceIte] at hlp
        obtain ⟨x1, _, qx1, hrn, _, _, hx1_now, _, _, hx1_olen, _, hfx, invx1⟩ := resolve6_now_spec invx out.destination
        rw [hrn, Std.bind_ok, hk1, Std.bind_ok] at hlp
        have hx1_eq := hfx.2.2.2.2.2.2.2.2.2.2.1
        exact (ih invx1 k1 (by rw [hx1_olen]; omega) (by rw [hx1_olen]; omega) (hx1_now ▸ hlp)).trans (by rw [hx1_eq])
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1] at hlp
        exact ih invx k1 (by omega) (by omega) hlp

private theorem prune_owed_owed_up_eq_of_idem {c : _root_.Link.Calls.Config}
    {s_t sp1 : ArrayLink} {q_t : _root_.Link.Calls.State} (inv_t : StateInv c s_t q_t)
    (hs_t_idem : (if s_t.now ≥ s_t.due then discovery.Link.timers Mem s_t s_t.now else ok s_t) = ok s_t)
    (hpr_st : discovery.Link.prune_owed Mem s_t s_t.now = ok sp1) :
    sp1.owed_up_len = s_t.owed_up_len := by
  have hlen8 : ∀ x : ArrayLink, Slice.len x.owed.to_slice = 8#usize := fun x =>
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  have hpr_u := hpr_st; unfold discovery.Link.prune_owed at hpr_u
  rw [hs_t_idem, Std.bind_ok] at hpr_u
  obtain ⟨se, -, qe, hexp, -, -, hse_eq, -, hnoexp_e, -, inv_e⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv_t
  obtain ⟨sl0, -, ql0, hl0, -, -, hsl0_now, hsl0_ow, hsl0_ost, hsl0_olen, ⟨_, _, _, _, _, _, _, _, _, hmax_l0⟩, inv_l0⟩ :=
    prune_owed_loop0_spec se.owed_len.val inv_e 0#usize (Nat.zero_le _) (by simp)
  have hnoexp_l0 : ∀ out ∈ owedNds (ringElems sl0.owed.val sl0.owed_start.val sl0.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → sl0.now.val < t0.val + 1001 := by
    rw [hsl0_ow, hsl0_ost, hsl0_olen, hsl0_now, (by rw [hse_eq] : se.now = s_t.now)]; exact hnoexp_e
  have hmax_l0' : sl0.due = core.num.U64.MAX →
      ∀ out ∈ owedNds (ringElems sl0.owed.val sl0.owed_start.val sl0.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ sl0.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax out hout hne_all
    obtain ⟨hs_eq, hhit⟩ := hmax_l0 hmax
    rw [hs_eq] at hout ⊢
    exact hhit out (by simpa using hout) hne_all
  obtain ⟨sl1, -, -, hl1, -, -, hsl1_eq, _, _, _, _, _⟩ :=
    prune_owed_loop1_spec (2 * sl0.owed_len.val) inv_l0 0#usize (Nat.zero_le _) (by simp)
      hnoexp_l0 hmax_l0' (by intro out hout; simp at hout)
  rw [hexp, Std.bind_ok, mem_owed_ref, Std.bind_ok, hlen8 se,
    (by rw [hse_eq] : se.now = s_t.now).symm] at hpr_u
  dsimp only at hpr_u
  rw [hl0, Std.bind_ok] at hpr_u
  have hr0 : ({
      medium := sl0.medium, address := sl0.address, addresses := sl0.addresses,
      addresses_len := sl0.addresses_len, neighbours := sl0.neighbours, keep_ms := sl0.keep_ms,
      nd := sl0.nd, owed := sl0.owed, owed_start := sl0.owed_start, owed_len := sl0.owed_len,
      owed_up := sl0.owed_up, owed_up_start := sl0.owed_up_start, owed_up_len := sl0.owed_up_len,
      now := sl0.now, due := sl0.due, unheld_since := sl0.unheld_since, arp_due := sl0.arp_due } : ArrayLink) = sl0 := by cases sl0; rfl
  simp only [uncurry_apply_pair, hr0, hl1, Std.bind_ok, ok.injEq] at hpr_u
  have hr1 : ({
      medium := sl1.medium, address := sl1.address, addresses := sl1.addresses,
      addresses_len := sl1.addresses_len, neighbours := sl1.neighbours, keep_ms := sl1.keep_ms,
      nd := sl1.nd, owed := sl1.owed, owed_start := sl1.owed_start, owed_len := sl1.owed_len,
      owed_up := sl1.owed_up, owed_up_start := sl1.owed_up_start, owed_up_len := sl1.owed_up_len,
      now := sl1.now, due := sl1.due, unheld_since := sl1.unheld_since, arp_due := sl1.arp_due } : ArrayLink) = sl1 := by cases sl1; rfl
  rw [hr1] at hpr_u; subst hpr_u
  have heq_up := prune_owed_loop0_owed_up_eq se.owed_len.val inv_e 0#usize (Nat.zero_le _) (by simp) hl0
  rw [hsl1_eq, heq_up, hse_eq]

private theorem timers_loop1_quiescent_owed_up_eq :
    ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (∀ n ∈ x.nd.cache.val, n.address ≠ 0#u128 → n.want_ns = .Nothing →
        (n.entry.reach = .Reachable → x.now.val < n.since.val + x.nd.reachable_ms.val) ∧
        (n.entry.reach = .Delay → x.now.val < n.since.val + 5000) ∧
        ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → x.now.val < n.since.val + x.nd.retrans_ms.val)) →
      ∀ y : ArrayLink, discovery.Link.timers_loop1 Mem x x.now pl =
        ok (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
            y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.now, y.due, y.unheld_since, y.arp_due) →
      y.owed_up_len = x.owed_up_len := by
  intro m; induction m with
  | zero =>
    intro x _ pl hle hm _ y hy
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hy
    cases x; cases y; simp only [Prod.mk.injEq] at hy
    rcases hy with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hup, _, _, _, _⟩; exact hup.symm
  | succ m ih =>
    intro x hcp pl hle hm hqx y hy
    have hpl8 : pl.val < 8 := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left (show pl < 8#usize by scalar_tac),
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hy
    by_cases hnz : n.address ≠ 0#u128
    · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
      have hd_nt : decide (¬ true = true) = false := by decide
      have hd_nf : decide (¬ false = true) = true := by decide
      have hd_nT : decide (¬ True) = false := by decide
      have hd_nF : decide (¬ False) = true := by decide
      cases hwn : n.want_ns with
      | Nothing =>
        have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
        obtain ⟨x1, hnt, _, _, _, _, _, _, _, _, _, _, hnoop, _⟩ :=
          neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
        have hx1_id : x1 = x := hnoop (hqx n (List.mem_of_getElem? hn_get) hnz hwn)
        subst x1
        simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT,
          Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hy
        by_cases hdl : n.deadline ≤ x.now
        · simp only [decide_eq_true hdl, ↓reduceIte, hnt, Std.bind_ok, hpl1] at hy; exact ih x hcp pl1 (by omega) (by omega) hqx y hy
        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy; exact ih x hcp pl1 (by omega) (by omega) hqx y hy
      | Multicast | Unicast =>
        have hrc_ip := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz (by rw [hwn]; intro h; cases h)
        by_cases ha0 : asrc = 0#u128
        · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
          have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
            rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          have hentry_n : entry = n := hentry_eq.trans hnv.symm
          let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
          have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
          rcases hrc_ip with hrc_eq | hrc_eq <;>
            simp only [hnz_b, ↓reduceIte, hwn, hrc_eq, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, ha0, decide_true, hd_nf, hd_nF,
              Bool.and_self, mem_cache_mut, array_as_mut_eq, hidx_mut, lift, hentry_n, hdl_ns, hpl1] at hy
          all_goals
            have hcp1 : CachePure x1 := by
              obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
              refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = pl.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2; exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline; simp [nb1, x1, hrc_eq, hdl_ns_val]
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            have hqx1 : ∀ nb ∈ x1.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing →
                (nb.entry.reach = .Reachable → x1.now.val < nb.since.val + x1.nd.reachable_ms.val) ∧
                (nb.entry.reach = .Delay → x1.now.val < nb.since.val + 5000) ∧
                ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) → x1.now.val < nb.since.val + x1.nd.retrans_ms.val) := by
              intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              by_cases hjp : j = pl.val
              · subst hjp; rw [List.getElem_set_self]; have hrx := hcp.1
                refine ⟨(fun hr => by rw [hrc_eq] at hr; cases hr),
                  (fun hr => by rw [hrc_eq] at hr; cases hr),
                  fun _ => by simp only [x1, nb1]; omega⟩
              · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hqx _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            exact ih x1 hcp1 pl1 (by omega) (by omega) hqx1 y hy
        · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, decide_eq_false ha0,
            hd_nf, hd_nF, Bool.and_false, Bool.false_eq_true, Bool.false_and, hpl1] at hy
          exact ih x hcp pl1 (by omega) (by omega) hqx y hy
    · have hnz_f : (n.address != 0#u128) = false := by have h0 : n.address = 0#u128 := Classical.not_not.mp hnz; simp [h0]
      simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
      exact ih x hcp pl1 (by omega) (by omega) hqx y hy

private theorem timers_quiescent_owed_up_eq {c : _root_.Link.Calls.Config}
    {sp1 st2 : ArrayLink} {qp1 : _root_.Link.Calls.State} (inv_p1 : StateInv c sp1 qp1)
    (hq_sp : TimersQuiescent sp1)
    (htim2 : discovery.Link.timers Mem sp1 sp1.now = ok st2) :
    st2.owed_up_len = sp1.owed_up_len := by
  obtain ⟨s0, -, -, hl0, _, _, _, _, hnoop0, _⟩ :=
    timers_loop0_quiescent sp1.nd.own_len.val inv_p1 0#usize (Nat.zero_le _) (by simp)
  have hs0_id : s0 = sp1 := hnoop0 (fun j _ hj o ho ht hs => hq_sp.1 j hj o ho ht hs)
  subst s0
  obtain ⟨y, hy, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    timers_loop1_quiescent_pure 8 sp1 (cachePure_of_stateInv inv_p1) 0#usize (by decide) rfl
  have hy_up := timers_loop1_quiescent_owed_up_eq 8 sp1 (cachePure_of_stateInv inv_p1) 0#usize (by decide) rfl hq_sp.2.1 y hy
  have htim_u := htim2; unfold discovery.Link.timers at htim_u
  have hsp_re : ({ medium := sp1.medium, address := sp1.address, addresses := sp1.addresses, addresses_len := sp1.addresses_len, neighbours := sp1.neighbours, keep_ms := sp1.keep_ms,
                   nd := { own := sp1.nd.own, own_len := sp1.nd.own_len, cache := sp1.nd.cache, routers := sp1.nd.routers,
                           base_reachable_ms := sp1.nd.base_reachable_ms, reachable_ms := sp1.nd.reachable_ms,
                           retrans_ms := sp1.nd.retrans_ms, cur_hop_limit := sp1.nd.cur_hop_limit,
                           link_mtu := sp1.nd.link_mtu, dad_transmits := sp1.nd.dad_transmits,
                           loopback := sp1.nd.loopback, solicitations := sp1.nd.solicitations,
                           solicit_at := sp1.nd.solicit_at, seed := sp1.nd.seed, generation := sp1.nd.generation,
                           dests := sp1.nd.dests, enabled := sp1.nd.enabled, enabled_at := sp1.nd.enabled_at,
                           rs_delay := sp1.nd.rs_delay, last_rs := sp1.nd.last_rs, ns_unheld := sp1.nd.ns_unheld,
                           dest_next := sp1.nd.dest_next }
                   owed := sp1.owed, owed_start := sp1.owed_start, owed_len := sp1.owed_len,
                   owed_up := sp1.owed_up, owed_up_start := sp1.owed_up_start, owed_up_len := sp1.owed_up_len,
                   now := sp1.now, due := sp1.due, unheld_since := sp1.unheld_since, arp_due := sp1.arp_due } : ArrayLink) = sp1 := by
    cases sp1 with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
  rw [hl0, Std.bind_ok] at htim_u; simp only [uncurry_apply_pair, hsp_re, hy, Std.bind_ok] at htim_u
  obtain ⟨n3, hl2, -, -, -, -, -, -, -, -⟩ :=
    timers_loop2_pure 2 y.nd sp1.now 0#usize (by decide) rfl
  rw [hl2, Std.bind_ok] at htim_u
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  let sol3 : U64 := if ((n3.solicit_at ≤ sp1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ sp1.now.val) then core.num.U64.MAX else n3.solicit_at
  have h1001v : (1001#u64).val = 1001 := rfl
  rw [h1001, Std.bind_ok, elapsed_spec, h1001v, Std.bind_ok] at htim_u
  have hsol_ite : (if (decide (n3.solicit_at ≤ sp1.now) && decide (n3.solicitations = 0#u8) && decide (n3.enabled_at.val + 1001 ≤ sp1.now.val)) = true then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
    dsimp only [sol3]; split_ifs <;> rfl
  rw [hsol_ite, Std.bind_ok] at htim_u
  obtain ⟨d', -, htim_u⟩ := result_bind_eq_ok htim_u
  rw [ok.injEq] at htim_u; subst htim_u; exact hy_up

/-- Bridge for `LinkLayerTop.TopDeps.arrive_dispatch_spec`. -/
theorem arrive_dispatch_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)) :
    ∃ a s' es q',
      linkTakes.arrive s now below = ok (a, s') ∧
      (a = .Done ∨ ∃ x, a = .Up x) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some (max s.now.val now.val)) ∧
      StateInv c s' q' ∧
      s'.now.val = max s.now.val now.val ∧
      (CleanAt c s q (max s.now.val now.val) → CleanAt c s' q' (max s.now.val now.val)) ∧
      ((es.flatMap (_root_.Link.Calls.rfc c).below = [.frame (below.bytes.val.map _root_.Link.ofWire)] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = (match a with | .Up x => [readToIp x] | _ => [])) ∨
       (a = .Done ∧ Machines.Calls.Owes linkTakes s now ∧
        es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es.flatMap (_root_.Link.Calls.rfc c).up = [])) := by
  let b : _root_.Link.Bytes := below.bytes.val.map _root_.Link.ofWire
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := advance_now_val s now
  have hnow_le : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hs_eth : { s with medium := Medium.Ethernet } = s := by
    cases s with
    | mk medium _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have hm := inv.medium; simp only at hm; subst hm; rfl
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep_tick : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hnow_le, m_tick, hm_tick, rfl⟩
  have hrun_tick : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep_tick
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hnow_le).with_missedDeadline m_tick (fun h => hm_tick.mpr (Or.inl h))
  have hclean1 : CleanAt c s q (max s.now.val now.val) → CleanAt c s1 q1 (max s.now.val now.val) := by
    intro hcl
    have hnm1 : q1.nd.missedDeadline = false := missedAt_false hm_tick hcl.1 (hnow1_val.symm ▸ hcl.2.1)
    have := cleanAt_of_not_overdue inv1 hnm1 (by change ¬ q.nd.Overdue c now1.val; rw [hnow1_val]; exact hcl.2.1)
    simpa only [s1, hnow1_val] using this
  -- Unfold arrive through medium check and advance
  have harrive_unfold :
      linkTakes.arrive s now below =
      (do
        let r ← fictionet_proto_link.ethernet.decode below.bytes
        match r with
        | .Ok frame =>
          let cast ← cast_of frame.destination
          let b1 ← match cast with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false
          let b2 ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 frame.destination s1.address
          if b1 && b2 then ok (.Done, s1)
          else match frame.payload with
            | .Typed kind span =>
              let sub ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
                below.bytes { start := span.start, «end» := span.end }
              Link.client Mem s1 frame.source kind cast sub
            | .Llc _ => ok (.Done, s1)
        | .Err _ => ok (.Done, s1)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    have hmed : s.medium = .Ethernet := inv.medium
    simp only [hmed, Std.bind_tc_ok, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hs_eth, advance_spec, s1, now1]; rfl
  rw [harrive_unfold]
  obtain ⟨dec_out, hdec, hreceives⟩ := LinkRfc.eth_receives_rfc below.bytes
  rw [hdec, Std.bind_ok]
  -- Helper: any run of ARP events (`below = [.frame b]` where `f.payload = .typed etherTypeArp _`) contains no `.nd` event!
  have hno_nd_of_arp : ∀ (f : _root_.Link.Eth.Frame) (d_arp : _root_.Link.Bytes)
      (hrec : _root_.Link.Eth.Receives b (.ok f))
      (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp d_arp)
      (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
      ∀ e ∈ xs, ∀ b' f' t' ip icmp out d, e ≠ .nd b' f' t' ip icmp out d := by
    intro f d_arp hrec hpay qa qb xs hr hbel e he b' f' t' ip icmp out d hnd
    subst hnd
    have hb_eq : b' = b := by
      have hm : _root_.Link.Calls.Below.frame b' ∈ xs.flatMap (_root_.Link.Calls.rfc c).below :=
        List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
      rw [hbel, List.mem_singleton] at hm; cases hm; rfl
    subst hb_eq
    -- Extract `Step c _ (.nd b f' t' ip icmp out d) _` from `hr`!
    have hstep_mem : ∀ {S E : Type} {Step : S → E → S → Prop} {x0 xf : S} {l : List E} {ev : E},
        Machines.Rfc.Runs (fun x => x = x0) Step l xf → ev ∈ l → ∃ s_a s_b, Step s_a ev s_b := by
      intro S E Step x0 xf l ev hrun hm
      induction hrun with
      | nil _ => cases hm
      | snoc _ hst ih =>
        rcases List.mem_append.mp hm with h1 | h2
        · exact ih h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
    obtain ⟨sa, sb, hst_nd⟩ := hstep_mem hr he
    have hcar : _root_.Link.Calls.CarriesNd b f' ip icmp := hst_nd.2.1
    have hrec' : _root_.Link.Eth.Receives b (.ok f') := hcar.1
    have hf_eq := eth_receives_ok_det hrec hrec'
    subst hf_eq
    obtain ⟨_, d6, hf6, _, _⟩ := hcar
    rw [hpay] at hf6; cases hf6
  cases dec_out with
  | Err err =>
    dsimp only at hreceives ⊢
    let err' : _root_.Link.Eth.Error := match err with
      | .TooShort => .tooShort | .TooLong => .tooLong | .UndefinedLengthType => .undefinedLengthType
      | .LengthMismatch => .lengthMismatch | .ReservedVid => .reservedVid
    have hstep_bad : _root_.Link.Calls.Step c q1 (.station (.bad b err')) q1 := by
      cases err <;> exact ⟨q1.arp, q1.nd.missedDeadline, ⟨hreceives, rfl⟩, rfl, by cases q1; rfl, fun _ _ _ h => by cases h⟩
    refine ⟨.Done, s1, [.tick now1.val, .station (.bad b err')], q1, rfl, Or.inl rfl,
      .snoc hrun_tick hstep_bad, rfl, rfl,
      fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
      inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
  | Ok frame =>
    dsimp only at hreceives ⊢
    let f : _root_.Link.Eth.Frame :=
      { dst := macOf frame.destination, src := macOf frame.source
        tag := frame.tag.map fun v => _root_.Link.Eth.tciOf (v.val / 256) (v.val % 256)
        payload := match frame.payload with
          | .Typed n sp => .typed n.val (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire)
          | .Llc sp => .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) }
    have hrec_f : _root_.Link.Eth.Receives b (.ok f) := hreceives
    obtain ⟨cast, hcast_ok, hcast_eq, hbr_iff, hmc_iff, huni_iff⟩ := LinkLayerEthArrive.cast_of_spec frame.destination
    rw [hcast_ok, Std.bind_ok]
    have hb1 : ∀ x : fictionet_interface_packets.LinkCast,
        (match x with | .Unicast => ok true | .Multicast => ok false | .Broadcast => ok false) = ok (!isGroupCast x) := fun x => by cases x <;> rfl
    rw [hb1 cast, Std.bind_ok, LinkStationSend.array_ne, Std.bind_ok]
    by_cases hdrop_uni : (!isGroupCast cast) && decide (frame.destination.val ≠ s1.address.val)
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdrop_uni
      have hcast_uni : cast = .Unicast := by cases hcg : cast <;> simp [hcg, isGroupCast] at hdrop_uni ⊢
      have hnot_grp := huni_iff.mp hcast_uni
      have hnrecog : ¬ c.station.recog.Recognizes f.dst := fun hrec => by
        rcases (recognizes_iff_of_stateInv inv1 frame.destination).mp hrec with hg | heq
        · rw [hnot_grp] at hg; cases hg
        · exact hdrop_uni.2 heq
      cases harpf : _root_.Link.Arp.ofFrame f with
      | none =>
        have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
          ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_unrecognized hnrecog, rfl⟩,
            rfl, by cases q1; rfl, fun _ _ _ h => by cases h; exact ⟨fun ⟨h1, _⟩ => hnrecog h1, Or.inl inv1.ipv6_enabled⟩⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ip, rfl, rfl,
          fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
          inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
      | some x =>
        have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
          ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inl hnrecog, rfl⟩,
            rfl, by cases q1; rfl, fun _ _ _ h => by cases h⟩
        refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
          .snoc hrun_tick hstep_ign, rfl, rfl,
          fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
          inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [hdrop_uni, Bool.false_eq_true, ↓reduceIte]
      have hrecog : c.station.recog.Recognizes f.dst := by
        apply (recognizes_iff_of_stateInv inv1 frame.destination).mpr
        cases hg : _root_.Link.Eth.isGroup (macOf frame.destination) with
        | true => exact Or.inl rfl
        | false => right; by_contra hne; apply hdrop_uni; simp [huni_iff.mpr hg, isGroupCast, hne]
      cases hpl : frame.payload with
      | Llc sp =>
        have hf_llc : f.payload = .llc (((below.bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)).map _root_.Link.ofWire) := by simp [f, hpl]
        cases harpf : _root_.Link.Arp.ofFrame f with
        | none =>
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, harpf, handsUp_llc_none hf_llc, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by
                cases h; refine ⟨(fun ⟨_, ⟨_, _, _, d, hfd, _⟩⟩ => by rw [hf_llc] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ip, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
        | some x =>
          have hstep_ign : _root_.Link.Calls.Step c q1 (.station (.arpIgnored b f)) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline, ⟨hrec_f, ⟨x, harpf⟩, Or.inr ⟨_, hf_llc⟩, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by cases h⟩
          refine ⟨.Done, s1, [.tick now1.val, .station (.arpIgnored b f)], q1, rfl, Or.inl rfl,
            .snoc hrun_tick hstep_ign, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
      | Typed kind span =>
        dsimp only
        obtain ⟨hb1_le, hb2_le⟩ := eth_decode_typed_bounds below.bytes hdec hpl
        obtain ⟨sub, hsub_ok, hsub_val⟩ := eth_slice_range_spec below.bytes span.start span.end hb1_le hb2_le
        rw [hsub_ok, Std.bind_ok]
        have hf_typed : f.payload = .typed kind.val (sub.val.map _root_.Link.ofWire) := by simp [f, hpl, hsub_val]
        unfold Link.client
        obtain ⟨o_in, ho_in, ho4, ho6, ho_none⟩ := input_of_spec kind cast sub
        rw [ho_in, Std.bind_ok]
        by_cases hk4 : kind = IPV4
        · rw [ho4 hk4]
          have hne6 : kind ≠ IPV6 := fun h => by have := hk4.symm.trans h; simp [IPV4, IPV6] at this
          simp only [hne6, ↓reduceIte]
          have hf_v4 : f.payload = .typed _root_.Link.Eth.etherTypeIPv4 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk4, ipv4_val]
          have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv4 sub cast))))) q1 :=
            ⟨q1.arp, q1.nd.missedDeadline,
              ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hf_v4]; decide,
               handsUp_typed_ipv4 hrecog hf_v4 hcast_eq, rfl⟩,
              rfl, by cases q1; rfl, fun _ _ _ h => by
                cases h; refine ⟨(fun ⟨_, ⟨_, _, _, d, hfd, _⟩⟩ => by rw [hf_v4] at hfd; cases hfd), Or.inl inv1.ipv6_enabled⟩⟩
          refine ⟨.Up (.Packet (.Ipv4 sub cast)), s1,
            [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv4 sub cast))))], q1,
            rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl,
            fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
            inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hk6 : kind = IPV6
          · rw [ho6 hk6]; simp only [hk6, ↓reduceIte]
            have hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hk6, ipv6_val]
            by_cases hup_pos : 0 < s.owed_up_len.val
            · -- `0 < s.owed_up_len.val`: `owes_of_up_pos` IMMEDIATELY gives `Owes linkTakes s now` on any early return!
              obtain ⟨handled, s', hdisc_ok, hfalse, htrue⟩ :=
                LinkLayerNdRecv.discovery_spec (ndRecvDeps c) inv1 b f frame.source sub hrec_f hrecog hf_v6
              rw [hdisc_ok]; simp only [Std.bind_tc_ok, Std.bind_ok]
              cases handled with
              | false =>
                obtain ⟨henv_none, hs'_eq⟩ := hfalse rfl; subst hs'_eq
                have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                  cases hcg : cast with
                  | Unicast => exact (huni_iff.mp hcg).symm
                  | Multicast => exact (hmc_iff.mp hcg).2.symm
                  | Broadcast => show true = _root_.Link.Eth.isGroup (macOf frame.destination); rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
                have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 :=
                  ⟨q1.arp, q1.nd.missedDeadline,
                    ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hf_v6]; decide,
                     handsUp_typed_ipv6 hrecog hf_v6 hgrp_eq, rfl⟩,
                    rfl, by cases q1; rfl, fun _ _ _ h => by
                      cases h; exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_none hnd, Or.inl inv1.ipv6_enabled⟩⟩
                refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))), s1,
                  [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))], q1,
                  rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl,
                  fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
                  inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
              | true =>
                rcases htrue rfl with
                  ⟨es2, q', hrun2, hsil2, hcl2, _, inv', _, _⟩ |
                  ⟨es2, q', hrun2, hbel2, hab2, hup2, hdn2, htm2, hcl2, _, inv'⟩
                · have hs'_now : s'.now.val = max s.now.val now.val := by
                    rw [← inv'.clock_eq, runs_clock_const hrun2 (fun e he => (hsil2 e he).2.2.2.2) rfl, hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick hrun2,
                    by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
                    by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ (hsil2 e h2).2.2.2.2,
                    inv', hs'_now, ?_,
                    Or.inr ⟨rfl, owes_of_up_pos inv now hup_pos,
                      by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
                      by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl⟩⟩
                  intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm', hnod'⟩ := hcl2 hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1)
                  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                  rwa [hs'_now] at this
                · have hs'_now : s'.now.val = max s.now.val now.val := by
                    rw [← inv'.clock_eq, runs_clock_const hrun2 htm2 rfl, hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick hrun2,
                    by rw [List.flatMap_append, hab2]; rfl,
                    by rw [List.flatMap_append, hdn2]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm2 e h2,
                    inv', hs'_now, ?_,
                    Or.inl ⟨by rw [List.flatMap_append, hbel2]; rfl, by rw [List.flatMap_append, hup2]; rfl⟩⟩
                  intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm', hnod'⟩ := hcl2 hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1)
                  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                  rwa [hs'_now] at this
            · -- `s.owed_up_len = 0`: unfold `discovery` directly! `owed_up_len` stays `≤ 12 < 16` throughout,
              -- so early return ONLY happens when `prune_owed s1` leaves `owed_len = 8` (`owes_of_prune_owed_full`)!
              have hup0 : s.owed_up_len.val = 0 := by omega
              obtain ⟨env_opt, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec sub
              unfold discovery.Link.discovery
              rw [henv_ok, Std.bind_ok]
              cases env_opt with
              | none =>
                simp only [Std.bind_ok]
                have hgrp_eq : isGroupCast cast = _root_.Link.Eth.isGroup f.dst := by
                  cases hcg : cast with
                  | Unicast => exact (huni_iff.mp hcg).symm
                  | Multicast => exact (hmc_iff.mp hcg).2.symm
                  | Broadcast => show true = _root_.Link.Eth.isGroup (macOf frame.destination); rw [hbr_iff.mp hcg, _root_.Link.Eth.isGroup_broadcast]
                have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))) q1 :=
                  ⟨q1.arp, q1.nd.missedDeadline,
                    ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hf_v6]; decide,
                     handsUp_typed_ipv6 hrecog hf_v6 hgrp_eq, rfl⟩,
                    rfl, by cases q1; rfl, fun _ _ _ h => by
                      cases h; exact ⟨fun ⟨_, hnd⟩ => envelope_none_not_carriesNd b f sub hf_v6 henv_ok hnd, Or.inl inv1.ipv6_enabled⟩⟩
                refine ⟨.Up (.Packet (.Ipv6 sub (isGroupCast cast))), s1,
                  [.tick now1.val, .station (.ip b f (some (readIpInput (.Ipv6 sub (isGroupCast cast)))))], q1,
                  rfl, Or.inr ⟨_, rfl⟩, .snoc hrun_tick hstep_ip, rfl, rfl,
                  fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
                  inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩
              | some env =>
                obtain ⟨hstart, hlt, hend, -, hsize, hmatch, hkind⟩ := henv_spec
                have hcarries :
                    let ip : _root_.Link.Nd.IpFields :=
                      { src := ip6Of env.source, dst := ip6Of env.destination,
                        hopLimit := env.hop_limit.val,
                        extensionHeaders := LinkLayerReceive.wireSlice sub 40 env.start.val,
                        securityOverhead := 0, checksumDestination := none }
                    let icmp := LinkLayerReceive.wireSlice sub env.start.val env.end.val
                    _root_.Link.Calls.CarriesNd b f ip icmp :=
                  ⟨hrec_f, sub.val.map _root_.Link.ofWire, hf_v6, hmatch, hkind⟩
                have hlen8 : ∀ x : ArrayLink, Slice.len x.owed.to_slice = 8#usize := fun x =>
                  UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
                have howed_up_16 : OWED_UP = 16#usize := UScalar.eq_of_val_eq (by simp [OWED_UP])
                simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8 s1]
                -- Phase 1: `if s1.owed_len = 8 then prune_owed s1 else ok s1`
                -- Notice `sp1.owed_up_len ≤ 12 < 16` AND when `s1.owed_len = 8`, `TimersQuiescent sp1` holds!
                have hphase1 : ∃ sp1 es_p1 qp1,
                    (if s1.owed_len = 8#usize then discovery.Link.prune_owed Mem s1 now1 else ok s1) = ok sp1 ∧
                    sp1.now = now1 ∧ sp1.owed_up_len.val ≤ 12 ∧
                    Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_p1 qp1 ∧
                    (∀ e ∈ es_p1, LinkLayerNdRecv.SilentAt c now1.val e) ∧
                    StateInv c sp1 qp1 ∧
                    (s1.owed_len = 8#usize → TimersQuiescent sp1) ∧
                    (sp1.owed_len.val = 8 → Machines.Calls.Owes linkTakes s now) := by
                  by_cases hfull0 : s1.owed_len = 8#usize
                  · obtain ⟨sp1, es_p1, qp1, hpr1, hrun_p1, hsil_p1, hsp1_now, -, -, -, _, inv_p1⟩ :=
                      LinkLayerNdCore.prune_owed_spec inv1
                    -- Show `sp1.owed_up_len ≤ 12` and `TimersQuiescent sp1` via `timers_owed_up_le_add12` + `prune_owed_preserves_quiescent`!
                    have ht_ex : ∃ s_t q_t,
                        (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s_t ∧
                        s_t.now = s1.now ∧ s_t.owed_up_len.val ≤ 12 ∧ TimersQuiescent s_t ∧ StateInv c s_t q_t ∧
                        (if s_t.now ≥ s_t.due then discovery.Link.timers Mem s_t s_t.now else ok s_t) = ok s_t := by
                      by_cases hdue : s1.due ≤ s1.now
                      · obtain ⟨s_t, -, q_t, htim, -, -, hnow_t, _, _, _, _, _, _, _, _, inv_t, hq_t, hidem, _⟩ :=
                          timers_quiescent_full inv1 hdue
                        have hb12 := (timers_owed_up_le_add12 inv1 htim).1
                        have hle12 : s_t.owed_up_len.val ≤ 12 := by change s_t.owed_up_len.val ≤ s.owed_up_len.val + 12 at hb12; omega
                        refine ⟨s_t, q_t, by rw [ite_eq_left hdue]; exact htim, hnow_t, hle12, hq_t (by omega), inv_t, ?_⟩
                        by_cases hd2 : s_t.due ≤ s_t.now
                        · rw [ite_eq_left hd2]; exact hidem (by omega)
                        · rw [ite_eq_right hd2]
                      · exact ⟨s1, q1, by rw [ite_eq_right hdue], rfl, by change s.owed_up_len.val ≤ 12; omega,
                          timersQuiescent_of_lt_due inv1 (by by_contra hge; exact hdue (by scalar_tac)), inv1, by rw [ite_eq_right hdue]⟩
                    obtain ⟨s_t, q_t, hs_t, hs_t_now, hst_le12, hq_st, inv_t, hs_t_idem⟩ := ht_ex
                    have hpr_st : discovery.Link.prune_owed Mem s_t s_t.now = ok sp1 := by
                      have hpr_u := hpr1; unfold discovery.Link.prune_owed at hpr_u ⊢
                      rw [hs_t, Std.bind_ok] at hpr_u
                      rw [hs_t_idem, Std.bind_ok, hs_t_now]; exact hpr_u
                    have hq_sp1 : TimersQuiescent sp1 := prune_owed_preserves_quiescent inv_t hpr_st hq_st
                    have hsp1_le12 : sp1.owed_up_len.val ≤ 12 := by
                      rw [prune_owed_owed_up_eq_of_idem inv_t hs_t_idem hpr_st]; exact hst_le12
                    exact ⟨sp1, es_p1, qp1, by rw [ite_eq_left hfull0]; exact hpr1, hsp1_now, hsp1_le12,
                      hrun_p1, hsil_p1, inv_p1, fun _ => hq_sp1, fun h8 => owes_of_prune_owed_full inv now hpr1 h8⟩
                  · have hlt8 : s1.owed_len.val < 8 := by
                      have := inv1.owed_len_le; have : s1.owed_len.val ≠ 8 := fun h => hfull0 (UScalar.eq_of_val_eq h); omega
                    exact ⟨s1, [], q1, by rw [ite_eq_right hfull0], rfl, by change s.owed_up_len.val ≤ 12; omega,
                      .nil rfl, by simp, inv1, fun h => absurd h hfull0, fun h8 => by omega⟩
                obtain ⟨sp1, es_p1, qp1, hp1_ok, hsp1_now, hsp1_le12, hrun_p1, hsil_p1, inv_p1, hq_p1, howes_p1⟩ := hphase1
                rw [hp1_ok, Std.bind_ok, hlen8 sp1, howed_up_16]
                have hup1_ne16 : sp1.owed_up_len ≠ 16#usize := fun h => by have : sp1.owed_up_len.val = 16 := congrArg UScalar.val h; omega
                by_cases hfull1 : sp1.owed_len = 8#usize
                · simp only [hfull1, decide_true, Bool.true_or, ↓reduceIte, Std.bind_ok]
                  have h8 : sp1.owed_len.val = 8 := by rw [hfull1]; rfl
                  refine ⟨.Done, sp1, [.tick now1.val] ++ es_p1, qp1, rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick hrun_p1,
                    by rw [List.flatMap_append, flatMap_silent_above hsil_p1]; rfl,
                    by rw [List.flatMap_append, flatMap_silent_down hsil_p1]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ (hsil_p1 e h2).2.2.2.2,
                    inv_p1, by rw [hsp1_now]; exact hnow1_val, ?_,
                    Or.inr ⟨rfl, howes_p1 h8,
                      by rw [List.flatMap_append, flatMap_silent_below hsil_p1]; rfl,
                      by rw [List.flatMap_append, flatMap_silent_up hsil_p1]; rfl⟩⟩
                  intro hclean
                  have hcl1 := hclean1 hclean
                  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_p1 hsil_p1 hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                  have := cleanAt_of_not_overdue inv_p1 hnm' (by rw [hsp1_now]; exact hnod')
                  rwa [hsp1_now, hnow1_val] at this
                · simp only [decide_eq_false hfull1, decide_eq_false hup1_ne16, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                  have hsp1_lt8 : sp1.owed_len.val < 8 := by
                    have := inv_p1.owed_len_le; have : sp1.owed_len.val ≠ 8 := fun h => hfull1 (UScalar.eq_of_val_eq h); omega
                  -- Phase 2: `if now1 ≥ sp1.due then timers sp1 else ok sp1`, then `if s2.owed_len = 8 then prune_owed else s2`!
                  -- Because `sp1.owed_len < 8` AND (`s1.owed_len = 8 → TimersQuiescent sp1` OR `s1.owed_len < 8 → sp1 = s1` with `owed_up_len = 0`),
                  -- `s2` STILL has `s2.owed_len < 8` AND `s2.owed_up_len ≤ 12 < 16` AND `TimersQuiescent s2`!
                  have hphase2 : ∃ s2 es_p2 q2,
                      (if now1 ≥ sp1.due then do
                        let self1 ← discovery.Link.timers Mem sp1 now1
                        let self2 ← if self1.owed_len = Slice.len self1.owed.to_slice then discovery.Link.prune_owed Mem self1 now1 else ok self1
                        if (self2.owed_len = Slice.len self2.owed.to_slice) || (self2.owed_up_len = 16#usize)
                        then ok (true, self2)
                        else do
                          let b_l ← nd.Nd.listens Mem self2.nd env.destination
                          let b1 ← nd.is_multicast env.source
                          if ((¬ b_l) || (env.source = 1#u128)) || b1 then ok (true, self2)
                          else do
                            let s4 ← nd.Nd.owned Mem self2.nd
                            let s5 ← lift (Array.to_slice self2.nd.dests)
                            let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref self2.nd.cache
                            let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref self2.nd.routers
                            let o1 ← ndwire.read sub env s4 s5 s6 s7
                            match o1 with
                            | none => ok (true, self2)
                            | some read => do
                              let self3 ← if self2.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem self2 now1 else ok self2
                              match read.header with
                              | .RouterSolicitation => ok (true, self3)
                              | .RouterAdvertisement _ _ _ _ _ _ => do let self4 ← discovery.Link.router_advertised Mem self3 now1 env read; ok (true, self4)
                              | .NeighborSolicitation target => do let self4 ← discovery.Link.solicited Mem self3 now1 env target read.slla; ok (true, self4)
                              | .NeighborAdvertisement router solicited overrides target => do let self4 ← discovery.Link.advertised Mem self3 now1 target (router, solicited, overrides) read.tlla; ok (true, self4)
                              | .Redirect target destination => do let self4 ← discovery.Link.redirected Mem self3 now1 target destination read.tlla; ok (true, self4)
                      else do
                        let b_l ← nd.Nd.listens Mem sp1.nd env.destination
                        let b1 ← nd.is_multicast env.source
                        if ((¬ b_l) || (env.source = 1#u128)) || b1 then ok (true, sp1)
                        else do
                          let s4 ← nd.Nd.owned Mem sp1.nd
                          let s5 ← lift (Array.to_slice sp1.nd.dests)
                          let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref sp1.nd.cache
                          let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref sp1.nd.routers
                          let o1 ← ndwire.read sub env s4 s5 s6 s7
                          match o1 with
                          | none => ok (true, sp1)
                          | some read => do
                            let self3 ← if sp1.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem sp1 now1 else ok sp1
                            match read.header with
                            | .RouterSolicitation => ok (true, self3)
                            | .RouterAdvertisement _ _ _ _ _ _ => do let self4 ← discovery.Link.router_advertised Mem self3 now1 env read; ok (true, self4)
                            | .NeighborSolicitation target => do let self4 ← discovery.Link.solicited Mem self3 now1 env target read.slla; ok (true, self4)
                            | .NeighborAdvertisement router solicited overrides target => do let self4 ← discovery.Link.advertised Mem self3 now1 target (router, solicited, overrides) read.tlla; ok (true, self4)
                            | .Redirect target destination => do let self4 ← discovery.Link.redirected Mem self3 now1 target destination read.tlla; ok (true, self4)) = ok (true, s2) ∧
                      Machines.Rfc.Runs (fun x => x = qp1) (_root_.Link.Calls.Step c) es_p2 q2 ∧
                      es_p2.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
                      es_p2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
                      es_p2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
                      es_p2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
                      (∀ e ∈ es_p2, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
                      (qp1.nd.missedDeadline = false → ¬ qp1.nd.Overdue c now1.val →
                        q2.nd.missedDeadline = false ∧ ¬ q2.nd.Overdue c now1.val) ∧
                      StateInv c s2 q2 := by
                    by_cases hdue1 : now1 ≥ sp1.due
                    · rw [ite_eq_left hdue1]
                      have hdue_v : sp1.due.val ≤ sp1.now.val := by rw [hsp1_now]; scalar_tac
                      obtain ⟨st2, es_t2, qt2, htim2, hrun_t2, hsil_t2, hst2_now, _, _, _, _, _, _, _, _, inv_t2, hq_t2, _, _⟩ :=
                        timers_quiescent_full inv_p1 hdue_v
                      have htim2' : discovery.Link.timers Mem sp1 now1 = ok st2 := hsp1_now ▸ htim2
                      rw [htim2', Std.bind_ok, hlen8 st2]
                      -- Show `st2.owed_len < 8` (timers never increases `owed_len`) and `st2.owed_up_len ≤ 12`!
                      have hst2_owed_lt8 : st2.owed_len.val < 8 := by
                        have hst2_le := (timers_owed_up_le_add12 inv_p1 htim2).2
                        omega
                      have hst2_up_le12 : st2.owed_up_len.val ≤ 12 := by
                        by_cases hfull0 : s1.owed_len = 8#usize
                        · -- `TimersQuiescent sp1` holds! So `timers_loop0` is a no-op and `neighbour_timer` never fires -> `st2.owed_up_len = sp1.owed_up_len ≤ 12`!
                          rw [timers_quiescent_owed_up_eq inv_p1 (hq_p1 hfull0) htim2]; exact hsp1_le12
                        · -- `s1.owed_len ≠ 8`: `sp1 = s1` has `owed_up_len = 0` -> `timers_owed_up_le_add12` gives `≤ 12`!
                          rw [ite_eq_right hfull0, ok.injEq] at hp1_ok; subst hp1_ok
                          have hb12 := (timers_owed_up_le_add12 inv1 htim2).1
                          change st2.owed_up_len.val ≤ s.owed_up_len.val + 12 at hb12; omega
                      have hst2_ne8 : st2.owed_len ≠ 8#usize := fun h => by have : st2.owed_len.val = 8 := congrArg UScalar.val h; omega
                      have hst2_ne16 : st2.owed_up_len ≠ 16#usize := fun h => by have : st2.owed_up_len.val = 16 := congrArg UScalar.val h; omega
                      rw [ite_eq_right hst2_ne8, Std.bind_ok, hlen8 st2]
                      simp only [decide_eq_false hst2_ne8, decide_eq_false hst2_ne16, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨s_out, es_d, q_out, hdisp, hrun_d, hbel_d, hab_d, hup_d, hdn_d, htm_d, hcl_d, _, inv_out⟩ :=
                        LinkLayerNdRecv.discovery_read_dispatch_spec (ndRecvDeps c) inv_t2 b f sub env
                          hstart hlt hend hsize hst2_owed_lt8 (by omega) (hq_t2 (by omega)) hcarries hrecog
                      have hdisp' := (hst2_now.trans hsp1_now) ▸ hdisp
                      refine ⟨s_out, es_t2 ++ es_d, q_out, hdisp', LinkLayerState.runs_append hrun_t2 hrun_d,
                        by rw [List.flatMap_append, flatMap_silent_below (hsp1_now ▸ hsil_t2), List.nil_append, hbel_d],
                        by rw [List.flatMap_append, flatMap_silent_above (hsp1_now ▸ hsil_t2), List.nil_append, hab_d],
                        by rw [List.flatMap_append, flatMap_silent_up (hsp1_now ▸ hsil_t2), List.nil_append, hup_d],
                        by rw [List.flatMap_append, flatMap_silent_down (hsp1_now ▸ hsil_t2), List.nil_append, hdn_d],
                        fun e he => (List.mem_append.mp he).elim
                          (fun h1 => hsp1_now ▸ (hsil_t2 e h1).2.2.2.2)
                          (fun h2 => (hst2_now.trans hsp1_now) ▸ htm_d e h2),
                        fun hnm hnod => by
                          obtain ⟨h1, h2⟩ := runs_silent_preserves_not_overdue hrun_t2 (hsp1_now ▸ hsil_t2) hnm hnod (owedNsMatched_of_stateInv inv_p1)
                          obtain ⟨h3, h4⟩ := hcl_d h1 ((hst2_now.trans hsp1_now).symm ▸ h2)
                          exact ⟨h3, (hst2_now.trans hsp1_now) ▸ h4⟩,
                        inv_out⟩
                    · rw [ite_eq_right hdue1]
                      have hlt_due : sp1.now.val < sp1.due.val := by rw [hsp1_now]; scalar_tac
                      obtain ⟨s_out, es_d, q_out, hdisp, hrun_d, hbel_d, hab_d, hup_d, hdn_d, htm_d, hcl_d, _, inv_out⟩ :=
                        LinkLayerNdRecv.discovery_read_dispatch_spec (ndRecvDeps c) inv_p1 b f sub env
                          hstart hlt hend hsize hsp1_lt8 (by omega) (timersQuiescent_of_lt_due inv_p1 hlt_due) hcarries hrecog
                      exact ⟨s_out, es_d, q_out, hsp1_now ▸ hdisp, hrun_d, hbel_d, hab_d, hup_d, hdn_d,
                        fun e he => hsp1_now ▸ htm_d e he,
                        fun hnm hnod => by obtain ⟨h1, h2⟩ := hcl_d hnm (hsp1_now.symm ▸ hnod); exact ⟨h1, hsp1_now ▸ h2⟩,
                        inv_out⟩
                  obtain ⟨s2, es_p2, q2, hp2_ok, hrun_p2, hbel_p2, hab_p2, hup_p2, hdn_p2, htm_p2, hcl_p2, inv_p2⟩ := hphase2
                  have htm_all : ∀ e ∈ es_p1 ++ es_p2, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val :=
                    fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_p1 e h1).2.2.2.2) (htm_p2 e)
                  have hs2_now : s2.now.val = max s.now.val now.val := by
                    rw [← inv_p2.clock_eq, runs_clock_const (LinkLayerState.runs_append hrun_p1 hrun_p2) htm_all rfl, hnow1_val]
                  have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.tick now1.val] ++ (es_p1 ++ es_p2)) q2 :=
                    LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_p1 hrun_p2)
                  -- Note: `hp2_ok` evaluates the rest of `discovery` to `ok (true, s2)`!
                  simp only [array_as_ref_eq, Std.bind_ok, bind_tc_ok] at hp2_ok
                  refine ⟨.Done, s2, [.tick now1.val] ++ (es_p1 ++ es_p2), q2, ?_, Or.inl rfl,
                    hrun_all,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_above hsil_p1, hab_p2]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_down hsil_p1, hdn_p2]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm_all e h2,
                    inv_p2, hs2_now, ?_,
                    Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_below hsil_p1, hbel_p2]; rfl,
                      by rw [List.flatMap_append, List.flatMap_append, flatMap_silent_up hsil_p1, hup_p2]; rfl⟩⟩
                  · exact (show ∀ {α β : Type} {r : Result α} {a : α} {f : α → Result β}, r = ok a → (r >>= f) = f a from
                      fun h => by rw [h, bind_tc_ok]) hp2_ok
                  · intro hclean
                    have hcl1 := hclean1 hclean
                    obtain ⟨hnm1, hnod1⟩ := runs_silent_preserves_not_overdue hrun_p1 hsil_p1 hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                    obtain ⟨hnm2, hnod2⟩ := hcl_p2 hnm1 hnod1
                    have := cleanAt_of_not_overdue inv_p2 hnm2 (by rw [hs2_now, ← hnow1_val]; exact hnod2)
                    rwa [hs2_now] at this
          · rw [ho_none hk4 hk6]
            by_cases hkarp : kind = ARP
            · simp only [hkarp, ↓reduceIte]
              have hf_arp : f.payload = .typed _root_.Link.Eth.etherTypeArp (sub.val.map _root_.Link.ofWire) := by rw [hf_typed, hkarp, arp_val]
              rcases LinkLayerArp.arp_frame_spec inv1 b f sub hrec_f hrecog hf_arp with
                ⟨hfull, harpf_eq⟩ | ⟨_, s', es2, q', harpf_ok, hrun2, hbel2, hab2, hup2, hdn2, htm2, inv'⟩
              · rw [harpf_eq]
                obtain ⟨s2, es_pr, q2, hpr_ok, hrun_pr, hsil_pr, hs2_now, -, -, -, -, inv2⟩ :=
                  LinkLayerNdCore.prune_owed_spec inv1
                have hbel_pr := flatMap_silent_below hsil_pr
                have hab_pr := flatMap_silent_above hsil_pr
                have hup_pr := flatMap_silent_up hsil_pr
                have hdn_pr := flatMap_silent_down hsil_pr
                have htm_pr : ∀ e ∈ es_pr, (_root_.Link.Calls.rfc c).time e = none ∨
                    (_root_.Link.Calls.rfc c).time e = some s1.now.val := fun e he => (hsil_pr e he).2.2.2.2
                have hcl_pr : CleanAt c s1 q1 s1.now.val → CleanAt c s2 q2 s1.now.val := fun hclean => by
                  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_pr hsil_pr hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv1)
                  exact hs2_now ▸ cleanAt_of_not_overdue inv2 hnm' (hs2_now.symm ▸ hnod')
                rw [hpr_ok, Std.bind_ok]
                by_cases hfull2 : s2.owed_len = 8#usize
                · rw [ite_eq_left hfull2, Std.bind_ok]
                  have hfull2_v : s2.owed_len.val = 8 := by rw [hfull2]; rfl
                  have howes : Machines.Calls.Owes linkTakes s now := owes_of_prune_owed_full inv now hpr_ok hfull2_v
                  refine ⟨.Done, s2, [.tick now1.val] ++ es_pr, q2, rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick hrun_pr,
                    by rw [List.flatMap_append, hab_pr]; rfl,
                    by rw [List.flatMap_append, hdn_pr]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · exact hnow1_val ▸ htm_pr e h2,
                    inv2, by rw [hs2_now]; exact hnow1_val,
                    fun hclean => hnow1_val ▸ hcl_pr (hnow1_val.symm ▸ hclean1 hclean),
                    Or.inr ⟨rfl, howes,
                      by rw [List.flatMap_append, hbel_pr]; rfl,
                      by rw [List.flatMap_append, hup_pr]; rfl⟩⟩
                · rw [ite_eq_right hfull2]
                  have hlt8 : s2.owed_len.val < 8 := by
                    have := inv2.owed_len_le
                    have : s2.owed_len.val ≠ 8 := fun h => hfull2 (UScalar.eq_of_val_eq h)
                    omega
                  obtain ⟨s', es_a, q', harp_ok, hrun_a, hbel_a, hab_a, hup_a, hdn_a, htm_a, inv'⟩ :=
                    LinkLayerArp.arp_spec inv2 b f sub hrec_f hrecog hf_arp hlt8
                  rw [hs2_now] at harp_ok
                  rw [harp_ok, Std.bind_ok]
                  have hno_nd_a := hno_nd_of_arp f _ hrec_f hf_arp q2 q' es_a hrun_a hbel_a
                  have hs'_now : s'.now.val = max s.now.val now.val := by
                    rw [← inv'.clock_eq, runs_clock_const hrun_a (by simpa [hs2_now] using htm_a) (by rw [inv2.clock_eq, hs2_now]), hnow1_val]
                  refine ⟨.Done, s', [.tick now1.val] ++ (es_pr ++ es_a), q', rfl, Or.inl rfl,
                    LinkLayerState.runs_append hrun_tick (LinkLayerState.runs_append hrun_pr hrun_a),
                    by rw [List.flatMap_append, List.flatMap_append, hab_pr, hab_a]; rfl,
                    by rw [List.flatMap_append, List.flatMap_append, hdn_pr, hdn_a]; rfl,
                    fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                      · rcases List.mem_append.mp h2 with hp | ha
                        · exact hnow1_val ▸ htm_pr e hp
                        · exact hnow1_val ▸ (by simpa [hs2_now] using htm_a e ha),
                    inv', hs'_now, ?_,
                    Or.inl ⟨by rw [List.flatMap_append, List.flatMap_append, hbel_pr, hbel_a]; rfl,
                      by rw [List.flatMap_append, List.flatMap_append, hup_pr, hup_a]; rfl⟩⟩
                  intro hclean
                  have hcl2 := hcl_pr (hnow1_val.symm ▸ hclean1 hclean)
                  obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun_a hab_a hup_a hdn_a
                    (by simpa [hs2_now] using htm_a) hno_nd_a hcl2.1 hcl2.2.1 (owedNsMatched_of_stateInv inv2)
                  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                  rwa [hs'_now] at this
              · rw [harpf_ok, Std.bind_ok]
                have hno_nd_2 := hno_nd_of_arp f _ hrec_f hf_arp q1 q' es2 hrun2 hbel2
                have hs'_now : s'.now.val = max s.now.val now.val := by
                  rw [← inv'.clock_eq, runs_clock_const hrun2 htm2 rfl, hnow1_val]
                refine ⟨.Done, s', [.tick now1.val] ++ es2, q', rfl, Or.inl rfl,
                  LinkLayerState.runs_append hrun_tick hrun2,
                  by rw [List.flatMap_append, hab2]; rfl,
                  by rw [List.flatMap_append, hdn2]; rfl,
                  fun e he => by
                    rcases List.mem_append.mp he with h1 | h2
                    · simp at h1; subst h1; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
                    · exact hnow1_val ▸ htm2 e h2,
                  inv', hs'_now, ?_,
                  Or.inl ⟨by rw [List.flatMap_append, hbel2]; rfl, by rw [List.flatMap_append, hup2]; rfl⟩⟩
                intro hclean
                have hcl1 := hclean1 hclean
                obtain ⟨hnm', hnod'⟩ := runs_no_nd_preserves_not_overdue hrun2 hab2 hup2 hdn2 htm2 hno_nd_2
                  hcl1.1 (by rw [hnow1_val]; exact hcl1.2.1) (owedNsMatched_of_stateInv inv1)
                have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now, ← hnow1_val]; exact hnod')
                rwa [hs'_now] at this
            · simp only [hkarp, ↓reduceIte]
              have hne4_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv4 := fun h => hk4 (UScalar.eq_of_val_eq (by rw [h, ipv4_val]))
              have hne6_v : kind.val ≠ _root_.Link.Eth.etherTypeIPv6 := fun h => hk6 (UScalar.eq_of_val_eq (by rw [h, ipv6_val]))
              have hnearp_v : kind.val ≠ _root_.Link.Eth.etherTypeArp := fun h => hkarp (UScalar.eq_of_val_eq (by rw [h, arp_val]))
              have hstep_ip : _root_.Link.Calls.Step c q1 (.station (.ip b f none)) q1 :=
                ⟨q1.arp, q1.nd.missedDeadline,
                  ⟨hrec_f, by simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hf_typed, hnearp_v],
                   handsUp_typed_other hf_typed hne4_v hne6_v, rfl⟩,
                  rfl, by cases q1; rfl, fun _ _ _ h => by
                    cases h; refine ⟨fun ⟨_, ⟨_, _, _, d, hfd, _⟩⟩ => by rw [hf_typed] at hfd; exact hne6_v (_root_.Link.Eth.Payload.typed.inj hfd).1, Or.inl inv1.ipv6_enabled⟩⟩
              refine ⟨.Done, s1, [.tick now1.val, .station (.ip b f none)], q1, rfl, Or.inl rfl,
                .snoc hrun_tick hstep_ip, rfl, rfl,
                fun e he => by simp at he; rcases he with rfl | rfl; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val]); exact Or.inl rfl,
                inv1, hnow1_val, hclean1, Or.inl ⟨rfl, rfl⟩⟩


end LinkLayerNdBridge
