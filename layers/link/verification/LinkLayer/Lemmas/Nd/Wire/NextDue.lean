import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `next_due_loop0_spec`, `next_due_loop1_spec`, `next_due_loop2_spec`, `next_due_spec`, `dadRefusedPassed`, `dadReadyPred`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdWire

/-! ### `next_due` specification -/

theorem next_due_loop0_spec (due : U64) (owned : Slice nd.Own) (k : Usize)
    (hk : k.val ≤ owned.val.length) :
    ∃ d, discovery.Link.next_due_loop0 due owned k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < owned.val.length → ∀ o, owned.val[i]? = some o →
        o.state = .Tentative → d.val ≤ o.deadline.val := by
  generalize hn : owned.val.length - k.val = n
  induction n generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop0
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m ih =>
    unfold discovery.Link.next_due_loop0
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    rw [hidx, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    cases hst : o.state with
    | Tentative =>
      simp only [Std.bind_ok, Bool.true_and]
      by_cases hcmp : o.deadline < due
      · simp only [hcmp, decide_true, ↓reduceIte, Std.bind_ok, hk1]
        have hlt_d : o.deadline.val < due.val := by scalar_tac
        obtain ⟨d, hrec, hdle, hall⟩ := ih o.deadline k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt o' ho' host => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho'; cases ho'; exact hdle
        · exact hall i (by omega) hilt o' ho' host
      · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
        have hge_d : due.val ≤ o.deadline.val := by
          by_contra h; apply hcmp; scalar_tac
        obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
        refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho'; cases ho'; omega
        · exact hall i (by omega) hilt o' ho' host
    | Assigned =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at host; cases host
      · exact hall i (by omega) hilt o' ho' host
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at host; cases host
      · exact hall i (by omega) hilt o' ho' host

theorem next_due_loop1_spec (s : ArrayLink) (due : U64) (cache : Slice nd.Neighbour6) (k : Usize)
    (hk : k.val ≤ cache.val.length) :
    ∃ d, discovery.Link.next_due_loop1 Mem s.medium s.address s.addresses s.addresses_len
        s.ipv4_broadcasts s.neighbours s.keep_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.loopback s.nd.solicitations s.nd.solicit_at
        s.nd.seed s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due
        due cache k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < cache.val.length → ∀ n, cache.val[i]? = some n →
        n.address ≠ 0#u128 →
        d.val ≤ n.deadline.val ∧
        (n.want_ns ≠ .Nothing →
          d.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)) := by
  generalize hm : cache.val.length - k.val = m
  induction m generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop1
    have hge : ¬ (k < Slice.len cache) := by
      intro hlt; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.next_due_loop1
    have hlt_nat : k.val < cache.val.length := by omega
    have hlt : k < Slice.len cache := by
      have : k.val < (Slice.len cache).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, hidx, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simpa [Slice.length] using hlt_nat))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem hlt_nat, hn_eq]
    rw [hidx, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    by_cases hnz : n.address != 0#u128
    · simp only [hnz, ↓reduceIte]
      have hne0 : n.address ≠ 0#u128 := by simpa [bne_iff_ne] using hnz
      let due2 := if n.deadline < due then n.deadline else due
      have hdue2_le_due : due2.val ≤ due.val := by
        dsimp only [due2]; split <;> rename_i h
        · have : n.deadline.val < due.val := by scalar_tac
          omega
        · exact le_refl _
      have hdue2_le_dl : due2.val ≤ n.deadline.val := by
        dsimp only [due2]; split <;> rename_i h
        · exact le_refl _
        · by_contra hlt'; apply h; scalar_tac
      have hstep_due2 : (if n.deadline < due then ok n.deadline else ok due) = ok due2 := by
        dsimp only [due2]; split <;> rfl
      rw [hstep_due2, Std.bind_ok]
      cases hwn : n.want_ns with
      | Nothing =>
        simp only [Std.bind_ok, ↓reduceIte, hk1]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due2 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          exact ⟨by omega, fun h => absurd hwn h⟩
        · exact hall i (by omega) hilt n' hn' hn'0
      | Multicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ra, hra, hrav⟩ := ns_ready_at_spec s n.ns_spaced_from
        have hra' : discovery.Link.ns_ready_at Mem
            { medium := s.medium, address := s.address, addresses := s.addresses,
              addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
              nd :=
                { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
                  routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
                  reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
                  cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
                  dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
                  solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
                  seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
                  enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
                  last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
              owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
              owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
              now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
            n.ns_spaced_from = ok ra := hra
        obtain ⟨act, hact, hactv, -⟩ := active_at_val ra
        simp only [hra', hact, Std.bind_ok]
        let due1 := if act < due2 then act else due2
        have hstep_due1 : (if act < due2 then ok act else ok due2) = ok due1 := by
          dsimp only [due1]; split <;> rfl
        have hdue1_le_due2 : due1.val ≤ due2.val := by
          dsimp only [due1]; split <;> rename_i h
          · have : act.val < due2.val := by scalar_tac
            omega
          · exact le_refl _
        have hdue1_le_act : due1.val ≤ act.val := by
          dsimp only [due1]; split <;> rename_i h
          · exact le_refl _
          · by_contra hlt'; apply h; scalar_tac
        simp only [hstep_due1, hk1, Std.bind_ok]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due1 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          refine ⟨by omega, fun _ => ?_⟩
          have : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) = act.val := by
            rw [hactv, hrav]; rfl
          omega
        · exact hall i (by omega) hilt n' hn' hn'0
      | Unicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ra, hra, hrav⟩ := ns_ready_at_spec s n.ns_spaced_from
        have hra' : discovery.Link.ns_ready_at Mem
            { medium := s.medium, address := s.address, addresses := s.addresses,
              addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
              nd :=
                { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
                  routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
                  reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
                  cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
                  dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
                  solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
                  seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
                  enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
                  last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
              owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
              owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
              now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
            n.ns_spaced_from = ok ra := hra
        obtain ⟨act, hact, hactv, -⟩ := active_at_val ra
        simp only [hra', hact, Std.bind_ok]
        let due1 := if act < due2 then act else due2
        have hstep_due1 : (if act < due2 then ok act else ok due2) = ok due1 := by
          dsimp only [due1]; split <;> rfl
        have hdue1_le_due2 : due1.val ≤ due2.val := by
          dsimp only [due1]; split <;> rename_i h
          · have : act.val < due2.val := by scalar_tac
            omega
          · exact le_refl _
        have hdue1_le_act : due1.val ≤ act.val := by
          dsimp only [due1]; split <;> rename_i h
          · exact le_refl _
          · by_contra hlt'; apply h; scalar_tac
        simp only [hstep_due1, hk1, Std.bind_ok]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due1 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          refine ⟨by omega, fun _ => ?_⟩
          have : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) = act.val := by
            rw [hactv, hrav]; rfl
          omega
        · exact hall i (by omega) hilt n' hn' hn'0
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
      have hz0 : n.address = 0#u128 := by simp only [bne_iff_ne, not_not] at hnz; exact hnz
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt n' hn' hn'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hn_get] at hn'; cases hn'; exact absurd hz0 hn'0
      · exact hall i (by omega) hilt n' hn' hn'0

theorem next_due_loop2_spec (due : U64) (routers : Slice nd.Router6) (k : Usize)
    (hk : k.val ≤ routers.val.length) :
    ∃ d, discovery.Link.next_due_loop2 due routers k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < routers.val.length → ∀ r, routers.val[i]? = some r →
        r.address ≠ 0#u128 → d.val ≤ r.until.val := by
  generalize hm : routers.val.length - k.val = m
  induction m generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop2
    have hge : ¬ (k < Slice.len routers) := by
      intro hlt; have : k.val < (Slice.len routers).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.next_due_loop2
    have hlt_nat : k.val < routers.val.length := by omega
    have hlt : k < Slice.len routers := by
      have : k.val < (Slice.len routers).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨r, hidx, hr_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec routers k (by simpa [Slice.length] using hlt_nat))
    have hr_get : routers.val[k.val]? = some r := by
      rw [List.getElem?_eq_getElem hlt_nat, hr_eq]
    rw [hidx, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    by_cases hcond : (r.address != 0#u128) && decide (r.until < due)
    · have hcond' : ((r.address != 0#u128) && (r.until < due)) = true := by simpa using hcond
      simp only [hcond', ↓reduceIte, Std.bind_ok, hk1]
      have hlt_r : r.until.val < due.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        scalar_tac
      obtain ⟨d, hrec, hdle, hall⟩ := ih r.until k1 (by omega) (by omega)
      refine ⟨d, hrec, by omega, fun i hki hilt r' hr' hr'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hr_get] at hr'; cases hr'; exact hdle
      · exact hall i (by omega) hilt r' hr' hr'0
    · have hcond' : ((r.address != 0#u128) && (r.until < due)) = false := by
        cases hc : ((r.address != 0#u128) && decide (r.until < due))
        · simp [hc]
        · exact absurd hc hcond
      simp only [hcond', Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt r' hr' hr'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hr_get] at hr'; cases hr'
        have hnz : (r.address != 0#u128) = true := bne_iff_ne.mpr hr'0
        have hnotlt : ¬ (r.until < due) := by
          intro hlt; apply hcond; simp [hnz, hlt]
        have hle : due.val ≤ r.until.val := by by_contra h; apply hnotlt; scalar_tac
        omega
      · exact hall i (by omega) hilt r' hr' hr'0

theorem next_due_spec (s : ArrayLink) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ d, discovery.Link.next_due Mem s = ok d ∧ dueBound { s with due := d } := by
  unfold discovery.Link.next_due
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec s.nd hlen
  obtain ⟨d0, hd0, hd0_le, hd0_own⟩ := next_due_loop0_spec s.nd.solicit_at owned 0#usize (by simp)
  obtain ⟨d1, hd1, hd1_le, hd1_cache⟩ := next_due_loop1_spec s d0 s.nd.cache.to_slice 0#usize (by simp)
  obtain ⟨d2, hd2, hd2_le, hd2_rtr⟩ := next_due_loop2_spec d1 s.nd.routers.to_slice 0#usize (by simp)
  refine ⟨d2, ?_, ?_⟩
  · rw [hown, Std.bind_ok, hd0, Std.bind_ok, mem_cache_ref, Std.bind_ok,
        hd1, Std.bind_ok, mem_routers_ref, Std.bind_ok, hd2]
  · dsimp only [dueBound]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi o ho hst
      have hi' : i < owned.val.length := by omega
      have ho' : owned.val[i]? = some o := by rw [hownv, List.getElem?_take_of_lt hi]; exact ho
      have := hd0_own i (by simp) hi' o ho' hst
      omega
    · intro n hn hnz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      have hi' : i < s.nd.cache.to_slice.val.length := by simpa [Array.val_to_slice] using hi
      have hn' : s.nd.cache.to_slice.val[i]? = some (s.nd.cache.val[i]'hi) := by
        simp [Array.val_to_slice, List.getElem?_eq_getElem hi]
      obtain ⟨h1, h2⟩ := hd1_cache i (by simp) hi' _ hn' hnz
      exact ⟨by omega, fun hw => by have := h2 hw; omega⟩
    · intro r hr hnz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi' : i < s.nd.routers.to_slice.val.length := by simpa [Array.val_to_slice] using hi
      have hr' : s.nd.routers.to_slice.val[i]? = some (s.nd.routers.val[i]'hi) := by
        simp [Array.val_to_slice, List.getElem?_eq_getElem hi]
      exact hd2_rtr i (by simp) hi' _ hr' hnz

/-! ### `ready_dad`, `ready_ns`, `ready_rs`, `nd_ready_len` -/

/-- A refused solicitation of `o` was refused at least `retrans` before `now`
(true when none was refused). -/
def dadRefusedPassed (retrans now : U64) (o : nd.Own) : Prop :=
  ∀ t : U64, o.refused = .At t → t.val + retrans.val ≤ now.val

def dadReadyPred (retrans now : U64) (transmits : U32) (o : nd.Own) : Prop :=
  o.state = .Tentative ∧ o.dad.sent.val < transmits.val ∧
    (o.dad.sent.val = 0 ∨ o.last.val + retrans.val ≤ now.val) ∧
    dadRefusedPassed retrans now o

theorem dad_ready_cond (retrans now : U64) (transmits : U32) (o : nd.Own)
    (hst : o.state = .Tentative) :
    (decide (o.dad.sent < transmits) &&
      ((decide (o.dad.sent = 0#u32) || decide (o.last.val + retrans.val ≤ now.val)) &&
        (match o.refused with
         | .Never => true
         | .At t => decide (t.val + retrans.val ≤ now.val)))) = true ↔
      dadReadyPred retrans now transmits o := by
  unfold dadReadyPred dadRefusedPassed
  have hs : (o.dad.sent = 0#u32) ↔ o.dad.sent.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hl : (o.dad.sent < transmits) ↔ o.dad.sent.val < transmits.val := by
    constructor <;> intro h <;> scalar_tac
  cases hr : o.refused <;> simp [hs, hl, hst]

theorem ready_dad_loop_spec (now : U64) (transmits : U32) (retrans : U64) (owned : Slice nd.Own)
    (k : Usize) (hk : k.val ≤ owned.val.length) :
    ∃ idx, discovery.Link.ready_dad_loop now transmits retrans owned k = ok idx ∧
      k.val ≤ idx.val ∧ idx.val ≤ owned.val.length ∧
      (idx.val < owned.val.length → ∃ o, owned.val[idx.val]? = some o ∧
        dadReadyPred retrans now transmits o) ∧
      (∀ j, k.val ≤ j → j < idx.val → ∀ o, owned.val[j]? = some o →
        ¬ dadReadyPred retrans now transmits o) := by
  generalize hm : owned.val.length - k.val = m
  induction m generalizing k with
  | zero =>
    unfold discovery.Link.ready_dad_loop
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    have hlen_eq : (Slice.len owned).val = owned.val.length := by simp [Slice.len_val, Slice.length]
    refine ⟨Slice.len owned, rfl, by omega, by omega,
      fun h => by omega, fun j h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.ready_dad_loop
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    rw [hidx, Std.bind_ok, elapsed_spec, Std.bind_ok, when_elapsed_spec, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    have hnext : ∀ (hc : ¬ dadReadyPred retrans now transmits o),
        ∃ idx, discovery.Link.ready_dad_loop now transmits retrans owned k1 = ok idx ∧
          k.val ≤ idx.val ∧ idx.val ≤ owned.val.length ∧
          (idx.val < owned.val.length → ∃ o, owned.val[idx.val]? = some o ∧
            dadReadyPred retrans now transmits o) ∧
          (∀ j, k.val ≤ j → j < idx.val → ∀ o, owned.val[j]? = some o →
            ¬ dadReadyPred retrans now transmits o) := by
      intro hc
      obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
      refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx o' ho' => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk; rw [ho_get] at ho'; cases ho'; exact hc
      · exact hprev j (by omega) hjidx o' ho'
    have hnot_tent : o.state ≠ .Tentative → ¬ dadReadyPred retrans now transmits o :=
      fun h hc => h hc.1
    cases hst : o.state with
    | Tentative =>
      simp only [Std.bind_ok, Bool.true_and]
      split_ifs with hcond
      · have hc := (dad_ready_cond retrans now transmits o hst).mp hcond
        exact ⟨k, rfl, le_refl _, by omega, fun _ => ⟨o, ho_get, hc⟩, fun j h1 h2 => by omega⟩
      · (try simp only [hk1, Std.bind_ok])
        exact hnext (fun h => hcond ((dad_ready_cond retrans now transmits o hst).mpr h))
    | Assigned =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      exact hnext (hnot_tent (by rw [hst]; intro h; cases h))
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      exact hnext (hnot_tent (by rw [hst]; intro h; cases h))

theorem ready_dad_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx, discovery.Link.ready_dad Mem s now = ok idx ∧
      idx.val ≤ s.nd.own_len.val ∧
      (idx.val < s.nd.own_len.val → ∃ o, s.nd.own.val[idx.val]? = some o ∧
        o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
        (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
        dadRefusedPassed s.nd.retrans_ms now o) ∧
      (∀ j < idx.val, ∀ o, s.nd.own.val[j]? = some o →
        ¬ (o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
          (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
          dadRefusedPassed s.nd.retrans_ms now o)) := by
  unfold discovery.Link.ready_dad
  simp only [lift, Std.bind_ok]
  let tr : U32 := core.convert.num.FromU32U8.from s.nd.dad_transmits
  have htr : tr.val = s.nd.dad_transmits.val := by
    simp only [tr, core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    have hlt8 := s.nd.dad_transmits.hBounds
    simp only [UScalar.size, UScalarTy.numBits] at hlt8
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec s.nd hlen
  rw [hown, Std.bind_ok]
  obtain ⟨idx, hloop, -, hile, hfound, hprev⟩ :=
    ready_dad_loop_spec now tr s.nd.retrans_ms owned 0#usize (by simp)
  refine ⟨idx, hloop, by omega, ?_, ?_⟩
  · intro hlt
    obtain ⟨o, ho, h1, h2, h3, h4⟩ := hfound (by omega)
    rw [hownv, List.getElem?_take_of_lt hlt] at ho
    exact ⟨o, ho, h1, by omega, h3, h4⟩
  · intro j hj o ho hpred
    have hj_lt : j < s.nd.own_len.val := by omega
    have ho' : owned.val[j]? = some o := by rw [hownv, List.getElem?_take_of_lt hj_lt]; exact ho
    exact hprev j (by simp) hj o ho' ⟨hpred.1, by omega, hpred.2.2.1, hpred.2.2.2⟩

def nsReadyPred (s : ArrayLink) (now : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
    match n.ns_spaced_from with
    | .Never => True
    | .At t => t.val + s.nd.retrans_ms.val ≤ now.val

theorem ready_ns_loop_spec (s : ArrayLink) (now : U64) (count : Usize) (cache : Slice nd.Neighbour6)
    (k : Usize) (hcnt : count.val = cache.val.length) (hk : k.val ≤ count.val) :
    ∃ idx, discovery.Link.ready_ns_loop Mem s.medium s.address s.addresses s.addresses_len
        s.ipv4_broadcasts s.neighbours s.keep_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.loopback s.nd.solicitations s.nd.solicit_at
        s.nd.seed s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due
        now count cache k = ok idx ∧
      k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
      (idx.val < count.val → ∃ n, cache.val[idx.val]? = some n ∧ nsReadyPred s now n) ∧
      (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → ¬ nsReadyPred s now n) := by
  generalize hm : count.val - k.val = m
  induction m generalizing k with
  | zero =>
    unfold discovery.Link.ready_ns_loop
    have hge : ¬ (k < count) := by
      intro hlt
      have : k.val < count.val := by scalar_tac
      omega
    simp only [hge, ↓reduceIte]
    exact ⟨count, rfl, by omega, le_refl _, fun h => by omega, fun j h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.ready_ns_loop
    have hlt_nat : k.val < count.val := by omega
    have hlt : k < count := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, hidx, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length]; omega))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by omega), hn_eq]
    rw [hidx, Std.bind_ok]
    have hnsr : discovery.Link.ns_ready Mem
        { medium := s.medium, address := s.address, addresses := s.addresses,
          addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
          nd :=
            { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
              routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
              reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
              cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
              dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
              solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
              seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
              enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
              last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
          owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
          owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
          now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
        n.ns_spaced_from now =
        ok (match n.ns_spaced_from with
          | .Never => true
          | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) := ns_ready_spec s n.ns_spaced_from now
    cases hwn : n.want_ns with
    | Nothing =>
      simp only [Std.bind_ok, hnsr, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
      refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk; rw [hn_get] at hn'; cases hn'; rintro ⟨-, h, -⟩; exact h hwn
      · exact hprev j (by omega) hjidx n' hn'
    | Multicast =>
      simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨k, rfl, le_refl _, by omega,
          fun _ => ⟨n, hn_get, hc.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc.2⟩,
          fun j h1 h2 => by omega⟩
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        rw [hk1, Std.bind_ok]
        obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
        refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'
    | Unicast =>
      simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨k, rfl, le_refl _, by omega,
          fun _ => ⟨n, hn_get, hc.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc.2⟩,
          fun j h1 h2 => by omega⟩
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        rw [hk1, Std.bind_ok]
        obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
        refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'

theorem ready_ns_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx src, nd.Nd.assigned_source Mem s.nd = ok src ∧
      discovery.Link.ready_ns Mem s now = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → src ≠ 0#u128 ∧ ∃ n, s.nd.cache.val[idx.val]? = some n ∧ nsReadyPred s now n) ∧
      (idx.val = 8 → src = 0#u128 ∨
        ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → ¬ nsReadyPred s now n) := by
  obtain ⟨src, hsrc, -⟩ := nd_assigned_source_spec s.nd hlen
  by_cases h0 : src = 0#u128
  · refine ⟨8#usize, 0#u128, by rw [← h0]; exact hsrc, ?_, (by simp),
      fun h => by simp at h, fun _ => Or.inl rfl⟩
    unfold discovery.Link.ready_ns
    rw [nd_cache_len_spec, Std.bind_ok, hsrc, Std.bind_ok]
    simp only [h0, ↓reduceIte]
  · obtain ⟨idx, hloop, -, hile, hfound, hprev⟩ := ready_ns_loop_spec s now 8#usize
      s.nd.cache.to_slice 0#usize (by simp [Array.val_to_slice, s.nd.cache.property]) (by decide)
    refine ⟨idx, src, hsrc, ?_, hile, ?_, ?_⟩
    · unfold discovery.Link.ready_ns
      rw [nd_cache_len_spec, Std.bind_ok, hsrc, Std.bind_ok]
      simp only [h0, ↓reduceIte, mem_cache_ref, array_as_ref_eq, Std.bind_ok]
      exact hloop
    · intro hlt
      obtain ⟨n, hn, hp⟩ := hfound hlt
      exact ⟨h0, n, by simpa [Array.val_to_slice] using hn, hp⟩
    · intro heq
      right; intro j hj n hn
      exact hprev j (by simp) (by omega) n (by simpa [Array.val_to_slice] using hn)

def rsReadyPred (s : ArrayLink) (now : U64) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX ∧
  s.nd.solicitations.val < 3 ∧
  ((s.nd.solicitations = 0#u8 ∧
    s.nd.enabled_at.val + s.nd.rs_delay.val ≤ now.val ∧
    now.val ≤ s.nd.enabled_at.val + 1000) ∨
   (s.nd.solicitations ≠ 0#u8 ∧
    match s.nd.last_rs with
    | .Never => True
    | .At t => t.val + 4000 ≤ now.val))

theorem ready_rs_spec (s : ArrayLink) (now : U64) :
    ∃ b, discovery.Link.ready_rs Mem s now = ok b ∧
      (b = true ↔ rsReadyPred s now) := by
  unfold discovery.Link.ready_rs
  have hmax3 : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by simp [nd.MAX_RTR_SOLICITATIONS]
  have hdel1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS = 1000#u64 := by
    simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]
  have hint4000 : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
    simp [nd.RTR_SOLICITATION_INTERVAL_MS]
  by_cases hstop : (s.nd.solicit_at = core.num.U64.MAX) ∨ (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)
  · have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hstop
    simp only [hcond, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases hstop with h1 | h2
    · exact hp.1 h1
    · rw [hmax3] at h2
      have hge3 : 3 ≤ s.nd.solicitations.val := by scalar_tac
      have := hp.2.1; omega
  · obtain ⟨hstop1, hstop2⟩ := not_or.mp hstop
    have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hstop1, hstop2⟩
    have hlt3 : s.nd.solicitations.val < 3 := by
      rw [hmax3] at hstop2; by_contra h; apply hstop2; scalar_tac
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : s.nd.solicitations = 0#u8
    · simp only [hs0, ↓reduceIte]
      obtain ⟨i1001, hi1001, hi1001v⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by rw [hdel1000]; scalar_tac))
      rw [elapsed_spec, Std.bind_ok, hi1001, Std.bind_ok, elapsed_spec, Std.bind_ok]
      have hi1001_nat : i1001.val = 1001 := by rw [hdel1000] at hi1001v; simp at hi1001v; omega
      refine ⟨decide (s.nd.enabled_at.val + s.nd.rs_delay.val ≤ now.val) &&
          decide (¬ decide (s.nd.enabled_at.val + i1001.val ≤ now.val) = true), rfl, ?_⟩
      simp only [rsReadyPred, Bool.and_eq_true, decide_eq_true_eq,
        hs0, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hstop1, by decide, h1, by omega⟩
      · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, by omega⟩
    · simp only [hs0, ↓reduceIte, when_elapsed_spec]
      refine ⟨match s.nd.last_rs with
          | .Never => true
          | .At t => decide (t.val + nd.RTR_SOLICITATION_INTERVAL_MS.val ≤ now.val), rfl, ?_⟩
      simp only [rsReadyPred, hs0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have h4000v : nd.RTR_SOLICITATION_INTERVAL_MS.val = 4000 := by rw [hint4000]; rfl
      rw [h4000v]
      cases hlr : s.nd.last_rs <;> simp [hstop1, hlt3]

theorem nd_ready_len_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ len dad ns src rs,
      discovery.Link.ready_dad Mem s now = ok dad ∧
      discovery.Link.ready_ns Mem s now = ok ns ∧
      nd.Nd.assigned_source Mem s.nd = ok src ∧
      discovery.Link.ready_rs Mem s now = ok rs ∧
      discovery.Link.nd_ready_len Mem s now = ok len ∧
      len.val ≤ 86 ∧
      (dad.val < s.nd.own_len.val → len.val = 78) ∧
      (dad.val = s.nd.own_len.val → ns.val < 8 → len.val = 86) ∧
      (dad.val = s.nd.own_len.val → ns.val = 8 → rs = true →
        len.val = if src = 0#u128 then 62 else 70) ∧
      (dad.val = s.nd.own_len.val → ns.val = 8 → rs = false → len.val = 0) ∧
      (len.val = 0 ↔ dad.val = s.nd.own_len.val ∧ ns.val = 8 ∧ rs = false) := by
  obtain ⟨dad, hdad, hdad_le, -, -⟩ := ready_dad_spec s now hlen
  obtain ⟨ns, src, hsrc, hns, hns_le, -, -⟩ := ready_ns_spec s now hlen
  obtain ⟨rs, hrs, -⟩ := ready_rs_spec s now
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  by_cases h1 : dad < s.nd.own_len
  · have h1v : dad.val < s.nd.own_len.val := by scalar_tac
    obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
    obtain ⟨i78, hi78, hi78v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i54) (y := 24#usize) (by scalar_tac))
    have h78 : i78.val = 78 := by simp at hi78v; omega
    refine ⟨i78, dad, ns, src, rs, hdad, hns, hsrc, hrs, ?_, by omega,
      fun _ => h78, fun h => by omega, fun h => by omega, fun h => by omega, by omega⟩
    unfold discovery.Link.nd_ready_len
    rw [hdad, Std.bind_ok]
    simp only [h1, ↓reduceIte, hi54, Std.bind_ok, hi78]
  · have h1v : dad.val = s.nd.own_len.val := by
      have : ¬ dad.val < s.nd.own_len.val := fun h => h1 (by scalar_tac)
      omega
    by_cases h2 : ns < 8#usize
    · have h2v : ns.val < 8 := by scalar_tac
      obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
      obtain ⟨i78, hi78, hi78v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i54) (y := 24#usize) (by scalar_tac))
      obtain ⟨i86, hi86, hi86v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i78) (y := 8#usize) (by scalar_tac))
      have h86 : i86.val = 86 := by simp at hi78v hi86v; omega
      refine ⟨i86, dad, ns, src, rs, hdad, hns, hsrc, hrs, ?_, by omega,
        fun h => by omega, fun _ _ => h86, fun _ h => by omega, fun _ h => by omega, by omega⟩
      unfold discovery.Link.nd_ready_len
      rw [hdad, Std.bind_ok]
      simp only [h1, ↓reduceIte]
      rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
      simp only [h2, ↓reduceIte, hi54, Std.bind_ok, hi78, hi86]
    · have h2v : ns.val = 8 := by
        have : ¬ ns.val < 8 := fun h => h2 (by scalar_tac)
        omega
      cases hrs_val : rs
      · refine ⟨0#usize, dad, ns, src, false, hdad, hns, hsrc, by simpa [hrs_val] using hrs, ?_,
          (by simp), (fun h => by omega), (fun _ h => by omega), (fun _ _ h => by cases h),
          (fun _ _ _ => rfl), (by simp [h1v, h2v])⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]; rfl
      · let opt : Usize := if src = 0#u128 then 0#usize else 8#usize
        have hopt_ok : (if src = 0#u128 then ok 0#usize else ok 8#usize) = ok opt := by
          dsimp only [opt]; split <;> rfl
        have hoptv : opt.val = if src = 0#u128 then 0 else 8 := by
          dsimp only [opt]; split <;> rfl
        obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
        obtain ⟨i62, hi62, hi62v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i54) (y := 8#usize) (by scalar_tac))
        obtain ⟨ilen, hilen, hilenv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i62) (y := opt) (by
            have : opt.val ≤ 8 := by rw [hoptv]; split <;> omega
            scalar_tac))
        have hlv : ilen.val = if src = 0#u128 then 62 else 70 := by
          simp at hi62v; rw [hilenv, hoptv]; split <;> omega
        refine ⟨ilen, dad, ns, src, true, hdad, hns, hsrc, by simpa [hrs_val] using hrs, ?_,
          (by rw [hlv]; split <;> omega), (fun h => by omega), (fun _ h => by omega),
          (fun _ _ _ => hlv), (fun _ _ h => by cases h), (by rw [hlv]; split <;> simp)⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]
        simp only [↓reduceIte, hsrc, Std.bind_ok, hopt_ok, hi54, hi62, hilen]

end LinkLayerNdWire
