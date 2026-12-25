import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Lemmas.Arp.Lock
import LinkLayer.Lemmas.Arp.Request
import Library

/-! # The ARP merge of `Link::arp` keeps the state invariant

`merge_keeps_inv`: after `learn(..., Insert.No)` on a packet from `sender`,
the cache and the timed table merged under the lock (call 7) still satisfy
`StateInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

theorem merge_keeps_inv {c : _root_.Link.Calls.Config} {s s1 : ArrayLink} {q1 : _root_.Link.Calls.State}
    {sender target : U32} {sender_link : Std.Array U8 6#usize} {pkt : _root_.Link.Arp.Packet}
    {merged : Bool}
    (inv1 : StateInv c s q1)
    (hfresh1 : ∀ ea ∈ q1.arp.table, q1.arp.clock < ea.2 + c.station.timeout)
    (hunheld : (∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val → n.address ≠ sender) →
      ∀ ea ∈ q1.arp.table, ea.1.spa ≠ bytes4 sender)
    (hq1_clk : q1.arp.clock = s.now.val)
    (hsha_eq : pkt.sha = sender_link.val.map _root_.Link.ofWire)
    (hspa_eq : pkt.spa = bytes4 sender) (htpa_eq : pkt.tpa = bytes4 target)
    (learn_no_spec_post : LearnNoSpecPost s sender sender_link (LinkEffect.arpAnnounced sender target) merged s1) :
    StateInv c s1 { q1 with arp := { q1.arp with
      table := q1.arp.table.map fun ea =>
        if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
          if _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2 ea.1.sha pkt then
            ({ ea.1 with sha := pkt.sha }, s.now.val)
          else ea
        else ea,
      clock := s.now.val } } := by
  have hs1_f := learn_no_spec_post.frame
  have hmerge_f := learn_no_spec_post.merge_false
  have hmerge_t := learn_no_spec_post.merge_true
  have hs1_now : s1.now = s.now := by rw [hs1_f]
  have hs1_keep : s1.keep_ms = s.keep_ms := by rw [hs1_f]
  have hs1_addrs : s1.addresses = s.addresses ∧ s1.addresses_len = s.addresses_len := ⟨by rw [hs1_f], by rw [hs1_f]⟩
  -- The state after `learn(..., Insert.No)`
  let s2 : ArrayLink := s1
  have hs2_nb : s2.neighbours = s1.neighbours := rfl
  have hs2_now : s2.now = s.now := hs1_now
  have hs2_keep : s2.keep_ms = s.keep_ms := hs1_keep
  have hs2_addrs : s2.addresses = s.addresses ∧ s2.addresses_len = s.addresses_len := hs1_addrs
  let table1 := q1.arp.table.map fun ea =>
    if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
      if _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2 ea.1.sha pkt then
        ({ ea.1 with sha := pkt.sha }, s.now.val)
      else ea
    else ea
  have htable1_eq_of :
      (∀ ea ∈ q1.arp.table, ea.1.spa = bytes4 sender →
        _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2 ea.1.sha pkt = true) →
      table1 = q1.arp.table.map fun ea =>
        if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
          ({ ea.1 with sha := pkt.sha }, s.now.val)
        else ea := lockMerge_eq_of_overrides
  have htable1_same_of :
      (∀ ea ∈ q1.arp.table, ea.1.spa = bytes4 sender →
        _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2 ea.1.sha pkt = false) →
      table1 = q1.arp.table := lockMerge_eq_self_of_kept
  have table1_spa : ∀ entry ∈ table1, ∃ previous ∈ q1.arp.table, entry.1.spa = previous.1.spa := lockMerge_spa
  -- Helper: `StateInv` for `(s2, q1_tbl1)` (the merge-only state)
  have noPendingTable1 (row : Neighbour) (member : row ∈ s.neighbours.val)
      (unresolved : isPending row.kept) (counted : 0 < row.sent.val) :
      ∀ entry ∈ table1, entry.1.spa ≠ bytes4 row.address := by
    intro entry found same
    obtain ⟨previous, wasPresent, spa⟩ := table1_spa entry found
    have priorAddress : previous.1.spa = bytes4 row.address := spa ▸ same
    have expired := (inv1.nb_arp_waiting row member unresolved).2 counted previous wasPresent priorAddress
    have fresh := hfresh1 previous wasPresent
    rw [inv1.clock_eq, inv1.station_timeout] at fresh
    omega
  let q1_tbl1 : _root_.Link.Calls.State :=
    { q1 with arp := { q1.arp with table := table1, clock := s.now.val } }
  have hann_spec := arpAnnounced_iff (p := pkt) hspa_eq htpa_eq
  -- With the cache not holding the sender, `q1` holds no pair for it
  have htable1_unheld : merged = false → table1 = q1.arp.table.map fun ea =>
      if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
        ({ ea.1 with sha := pkt.sha }, s.now.val)
      else ea := by
    intro hm_b
    obtain ⟨-, hnot_held⟩ := hmerge_f hm_b
    exact htable1_eq_of (fun ea member same => absurd same
      (hunheld (fun n hn hr hl e => hnot_held n hn e ⟨hr, hl⟩) ea member))
  show StateInv c s2 q1_tbl1
  have hs2_f : s2 = { s with neighbours := s2.neighbours, neighbour_hint := s2.neighbour_hint } := hs1_f
  have hnb_len_eq : s2.neighbours.val.length = 8 := nb_len_8 s2
  cases hm_b : merged with
  | true =>
    obtain ⟨idx, n, row⟩ := hmerge_t hm_b
    have hidx8 := row.inside
    have hn_get := row.read
    have hnr := row.resolved
    have hnaddr := row.address
    have hnlt := row.live
    obtain ⟨t0, t0_held⟩ := inv1.nb_resolved_in_table n (List.mem_of_getElem? hn_get) hnr hnlt
    -- The sender's one entry in `q1` is `n`'s
    have only_n : ∀ ea ∈ q1.arp.table, ea.1.spa = bytes4 sender →
        ea = (⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0) := by
      intro ea member same
      exact List.inj_on_of_nodup_map inv1.table_nodup member t0_held.mem (by rw [same, hnaddr])
    cases lock : LinkEffect.learnLocks (LinkEffect.arpAnnounced sender target) n sender_link s.now with
    | true =>
      -- The lock holds: neither the cache nor the table changes
      have hs1_eq : s1 = s := row.locked lock
      have same : table1 = q1.arp.table := htable1_same_of (fun ea member spa => by
        rw [only_n ea member spa]
        exact mergeOverrides_of_locked lock t0_held.updated_eq hnlt hann_spec.mpr hsha_eq)
      have hq : q1_tbl1 = q1 := by
        dsimp only [q1_tbl1]
        rw [same, ← hq1_clk]
      rw [hq, show s2 = s from hs1_eq]
      exact inv1
    | false =>
    have hs1_nb := row.updated lock
    have htable1_eq := htable1_eq_of (fun ea member spa => by
      rw [only_n ea member spa]
      exact mergeOverrides_of_unlocked lock t0_held.updated_eq hnlt hann_spec.mp hsha_eq)
    have hs2_eq_s1 : s2 = s1 := rfl
    let n_upd : Neighbour :=
      { n with link := sender_link, «until» := core.num.U64.saturating_add s.now s.keep_ms,
               updated := s.now }
    have hs2_nb_val : s2.neighbours.val = s.neighbours.val.set idx n_upd := by
      rw [hs2_nb, hs1_nb]
    -- Check `nb_resolved_in_table`
    have hnb_in_tbl : ∀ m ∈ s2.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
        ∃ t, HeldEntry s.keep_ms table1 m t := by
      intro m hm hmr hmu
      rw [hs2_nb_val] at hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      by_cases hji : j = idx
      · subst hji
        rw [List.getElem_set_self] at hmr hmu ⊢
        refine ⟨s.now.val, { mem := ?_, until_eq := ?_, updated_eq := rfl }⟩
        · rw [htable1_eq, List.mem_map]
          refine ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0), t0_held.mem, ?_⟩
          dsimp only [n_upd]
          simp only [hnaddr, hsha_eq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        · rw [Library.u64_saturating_add_val]
      · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
        have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
        have haddr_ne : s.neighbours.val[j].address ≠ sender := by
          rw [← hnaddr]
          exact inv1.nb_nodup j idx (by rw [nb_len_8] at hj0; exact hj0) hidx8 hji _ _
            (List.getElem?_eq_getElem hj0) hn_get (by rw [hmr]; decide) (by rw [hnr]; decide)
        obtain ⟨tj, tj_held⟩ := inv1.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
        refine ⟨tj, { tj_held with mem := ?_ }⟩
        rw [htable1_eq, List.mem_map]
        refine ⟨(⟨0x0800, bytes4 (s.neighbours.val[j]).address, (s.neighbours.val[j]).link.val.map _root_.Link.ofWire⟩, tj), tj_held.mem, ?_⟩
        have hne_b : bytes4 (s.neighbours.val[j]).address ≠ bytes4 sender := fun e => haddr_ne (bytes4_inj e)
        simp [hne_b]
    exact
      (LinkStateFrame.inv_frame inv1 [.neighbours, .neighbourHint] [.arpTable]
        (by frame_same [hs2_f, hs2_now, hs2_addrs.2, hs2_addrs.1, hs2_nb_val, hs2_keep, hsha_eq, hs2_eq_s1])
        (by frame_same [hq1_clk])
        (by
          state_frame_rest
          case nbNodup =>
            exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                rw [hs2_nb_val] at hm1 hm2
                have hg : ∀ k (hk : k < 8) m, (s.neighbours.val.set idx n_upd)[k]? = some m →
                    ∃ m0, s.neighbours.val[k]? = some m0 ∧ m.kept = m0.kept ∧ m.address = m0.address := by
                  intro k hk m hm
                  by_cases hki : k = idx
                  · subst hki; rw [List.getElem?_set_self (by rw [nb_len_8]; exact hk)] at hm; cases hm; exact ⟨n, hn_get, rfl, rfl⟩
                  · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, rfl, rfl⟩
                obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                rw [ha1, ha2]
                exact inv1.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 ▸ hne1) (hk2 ▸ hne2)
          case nbClaimsDistinct =>
            rw [hs2_nb_val, hs2_now]
            exact inv1.nb_claims_distinct.replace hn_get rfl (fun _ => .inl (by rw [hnr]; decide))
          case nbResolvedInTable =>
            rw [hs2_now, hs2_keep]; exact hnb_in_tbl
          case tablePro =>
            exact fun ea hea => by
                dsimp only [q1_tbl1] at hea
                rw [htable1_eq, List.mem_map] at hea
                obtain ⟨ea0, hea0, rfl⟩ := hea
                obtain ⟨h1, h2, h3, h4⟩ := inv1.table_pro ea0 hea0
                split
                · refine ⟨h1, h2, by rw [hsha_eq]; simp [sender_link.property], by rw [hs2_now]⟩
                · exact ⟨h1, h2, h3, by rw [hs2_now]; exact h4⟩
          case tableNodup =>
            have hmap : table1.map (fun ea => ea.1.spa) = q1.arp.table.map (fun ea => ea.1.spa) := by
              rw [htable1_eq, List.map_map]
              apply List.map_congr_left
              intro ea _; simp only [Function.comp_apply]; split <;> rfl
            rw [hmap]; exact inv1.table_nodup
          case askedBound =>
            exact fun p hp => by
                rw [hs2_now]
                rcases inv1.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx
                  · subst hji
                    have hmj : s.neighbours.val[j] = n := by rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                    refine ⟨n_upd, ?_, by dsimp [n_upd]; rw [← hmj]; exact hmk, by dsimp [n_upd]; rw [← hmj]; exact hma, a, by dsimp [n_upd]; rw [← hmj]; exact hmask, hpa⟩
                    rw [hs2_nb_val]
                    have hmem' : (s.neighbours.val.set j n_upd)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_self] at hmem'
                  · refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [hs2_nb_val]
                    have hmem' : (s.neighbours.val.set idx n_upd)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
          case nbAskedLe =>
            exact fun m hm a hma => by
                rw [hs2_now]; rw [hs2_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hma
                  exact inv1.nb_asked_le n (List.mem_of_getElem? hn_get) a hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  exact inv1.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
          case nbEmptySpaced =>
            exact fun m hm he a hma => by
                rw [hs2_now]; rw [hs2_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at he; rw [hnr] at he; cases he
                · rw [List.getElem_set_ne (Ne.symm hji)] at he hma
                  exact inv1.nb_empty_spaced _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he a hma
          case arpDueBound =>
            exact fun hp m hm hmk hmw => by
                rw [hs2_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; rw [hnr] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  have hb := inv1.arp_due_bound (by rw [← hs2_addrs.2]; exact hp) _ (List.getElem_mem hj0) hmk hmw
                  have hdue_eq : s2.arp_due = s.arp_due := by rw [hs2_f]
                  rw [hdue_eq]; exact hb
          case nbWantUnicast =>
            exact fun m hm hmk hmw => by
                rw [hs2_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; rw [hnr] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact inv1.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
          case nbArpUnresolvedWanted =>
            exact fun row member unresolved => by
                rw [hs2_nb_val] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv1.nb_arp_unresolved_wanted row old unresolved
                · change isPending n.kept at unresolved
                  rw [hnr] at unresolved
                  cases unresolved
          case nbArpAttempts =>
            exact fun row member unresolved => by
                rw [hs2_nb_val] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv1.nb_arp_attempts row old unresolved
                · change isPending n.kept at unresolved
                  rw [hnr] at unresolved
                  cases unresolved
          case nbArpWaiting =>
            exact fun row member unresolved => by
                rw [hs2_nb_val] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · obtain ⟨expired, _⟩ := inv1.nb_arp_waiting row old unresolved
                  refine ⟨fun expiry prior => by rw [hs2_now]; exact expired expiry prior, ?_⟩
                  intro counted entry found same
                  exact False.elim (noPendingTable1 row old unresolved counted entry found same)
                · change isPending n.kept at unresolved
                  rw [hnr] at unresolved
                  cases unresolved
          case nbArpCooldown =>
            intro address expiry live
            rw [hs2_now] at live
            rw [hs2_nb_val]
            refine inv1.arp_cooldown_set idx n_upd (fun old read empty => ?_) (fun empty => ?_)
              address expiry live
            · rw [hn_get] at read
              obtain rfl := Option.some.inj read
              rw [hnr] at empty
              cases empty
            · change n.kept = .Empty at empty
              rw [hnr] at empty
              cases empty
          case nbUsedBound =>
            have hused_eq : s2.neighbours_used = s.neighbours_used := by rw [hs2_f]
            rw [hused_eq]
            refine ⟨inv1.nb_used_bound.1, fun j hj_ge hj8 m hm => ?_⟩
            rw [hs2_nb_val] at hm
            by_cases hji : j = idx
            · subst hji
              have h0 := inv1.nb_used_bound.2 j hj_ge hidx8 n hn_get
              rw [hnr] at h0
              cases h0.1
            · rw [List.getElem?_set_ne (Ne.symm hji)] at hm
              exact inv1.nb_used_bound.2 j hj_ge hj8 m hm
          case nbHintValid =>
            intro _
            have hused_eq : s2.neighbours_used = s.neighbours_used := by rw [hs2_f]
            obtain ⟨hat_eq, haddr_eq, hlink_eq, hunt_eq⟩ := row.hint_updated lock
            have hidx_lt_u : idx < s.neighbours_used.val := by
              by_contra hge
              have h0 := inv1.nb_used_bound.2 idx (by omega) hidx8 n hn_get
              rw [hnr] at h0
              cases h0.1
            refine ⟨by rw [hused_eq, show s2.neighbour_hint = s1.neighbour_hint from rfl, hat_eq]; exact hidx_lt_u,
              n_upd, ?_, hnr, ?_, ?_, ?_⟩
            · rw [hs2_nb_val, show s2.neighbour_hint = s1.neighbour_hint from rfl, hat_eq,
                List.getElem?_set_self (by rw [nb_len_8]; exact hidx8)]
            · dsimp only [n_upd]
              rw [hnaddr, show s2.neighbour_hint = s1.neighbour_hint from rfl, haddr_eq]
            · dsimp only [n_upd]
              rw [show s2.neighbour_hint = s1.neighbour_hint from rfl, hlink_eq]
            · dsimp only [n_upd]
              rw [show s2.neighbour_hint = s1.neighbour_hint from rfl, hunt_eq]))
  | false =>
    have htable1_eq := htable1_unheld hm_b
    obtain ⟨hs1_eq, hnot_held⟩ := hmerge_f hm_b
    subst s1
    have hnb_in_tbl : ∀ m ∈ s2.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
        ∃ t, HeldEntry s.keep_ms table1 m t := by
      intro m hm hmr hmu
      rw [hs2_nb] at hm
      have hne_s : m.address ≠ sender := fun e => hnot_held m hm e ⟨hmr, hmu⟩
      obtain ⟨t0, t0_held⟩ := inv1.nb_resolved_in_table m hm hmr hmu
      refine ⟨t0, { t0_held with mem := ?_ }⟩
      rw [htable1_eq, List.mem_map]
      refine ⟨(⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩, t0), t0_held.mem, ?_⟩
      have hne_b : bytes4 m.address ≠ bytes4 sender := fun e => hne_s (bytes4_inj e)
      simp [hne_b]
    exact
      (LinkStateFrame.inv_frame inv1 [] [.arpTable]
        (by frame_same [hs2_f, hs2_nb, hs2_now, hs2_addrs.2, hs2_addrs.1, hs2_keep, hsha_eq])
        (by frame_same [hq1_clk])
        (by
          state_frame_rest
          case nbResolvedInTable =>
            rw [hs2_now, hs2_keep]; exact hnb_in_tbl
          case tablePro =>
            exact fun ea hea => by
                dsimp only [q1_tbl1] at hea
                rw [htable1_eq, List.mem_map] at hea
                obtain ⟨ea0, hea0, rfl⟩ := hea
                obtain ⟨h1, h2, h3, h4⟩ := inv1.table_pro ea0 hea0
                split
                · refine ⟨h1, h2, by rw [hsha_eq]; simp [sender_link.property], by rw [hs2_now]⟩
                · exact ⟨h1, h2, h3, by rw [hs2_now]; exact h4⟩
          case tableNodup =>
            have hmap : table1.map (fun ea => ea.1.spa) = q1.arp.table.map (fun ea => ea.1.spa) := by
              rw [htable1_eq, List.map_map]
              apply List.map_congr_left
              intro ea _; simp only [Function.comp_apply]; split <;> rfl
            rw [hmap]; exact inv1.table_nodup
          case nbArpWaiting =>
            exact fun row member unresolved => by
                rw [hs2_nb] at member
                obtain ⟨expired, _⟩ := inv1.nb_arp_waiting row member unresolved
                refine ⟨fun expiry prior => by rw [hs2_now]; exact expired expiry prior, ?_⟩
                intro counted entry found same
                exact False.elim (noPendingTable1 row member unresolved counted entry found same)))

theorem pending_address_ne_of_learned {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {previous : _root_.Link.Station.State} {sender : U32}
    (learns : previous.learns (bytes4 sender) s.now.val q.arp.table = true)
    (row : Neighbour) (member : row ∈ s.neighbours.val) (pending : isPending row.kept)
    (positive : 0 < row.sent.val) : row.address ≠ sender := by
  unfold _root_.Link.Station.State.learns at learns
  obtain ⟨entry, found, properties⟩ := List.any_eq_true.mp learns
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at properties
  intro same
  have expired := (inv.nb_arp_waiting row member pending).2 positive entry found
    (by rw [same]; exact properties.2.1)
  have keep : 0 < s.keep_ms.val := by rw [inv.keep_ms_eq, LinkEffect.keep_ms_eq]; decide
  have date := properties.2.2.1
  omega

/-- A pair entered now ends the count of the requests for its address: no row is an open lookup of an address that has a pair
in date. -/
theorem record_arp_learning {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (previous : _root_.Link.Station.State)
    (sender : _root_.Link.Bytes) (t : Nat) (atNow : t = s.now.val)
    (same : previous.unanswered = q.arp.unanswered) :
    StateInv c s { q with arp := { q.arp with
      unanswered := previous.unansweredAfter sender t q.arp.table } } := by
  refine LinkStateFrame.inv_frame inv [] [.arpUnanswered]
    (by frame_same) (by frame_same) ?_
  state_frame_rest
  case nbArpAttempts =>
    intro row member unresolved
    have prior := inv.nb_arp_attempts row member unresolved
    refine ⟨prior.1, fun counted => ?_⟩
    obtain ⟨wanted, last, asked, latest, enough, expiry⟩ := prior.2 counted
    have retained : ∀ (p : Nat → Prop) [DecidablePred p],
        ((previous.unansweredAfter sender t q.arp.table).filter
          (fun e => decide (e.1 = bytes4 row.address ∧ p e.2))) =
          q.arp.unanswered.filter (fun e => decide (e.1 = bytes4 row.address ∧ p e.2)) := by
      intro p _
      unfold _root_.Link.Station.State.unansweredAfter
      split
      · rename_i learned
        unfold _root_.Link.Station.State.learns at learned
        obtain ⟨entry, found, read⟩ := List.any_eq_true.mp learned
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at read
        obtain ⟨_, address, time, _⟩ := read
        have different : bytes4 row.address ≠ sender := by
          intro equal
          have expired := (inv.nb_arp_waiting row member unresolved).2 counted entry found
            (address.trans equal.symm)
          have keep : 0 < s.keep_ms.val := by rw [inv.keep_ms_eq, LinkEffect.keep_ms_eq]; decide
          omega
        rw [same, List.filter_filter]
        apply List.filter_congr
        intro e _
        by_cases target : e.1 = bytes4 row.address
        · simp [target, different]
        · simp [target]
      · rw [same]
    refine ⟨wanted, last, asked, ?_, ?_, expiry⟩
    · rw [retained]
      exact latest
    · rw [retained]
      exact enough

end LinkLayerArp
