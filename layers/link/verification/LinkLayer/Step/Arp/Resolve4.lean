import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `resolve4_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 7: IPv4 `resolve4`, `header`, and `wrap` -/

/-- What `resolve4_spec` gives about `s'`. -/
structure Resolve4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (addr : U32) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.resolve4 Mem s s.now addr = ok s'
  frame : s' = { s with neighbours := s'.neighbours, arp_due := s'.arp_due }
  inv : StateInv c s' q
  scheduled : ((s.addresses_len.val > 0 ∨ ∃ u : U64, s.unheld_since = .At u ∧ s.now.val < u.val + s.keep_ms.val) →
      fictionet_layer_link.Link.arp_group4 Mem s addr = ok false →
      fictionet_layer_link.Link.failed4 Mem s s.now addr = ok false →
      (∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) →
      0 < s'.owed_up_len.val ∨
      (s'.arp_due.val < U64.max ∧
      ((s'.addresses_len.val = 0 ∧ ∃ u : U64, s'.unheld_since = .At u ∧ s'.now.val < u.val + s'.keep_ms.val) ∨
        (s'.addresses_len.val > 0 ∧
          ((∃ n ∈ s'.neighbours.val, n.kept = .Unresolved ∧ n.want = .Yes) ∨
            ((∀ m ∈ s'.neighbours.val,
              ¬ (m.kept = .Empty ∧ m.until = 0#u64) ∧ ¬ ArpSlotReusable m s.now) ∧
              fictionet_layer_link.Link.free_place Mem s' s'.now = ok 8#usize ∧
              (s'.now.val < U64.max - 1 → s'.now.val < s'.arp_due.val)))))))

theorem resolve4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    ∃ s', Resolve4SpecPost c s q addr s' := by
  obtain ⟨R, hR0⟩ : ∃ R, fictionet_layer_link.Link.resolve4 Mem s s.now addr = R := ⟨_, rfl⟩
  have hR := hR0
  unfold fictionet_layer_link.Link.resolve4 at hR
  obtain ⟨group, groupRead, groupOf⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s addr)
  rw [groupRead, Std.bind_ok] at hR
  cases group with
  | true =>
    exact ⟨s, { run := hR0.trans hR.symm, frame := rfl, inv := inv, scheduled := (fun _ ordinary _ _ =>
      Bool.noConfusion (Result.ok_injective (groupRead.symm.trans ordinary))) }⟩
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true)] at hR
    obtain ⟨failed, failedRead, assessment⟩ := failed4_read_at s s.now addr
    rw [failedRead, Std.bind_ok] at hR
    cases failed with
    | true =>
      exact ⟨s, { run := hR0.trans hR.symm, frame := rfl, inv := inv, scheduled := (fun _ _ fresh _ =>
        Bool.noConfusion (Result.ok_injective (failedRead.symm.trans fresh))) }⟩
    | false =>
    rw [ite_eq_right (by decide : ¬ false = true)] at hR
    have notGroup : ¬ (addr.val / 2 ^ 28 = 14 ∨ addr = core.num.U32.MAX ∨
        (addr &&& 3#u32) = 3#u32 ∧ addr ∈ s.ipv4_broadcasts.val) :=
      fun group => Bool.noConfusion (groupOf.mpr group)
    have cooldownOver : ∀ expiry, (bytes4 addr, expiry) ∈ q.failed4 → expiry ≤ s.now.val := by
      intro expiry found
      by_contra h
      have active : s.now.val < expiry := by omega
      obtain ⟨row, member, empty, same, date⟩ := (inv.nb_arp_cooldown addr expiry active).mp found
      have contradiction := assessment.mpr ⟨row, member, empty, same, by rwa [date]⟩
      cases contradiction
    have hne_max : addr ≠ core.num.U32.MAX := fun h => notGroup (Or.inr (Or.inl h))
    have hne_14 : addr.val / 2 ^ 28 ≠ 14 := fun h => notGroup (Or.inl h)
    by_cases h0 : s.addresses_len = 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), unheld_live_spec, Std.bind_ok] at hR
      cases hu : s.unheld_since with
      | Never =>
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hR
        refine ⟨s, { run := hR0.trans hR.symm, frame := by cases s; simp only at hu; subst hu; rfl, inv := inv, scheduled := fun hcond _ _ _ => ?_ }⟩
        exfalso
        rcases hcond with hpos | ⟨u, hu', -⟩
        · rw [h0] at hpos; simp at hpos
        · rw [hu] at hu'
          cases hu'
      | At u =>
        by_cases hlive : s.now.val < u.val + s.keep_ms.val
        · simp only [hu, hlive, decide_true, ↓reduceIte] at hR
          obtain ⟨rdy, hrdy, -⟩ := when_ready_at_spec (.At u) s.keep_ms
          obtain ⟨s', ask_at_spec_post⟩ := ask_at_spec s rdy
          have hask := ask_at_spec_post.run
          have hs'_f := ask_at_spec_post.frame
          have hdue_eq := ask_at_spec_post.due_eq
          have hdue_lt := ask_at_spec_post.due_lt
          rw [hrdy, Std.bind_ok, hask] at hR
          have hinv' : StateInv c s' q := by
            rw [hs'_f]
            exact
              { inv with
                arp_due_bound := fun hp => by rw [h0] at hp; simp at hp }
          refine ⟨s', { run := hR0.trans hR.symm, frame := by rw [hs'_f], inv := hinv', scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, Or.inl ⟨by rw [hs'_f, h0]; rfl, u, by rw [hs'_f]; exact hu, by rw [hs'_f]; exact hlive⟩⟩ }⟩
        · simp only [hu, hlive, decide_false, Bool.false_eq_true, ↓reduceIte] at hR
          refine ⟨s, { run := hR0.trans hR.symm, frame := by cases s; simp only at hu; subst hu; rfl, inv := inv, scheduled := fun hcond _ _ _ => ?_ }⟩
          exfalso
          rcases hcond with hpos | ⟨u', hu', hlive'⟩
          · rw [h0] at hpos; simp at hpos
          · rw [hu] at hu'; cases hu'; exact hlive hlive'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hR
      have hpos : s.addresses_len.val > 0 := by
        have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        omega
      rw [neighbours_len_eq, Std.bind_ok] at hR
      obtain ⟨idx, place_of_spec_post⟩ := place_of_spec s addr
      have hidx := place_of_spec_post.run
      have hidx_le := place_of_spec_post.idx_le
      have hidx_ok := place_of_spec_post.found
      have hidx_prev := place_of_spec_post.none_before
      rw [hidx, Std.bind_ok] at hR
      have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
      by_cases hlt8 : idx < 8#usize
      · have hidx_ne : idx ≠ 8#usize := by
          intro eq
          rw [eq] at hlt8
          exact (lt_irrefl _) hlt8
        simp only [hidx_ne, ↓reduceIte] at hR
        have hidx_lt : idx.val < 8 := by scalar_tac
        obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hidx_lt
        rw [held_eq_spec, Std.bind_ok, hn_get] at hR
        by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
        · simp only [hheld, decide_true, ↓reduceIte] at hR
          exact ⟨s, { run := hR0.trans hR.symm, frame := rfl, inv := inv, scheduled := fun _ _ _ hnot => absurd hheld (hnot n (List.mem_of_getElem? hn_get) haddr) }⟩
        · simp only [hheld, decide_false, Bool.false_eq_true, ↓reduceIte, mem_nb_ref,
            array_as_ref_eq, mem_nb_mut, array_as_mut_eq, Std.bind_ok] at hR
          obtain ⟨before, beforeRead, beforeVal⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.neighbours.to_slice idx
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
          have beforeEq : before = n := by
            simp only [Array.val_to_slice] at beforeVal
            rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
            exact beforeVal.trans (Option.some.inj hn_get)
          rw [beforeRead, Std.bind_ok, beforeEq] at hR
          obtain ⟨creditGranted, credit⟩ : ∃ granted,
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok granted :=
            ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le⟩
          by_cases blocked : n.kept ≠ .Unresolved ∧
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok false
          · have work := denied_resolution_has_upward_work (ipv6 := false) inv.owed_up_len_le
              (pending_arp_count_lt_of_available_slot (List.mem_of_getElem? hn_get)
                (by cases hk : n.kept <;> simp_all [isPendingArp])) blocked.2
            have same : s = { s with neighbours := s.neighbours, arp_due := s.arp_due } := by
              cases s
              rfl
            refine ⟨s, { run := ?_, frame := same, inv := inv, scheduled := fun _ _ _ _ => Or.inl work }⟩
            refine hR0.trans (hR.symm.trans ?_)
            clear hR hR0
            cases hk : n.kept <;> simp_all [Std.bind_ok]
          obtain ⟨⟨n1, back_nb⟩, hmut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
          have hn1_eq : n1 = n := by
            simp only [Array.val_to_slice] at hn1v
            rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
            exact hn1v.trans (Option.some.inj hn_get)
          subst hn1_eq
          let nextCount := if n1.kept = .Unresolved then n1.sent else 0#u8
          let n_new : Neighbour := { n1 with kept := .Unresolved, want := .Yes, sent := nextCount }
          let s1 : ArrayLink := { s with neighbours := arrayMutBack s.neighbours (back_nb n_new) }
          have hs1_nb : s1.neighbours.val = s.neighbours.val.set idx.val n_new := by
            have hbn : (back_nb n_new).val = s.neighbours.val.set idx.val n_new := by
              rw [hback_nb, slice_set_val, Array.val_to_slice]
            rw [arrayMutBack_val s.neighbours (back_nb n_new) (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
          obtain ⟨rdy, hrdy, hrdyv⟩ := ready_at_spec s1 idx hidx_lt
          obtain ⟨s', ask_at_spec_post⟩ := ask_at_spec s1 rdy
          have hask := ask_at_spec_post.run
          have hs'_f := ask_at_spec_post.frame
          have hdue_eq := ask_at_spec_post.due_eq
          have hdue_lt := ask_at_spec_post.due_lt
          have hs'_nb : s'.neighbours.val = s.neighbours.val.set idx.val n_new := by rw [hs'_f]; exact hs1_nb
          have hrdy_eq : rdy.val = max (whenReady n_new.asked 1000) (whenReady s.unheld_since s.keep_ms.val) := by
            apply hrdyv n_new
            rw [hs1_nb, List.getElem?_set_self (by rw [hnb8]; exact hidx_lt)]
          have hinv' : StateInv c s' q :=
            { inv with
              medium := by rw [hs'_f]; exact inv.medium
              station_hw := by rw [hs'_f]; exact inv.station_hw
              station_mac := by rw [hs'_f]; exact inv.station_mac
              station_timeout := by rw [hs'_f]; exact inv.station_timeout
              station_broadcasts := by rw [hs'_f]; exact inv.station_broadcasts
              keep_ms_eq := by rw [hs'_f]; exact inv.keep_ms_eq
              transmits_eq := by rw [hs'_f]; exact inv.transmits_eq
              dad_one := by rw [hs'_f]; exact inv.dad_one
              loopback_s := by rw [hs'_f]; exact inv.loopback_s
              clock_eq := by rw [hs'_f]; exact inv.clock_eq
              addrs4_len := by rw [hs'_f]; exact inv.addrs4_len
              addrs4_nodup := by rw [hs'_f]; exact inv.addrs4_nodup
              addrs4_eq := by rw [hs'_f]; exact inv.addrs4_eq
              nb_arp_waiting := fun row member unresolved => by
                rw [hs'_nb] at member
                have clock : s'.now = s.now := by rw [hs'_f]
                have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [clock, keep]
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_waiting row old unresolved
                · refine ⟨by simpa [n_new, haddr] using cooldownOver, ?_⟩
                  intro counted
                  have original : n1.kept = .Unresolved := by
                    by_contra wasNot
                    have zero : n_new.sent.val = 0 := by simp [n_new, nextCount, wasNot]
                    omega
                  have positive : 0 < n1.sent.val := by simpa [n_new, nextCount, original] using counted
                  exact (inv.nb_arp_waiting n1 (List.mem_of_getElem? hn_get) original).2 positive
              nb_arp_unresolved_wanted := fun row member unresolved => by
                rw [hs'_nb] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_unresolved_wanted row old unresolved
                · rfl
              nb_arp_attempts := fun row member unresolved => by
                rw [hs'_nb] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_attempts row old unresolved
                · by_cases original : n1.kept = .Unresolved
                  · have prior := inv.nb_arp_attempts n1 (List.mem_of_getElem? hn_get) original
                    refine ⟨by simpa [n_new, nextCount, original] using prior.1, fun positive => ⟨rfl, ?_⟩⟩
                    have positive' : 0 < n1.sent.val := by simpa [n_new, nextCount, original] using positive
                    simpa [ArpFailureAttemptHistory, n_new, nextCount, original] using (prior.2 positive').2
                  · have zero : n_new.sent.val = 0 := by simp [n_new, nextCount, original]
                    omega
              nb_arp_cooldown := by
                intro address expiry live
                have clock : s'.now = s.now := by rw [hs'_f]
                rw [clock] at live
                rw [hs'_nb]
                refine inv.arp_cooldown_set idx.val n_new (fun row read empty => ?_)
                  (fun empty => by cases empty) address expiry live
                rw [hn_get] at read
                obtain rfl := Option.some.inj read
                exact False.elim (hne empty)
              nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                rw [hs'_nb] at hm1 hm2
                have hg : ∀ k (hk : k < 8) m, (s.neighbours.val.set idx.val n_new)[k]? = some m →
                    ∃ m0, s.neighbours.val[k]? = some m0 ∧ (m.kept ≠ .Empty → m0.kept ≠ .Empty) ∧ m.address = m0.address := by
                  intro k hk m hm
                  by_cases hki : k = idx.val
                  · subst hki; rw [List.getElem?_set_self (by rw [hnb8]; exact hk)] at hm; cases hm
                    exact ⟨n1, hn_get, fun _ => hne, rfl⟩
                  · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, id, rfl⟩
                obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                rw [ha1, ha2]
                exact inv.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 hne1) (hk2 hne2)
              nb_resolved_in_table := fun m hm hmr hmu => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [hs'_now] at hmu; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx.val
                · subst hji; rw [List.getElem_set_self] at hmr; cases hmr
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                  rw [hs'_keep]
                  exact inv.nb_resolved_in_table _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmr hmu
              table_in_nb := fun ea hea hlt => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                have hs'_unh : s'.unheld_since = s.unheld_since := by rw [hs'_f]
                rw [hs'_now, hs'_keep] at hlt
                rcases inv.table_in_nb ea hea hlt with ⟨m, hm_mem, hmr, hmea, hlem, hmu⟩ | hun
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  have hji : j ≠ idx.val := by
                    intro heq; subst heq
                    have hmj : s.neighbours.val[idx.val] = n1 := by rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                    rw [hmj] at hmr hmu; exact hheld ⟨hmr, by rw [hmu]; exact hlt⟩
                  refine ⟨s.neighbours.val[j], ?_, hmr, hmea, by rw [hs'_keep]; exact hlem, by rw [hs'_keep]; exact hmu⟩
                  rw [hs'_nb]
                  have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                  rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr (by rw [hs'_unh]; exact hun)
              table_pro := by rw [hs'_f]; exact inv.table_pro
              asked_bound := fun p hp => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                rw [hs'_now]
                rcases inv.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx.val
                  · subst hji
                    have hmj : s.neighbours.val[idx.val] = n1 := by rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                    refine ⟨n_new, ?_, by simp [n_new], by dsimp [n_new]; rw [← hmj]; exact hma, a, by dsimp [n_new]; rw [← hmj]; exact hmask, hpa⟩
                    rw [hs'_nb]
                    have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_self] at hmem'
                  · refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [hs'_nb]
                    have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
              nb_asked_le := fun m hm a hma => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                rw [hs'_now]; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx.val
                · subst hji; rw [List.getElem_set_self] at hma
                  exact inv.nb_asked_le n1 (List.mem_of_getElem? hn_get) a hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
              unheld_le := by rw [hs'_f]; exact inv.unheld_le
              arp_due_bound := fun hp m hm hmk hmw => by
                have hs'_unh : s'.unheld_since = s.unheld_since := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [hs'_unh, hs'_keep, hdue_eq]; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx.val
                · subst hji; rw [List.getElem_set_self]
                  rw [← hrdy_eq]; exact Nat.min_le_left _ _
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hb := inv.arp_due_bound hpos _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                  exact Nat.le_trans (Nat.min_le_right _ _) hb
              nb_want_unicast := fun m hm hmk hmw => by
                rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx.val
                · subst hji; rw [List.getElem_set_self]
                  exact ⟨by rw [haddr]; exact hne_max, by rw [haddr]; exact hne_14⟩
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact inv.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
              owed_start_lt := by rw [hs'_f]; exact inv.owed_start_lt
              owed_len_le := by rw [hs'_f]; exact inv.owed_len_le
              owed_arp_rel := by rw [hs'_f]; exact inv.owed_arp_rel
              owed_nd_rel := by rw [hs'_f]; exact inv.owed_nd_rel
              owed_up_start_lt := by rw [hs'_f]; exact inv.owed_up_start_lt
              owed_up_len_le := by rw [hs'_f]; exact inv.owed_up_len_le
              owed_up_eq := by rw [hs'_f]; exact inv.owed_up_eq
              own_len_le := by rw [hs'_f]; exact inv.own_len_le
              own_nonzero := by rw [hs'_f]; exact inv.own_nonzero
              own_nodup := by rw [hs'_f]; exact inv.own_nodup
              own_eq := by rw [hs'_f]; exact inv.own_eq
              dups_mem := by rw [hs'_f]; exact inv.dups_mem
              own_dad_inv := by rw [hs'_f]; exact inv.own_dad_inv
              own_refused_inv := by (try rw [hs'_f]); exact inv.own_refused_inv
              active_count_lt := by rw [hs'_f]; exact inv.active_count_lt
              cache_nodup := by rw [hs'_f]; exact inv.cache_nodup
              cache_nonmcast := by rw [hs'_f]; exact inv.cache_nonmcast
              cache_eq := by rw [hs'_f]; exact inv.cache_eq
              cache_fields := by rw [hs'_f]; exact inv.cache_fields
              cache_failed := by rw [hs'_f]; exact inv.cache_failed
              nd_cooldown := by rw [hs'_f]; exact inv.nd_cooldown
              owedNs_perm := by rw [hs'_f]; exact inv.owedNs_perm
              nsTimes_bound := by rw [hs'_f]; exact inv.nsTimes_bound
              ns_unheld_le := by rw [hs'_f]; exact inv.ns_unheld_le
              cache_spaced_le_since := by rw [hs'_f]; exact inv.cache_spaced_le_since
              retransChangedAt_le := by rw [hs'_f]; exact inv.retransChangedAt_le
              routers_nodup := by rw [hs'_f]; exact inv.routers_nodup
              routers_eq := by rw [hs'_f]; exact inv.routers_eq
              routers_fields := by rw [hs'_f]; exact inv.routers_fields
              dests_nodup := by rw [hs'_f]; exact inv.dests_nodup
              dests_nonmcast := by rw [hs'_f]; exact inv.dests_nonmcast
              dest_next_lt := by rw [hs'_f]; exact inv.dest_next_lt
              dests_eq := by rw [hs'_f]; exact inv.dests_eq
              vars_eq := by rw [hs'_f]; exact inv.vars_eq
              mtu_bounds := by rw [hs'_f]; exact inv.mtu_bounds
              retrans_bounds := by rw [hs'_f]; exact inv.retrans_bounds
              reachable_bounds := by rw [hs'_f]; exact inv.reachable_bounds
              enabled_eq := by rw [hs'_f]; exact inv.enabled_eq
              enabled_inv := by rw [hs'_f]; exact inv.enabled_inv
              rs_len := by rw [hs'_f]; exact inv.rs_len
              rs_last := by rw [hs'_f]; exact inv.rs_last
              rs_solicit_at := by rw [hs'_f]; exact inv.rs_solicit_at
              due_bound := by rw [hs'_f]; exact inv.due_bound }
          have hs'_eq : s' = { s with neighbours := s'.neighbours, arp_due := s'.arp_due } := by
            rw [hs'_f]
          refine ⟨s', { run := ?_, frame := hs'_eq, inv := hinv', scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, Or.inr ⟨by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, rfl, rfl⟩⟩⟩ }⟩
          · refine hR0.trans (hR.symm.trans ?_)
            clear hR hR0
            have readyRun : (do
                let ready ← fictionet_layer_link.Link.ready_at Mem s1 idx
                fictionet_layer_link.Link.ask_at Mem s1 ready) = ok s' := by
              rw [hrdy, Std.bind_ok, hask]
            cases hk : n1.kept with
            | Empty | Resolved =>
              have granted : fictionet_layer_link.Link.has_resolution_credit Mem s false = ok true := by
                cases creditGranted with
                | true => exact credit
                | false => exact False.elim (blocked ⟨by rw [hk]; decide, credit⟩)
              simpa [hk, granted, hmut, Std.bind_ok, uncurry_apply_pair, s1, n_new, nextCount] using readyRun
            | Unresolved =>
              simpa [hk, hmut, Std.bind_ok, uncurry_apply_pair, s1, n_new, nextCount] using readyRun
          rw [hs'_nb]
          have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set, hnb8]; exact hidx_lt) ∈ _ := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'
      · have hidx8 : idx.val = 8 := by
          have : ¬ (idx.val < 8) := fun hc => hlt8 (by scalar_tac)
          omega
        have hidx_eq : idx = 8#usize := UScalar.eq_of_val_eq hidx8
        simp only [hidx_eq, ↓reduceIte] at hR
        obtain ⟨fp, free_place_spec_post⟩ := free_place_spec s s.now
        have hfp := free_place_spec_post.run
        have hfp_le := free_place_spec_post.le
        have hfp_ok := free_place_spec_post.found
        have hfp_none := free_place_spec_post.full
        rw [hfp, Std.bind_ok] at hR
        by_cases hfp8 : fp = 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hfp8)] at hR
          obtain ⟨freed, hfreed, -, freeFrom⟩ := freed_at_spec s
          obtain ⟨due0, hdue0, -, hdue0_pos⟩ := next_arp_spec s
          obtain ⟨s', ask_at_spec_post⟩ := ask_at_spec { s with arp_due := due0 } freed
          have hask := ask_at_spec_post.run
          have hs'_f := ask_at_spec_post.frame
          have hdue_eq := ask_at_spec_post.due_eq
          have hdue_lt := ask_at_spec_post.due_lt
          rw [hfreed, Std.bind_ok, hdue0, Std.bind_ok, hask] at hR
          have hinv' : StateInv c s' q := by
            rw [hs'_f]
            exact
              { inv with
                arp_due_bound := fun hp m hm hmk hmw => by
                  have hle : s'.arp_due.val ≤ due0.val := by rw [hdue_eq]; exact Nat.min_le_right _ _
                  exact hle.trans (((hdue0_pos hpos).1 m hm hmk hmw).trans (active_arpRetryAt_le s m)) }
          have capacity := hfp_none (by rw [hfp8]; rfl)
          have unchangedRows : s'.neighbours = s.neighbours := by rw [hs'_f]
          have unchangedClock : s'.now = s.now := by rw [hs'_f]
          refine ⟨s', { run := hR0.trans hR.symm, frame := by rw [hs'_f], inv := hinv', scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, Or.inr ⟨?_, ?_⟩⟩ }⟩
          · rw [hs'_f]
            exact hpos
          · by_cases pending : ∃ row ∈ s.neighbours.val, row.kept = .Unresolved ∧ row.want = .Yes
            · left
              rwa [unchangedRows]
            · right
              have stillFull : fictionet_layer_link.Link.free_place Mem s' s'.now = ok 8#usize := by
                obtain ⟨index, free_place_spec_post⟩ := free_place_spec s' s'.now
                have read := free_place_spec_post.run
                have bound := free_place_spec_post.le
                have reusable := free_place_spec_post.found
                have atEnd : index.val = 8 := by
                  by_contra smaller
                  obtain ⟨row, found, free⟩ := reusable (by omega)
                  have member := List.mem_of_getElem? found
                  rw [unchangedRows] at member
                  rw [unchangedClock] at free
                  rcases free with fresh | expired
                  · exact (capacity row member).1 fresh
                  · exact (capacity row member).2 expired
                have exactIndex : index = 8#usize := UScalar.eq_of_val_eq atEnd
                rwa [exactIndex] at read
              refine ⟨by rwa [unchangedRows], stillFull, ?_⟩
              intro beforeLimit
              rw [unchangedClock] at beforeLimit ⊢
              have nextMax : due0.val = U64.max := by
                rcases (hdue0_pos hpos).2 with asleep | ⟨row, member, kept, want, _⟩
                · exact asleep
                · exact False.elim (pending ⟨row, member, kept, want⟩)
              obtain ⟨row, member, freeAt⟩ := freeFrom
              have notWaiting : row.kept ≠ .Unresolved := by
                intro waits
                exact pending ⟨row, member, waits, inv.nb_arp_unresolved_wanted row member waits⟩
              have future : s.now.val < freed.val := by
                rw [freeAt, arpFreeAt, ite_eq_right notWaiting]
                by_contra notFuture
                apply (capacity row member).2
                have pastUntil : row.until.val ≤ s.now.val := by omega
                refine ⟨notWaiting, pastUntil, ?_⟩
                cases asked : row.asked with
                | Never => trivial
                | At at' =>
                  rw [asked] at notFuture
                  unfold whenReady at notFuture
                  dsimp only at notFuture ⊢
                  have retry : RETRY_MS.val = 1000 := by unfold RETRY_MS; rfl
                  have maxTime := u64_max_nat
                  omega
              rw [hdue_eq, nextMax]
              unfold activeAt
              have maxTime := u64_max_nat
              omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hfp8)] at hR
          have hfp_lt : fp.val < 8 := by
            have : fp.val ≠ 8 := fun e => hfp8 (UScalar.eq_of_val_eq e)
            omega
          obtain ⟨old, hold_get, hold_free⟩ := hfp_ok hfp_lt
          simp only [mem_nb_ref, array_as_ref_eq, mem_nb_mut, array_as_mut_eq, Std.bind_ok] at hR
          obtain ⟨before, beforeRead, _⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.neighbours.to_slice fp
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hfp_lt))
          rw [beforeRead, Std.bind_ok] at hR
          simp only [Bool.false_eq_true, ↓reduceIte] at hR
          obtain ⟨granted, credit⟩ : ∃ granted,
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok granted :=
            ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le⟩
          rw [credit, Std.bind_ok] at hR
          cases granted
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hR
            have notPending : isPendingArp old = false := by
              rcases hold_free with ⟨empty, _⟩ | ⟨notPending, _, _⟩
              · simp [isPendingArp, empty]
              · cases h : old.kept <;> simp_all [isPendingArp]
            have available := pending_arp_count_lt_of_available_slot
              (List.mem_of_getElem? hold_get) notPending
            have work := denied_resolution_has_upward_work (ipv6 := false)
              inv.owed_up_len_le available credit
            have same : s = { s with neighbours := s.neighbours, arp_due := s.arp_due } := by
              cases s
              rfl
            exact ⟨s, { run := hR0.trans hR.symm, frame := same, inv := inv, scheduled := fun _ _ _ _ => Or.inl work }⟩
          simp only [↓reduceIte] at hR
          let fresh : Neighbour := { NO_NEIGHBOUR with address := addr }
          obtain ⟨⟨_, back_nb⟩, hmut, _, hback_nb⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s.neighbours.to_slice fp
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hfp_lt))
          let n_new : Neighbour := { fresh with kept := .Unresolved, want := .Yes }
          let s1 : ArrayLink := { s with neighbours := arrayMutBack s.neighbours (back_nb n_new) }
          have hs1_nb : s1.neighbours.val = s.neighbours.val.set fp.val n_new := by
            have hbn : (back_nb n_new).val = s.neighbours.val.set fp.val n_new := by
              rw [hback_nb, slice_set_val, Array.val_to_slice]
            rw [arrayMutBack_val s.neighbours _ (by rw [hbn, List.length_set, hnb8]; rfl), hbn]
          obtain ⟨rdy, hrdy, hrdyv⟩ := ready_at_spec s1 fp hfp_lt
          obtain ⟨s', ask_at_spec_post⟩ := ask_at_spec s1 rdy
          have hask := ask_at_spec_post.run
          have hs'_f := ask_at_spec_post.frame
          have hdue_eq := ask_at_spec_post.due_eq
          have hdue_lt := ask_at_spec_post.due_lt
          have hrun : (do
              let ready ← fictionet_layer_link.Link.ready_at Mem s1 fp
              fictionet_layer_link.Link.ask_at Mem s1 ready) = ok s' := by
            rw [hrdy, Std.bind_ok, hask]
          have hs'_nb : s'.neighbours.val = s.neighbours.val.set fp.val n_new := by rw [hs'_f]; exact hs1_nb
          have hrdy_eq : rdy.val = max (whenReady n_new.asked 1000) (whenReady s.unheld_since s.keep_ms.val) := by
            apply hrdyv n_new
            rw [hs1_nb, List.getElem?_set_self (by rw [hnb8]; exact hfp_lt)]
          have hall_ne : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
            intro m hm hmk
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
            have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
            exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) hmk
          have hinv' : StateInv c s' q :=
            { inv with
              medium := by rw [hs'_f]; exact inv.medium
              station_hw := by rw [hs'_f]; exact inv.station_hw
              station_mac := by rw [hs'_f]; exact inv.station_mac
              station_timeout := by rw [hs'_f]; exact inv.station_timeout
              station_broadcasts := by rw [hs'_f]; exact inv.station_broadcasts
              keep_ms_eq := by rw [hs'_f]; exact inv.keep_ms_eq
              transmits_eq := by rw [hs'_f]; exact inv.transmits_eq
              dad_one := by rw [hs'_f]; exact inv.dad_one
              loopback_s := by rw [hs'_f]; exact inv.loopback_s
              clock_eq := by rw [hs'_f]; exact inv.clock_eq
              addrs4_len := by rw [hs'_f]; exact inv.addrs4_len
              addrs4_nodup := by rw [hs'_f]; exact inv.addrs4_nodup
              addrs4_eq := by rw [hs'_f]; exact inv.addrs4_eq
              nb_arp_waiting := fun row member unresolved => by
                rw [hs'_nb] at member
                have clock : s'.now = s.now := by rw [hs'_f]
                have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [clock, keep]
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_waiting row old unresolved
                · refine ⟨cooldownOver, ?_⟩
                  have zero : n_new.sent.val = 0 := by simp [n_new, fresh, NO_NEIGHBOUR]
                  omega
              nb_arp_unresolved_wanted := fun row member unresolved => by
                rw [hs'_nb] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_unresolved_wanted row old unresolved
                · rfl
              nb_arp_attempts := fun row member unresolved => by
                rw [hs'_nb] at member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_arp_attempts row old unresolved
                · have zero : n_new.sent.val = 0 := by simp [n_new, fresh, NO_NEIGHBOUR]
                  omega
              nb_arp_cooldown := by
                intro address expiry live
                have clock : s'.now = s.now := by rw [hs'_f]
                rw [clock] at live
                rw [hs'_nb]
                refine inv.arp_cooldown_set fp.val n_new (fun row read _ => ?_)
                  (fun empty => by cases empty) address expiry live
                rw [hold_get] at read
                obtain rfl := Option.some.inj read
                rcases hold_free with ⟨-, fresh⟩ | ⟨-, expired, -⟩
                · rw [fresh]
                  exact Nat.zero_le _
                · exact expired
              nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                rw [hs'_nb] at hm1 hm2
                by_cases hi_eq : i = fp.val
                · subst hi_eq
                  rw [List.getElem?_set_self (by rw [hnb8]; exact hfp_lt)] at hm1; cases hm1
                  rw [List.getElem?_set_ne (Ne.symm (Ne.symm hij))] at hm2
                  exact (hall_ne m2 (List.mem_of_getElem? hm2) hne2).symm
                · by_cases hj_eq : j = fp.val
                  · subst hj_eq
                    rw [List.getElem?_set_self (by rw [hnb8]; exact hfp_lt)] at hm2; cases hm2
                    rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                    exact hall_ne m1 (List.mem_of_getElem? hm1) hne1
                  · rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                    rw [List.getElem?_set_ne (Ne.symm hj_eq)] at hm2
                    exact inv.nb_nodup i j hi hj hij m1 m2 hm1 hm2 hne1 hne2
              nb_resolved_in_table := fun m hm hmr hmu => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [hs'_now] at hmu; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = fp.val
                · subst hji; rw [List.getElem_set_self] at hmr; cases hmr
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                  rw [hs'_keep]
                  exact inv.nb_resolved_in_table _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmr hmu
              table_in_nb := fun ea hea hlt => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                have hs'_unh : s'.unheld_since = s.unheld_since := by rw [hs'_f]
                rw [hs'_now, hs'_keep] at hlt
                rcases inv.table_in_nb ea hea hlt with ⟨m, hm_mem, hmr, hmea, hlem, hmu⟩ | hun
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  have hji : j ≠ fp.val := by
                    intro heq; subst heq
                    have hmj : s.neighbours.val[fp.val] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                    rw [hmj] at hmr hmu
                    rcases hold_free with ⟨hke, -⟩ | ⟨-, hexp, -⟩
                    · rw [hke] at hmr; cases hmr
                    · rw [hmu] at hexp; omega
                  refine ⟨s.neighbours.val[j], ?_, hmr, hmea, by rw [hs'_keep]; exact hlem, by rw [hs'_keep]; exact hmu⟩
                  rw [hs'_nb]
                  have hmem' : (s.neighbours.val.set fp.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                  rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr (by rw [hs'_unh]; exact hun)
              table_pro := by rw [hs'_f]; exact inv.table_pro
              asked_bound := fun p hp => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                rw [hs'_now]
                rcases inv.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = fp.val
                  · subst hji
                    have hmj : s.neighbours.val[fp.val] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                    rw [hmj] at hmk hmask
                    rcases hold_free with ⟨hke, -⟩ | ⟨-, -, hsp⟩
                    · exact absurd hke hmk
                    · right
                      rw [hmask] at hsp
                      dsimp only at hsp
                      have retry : RETRY_MS.val = 1000 := by unfold RETRY_MS; rfl
                      rw [retry] at hsp
                      omega
                  · left
                    refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [hs'_nb]
                    have hmem' : (s.neighbours.val.set fp.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr h1000
              nb_asked_le := fun m hm a hma => by
                have hs'_now : s'.now = s.now := by rw [hs'_f]
                rw [hs'_now]; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = fp.val
                · subst hji; rw [List.getElem_set_self] at hma; simp [n_new, fresh, NO_NEIGHBOUR] at hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
              unheld_le := by rw [hs'_f]; exact inv.unheld_le
              arp_due_bound := fun hp m hm hmk hmw => by
                have hs'_unh : s'.unheld_since = s.unheld_since := by rw [hs'_f]
                have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                rw [hs'_unh, hs'_keep, hdue_eq]; rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = fp.val
                · subst hji; rw [List.getElem_set_self]
                  rw [← hrdy_eq]; exact Nat.min_le_left _ _
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hb := inv.arp_due_bound hpos _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                  exact Nat.le_trans (Nat.min_le_right _ _) hb
              nb_want_unicast := fun m hm hmk hmw => by
                rw [hs'_nb] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = fp.val
                · subst hji; rw [List.getElem_set_self]
                  exact ⟨hne_max, hne_14⟩
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact inv.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
              owed_start_lt := by rw [hs'_f]; exact inv.owed_start_lt
              owed_len_le := by rw [hs'_f]; exact inv.owed_len_le
              owed_arp_rel := by rw [hs'_f]; exact inv.owed_arp_rel
              owed_nd_rel := by rw [hs'_f]; exact inv.owed_nd_rel
              owed_up_start_lt := by rw [hs'_f]; exact inv.owed_up_start_lt
              owed_up_len_le := by rw [hs'_f]; exact inv.owed_up_len_le
              owed_up_eq := by rw [hs'_f]; exact inv.owed_up_eq
              own_len_le := by rw [hs'_f]; exact inv.own_len_le
              own_nonzero := by rw [hs'_f]; exact inv.own_nonzero
              own_nodup := by rw [hs'_f]; exact inv.own_nodup
              own_eq := by rw [hs'_f]; exact inv.own_eq
              dups_mem := by rw [hs'_f]; exact inv.dups_mem
              own_dad_inv := by rw [hs'_f]; exact inv.own_dad_inv
              own_refused_inv := by (try rw [hs'_f]); exact inv.own_refused_inv
              active_count_lt := by rw [hs'_f]; exact inv.active_count_lt
              cache_nodup := by rw [hs'_f]; exact inv.cache_nodup
              cache_nonmcast := by rw [hs'_f]; exact inv.cache_nonmcast
              cache_eq := by rw [hs'_f]; exact inv.cache_eq
              cache_fields := by rw [hs'_f]; exact inv.cache_fields
              cache_failed := by rw [hs'_f]; exact inv.cache_failed
              nd_cooldown := by rw [hs'_f]; exact inv.nd_cooldown
              owedNs_perm := by rw [hs'_f]; exact inv.owedNs_perm
              nsTimes_bound := by rw [hs'_f]; exact inv.nsTimes_bound
              ns_unheld_le := by rw [hs'_f]; exact inv.ns_unheld_le
              cache_spaced_le_since := by rw [hs'_f]; exact inv.cache_spaced_le_since
              retransChangedAt_le := by rw [hs'_f]; exact inv.retransChangedAt_le
              routers_nodup := by rw [hs'_f]; exact inv.routers_nodup
              routers_eq := by rw [hs'_f]; exact inv.routers_eq
              routers_fields := by rw [hs'_f]; exact inv.routers_fields
              dests_nodup := by rw [hs'_f]; exact inv.dests_nodup
              dests_nonmcast := by rw [hs'_f]; exact inv.dests_nonmcast
              dest_next_lt := by rw [hs'_f]; exact inv.dest_next_lt
              dests_eq := by rw [hs'_f]; exact inv.dests_eq
              vars_eq := by rw [hs'_f]; exact inv.vars_eq
              mtu_bounds := by rw [hs'_f]; exact inv.mtu_bounds
              retrans_bounds := by rw [hs'_f]; exact inv.retrans_bounds
              reachable_bounds := by rw [hs'_f]; exact inv.reachable_bounds
              enabled_eq := by rw [hs'_f]; exact inv.enabled_eq
              enabled_inv := by rw [hs'_f]; exact inv.enabled_inv
              rs_len := by rw [hs'_f]; exact inv.rs_len
              rs_last := by rw [hs'_f]; exact inv.rs_last
              rs_solicit_at := by rw [hs'_f]; exact inv.rs_solicit_at
              due_bound := by rw [hs'_f]; exact inv.due_bound }
          have hs'_eq : s' = { s with neighbours := s'.neighbours, arp_due := s'.arp_due } := by
            rw [hs'_f]
          refine ⟨s', { run := ?_, frame := hs'_eq, inv := hinv', scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, Or.inr ⟨by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, rfl, rfl⟩⟩⟩ }⟩
          · refine hR0.trans (hR.symm.trans ?_)
            clear hR hR0
            simpa [hmut, Std.bind_ok, uncurry_apply_pair, s1, n_new, fresh] using hrun
          rw [hs'_nb]
          have hmem' : (s.neighbours.val.set fp.val n_new)[fp.val]'(by rw [List.length_set, hnb8]; exact hfp_lt) ∈ _ := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'

end LinkLayerArp
