import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Constants

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `resolve4_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 7: IPv4 `resolve4`, `header`, and `wrap` -/

/-- What `resolve4_spec` gives about `s'`. -/
structure Resolve4SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (addr : U32) (s' : ArrayLink) : Prop where
  run : fictionet_layer_link.Link.resolve4 Mem s s.now addr = ok s'
  frame : s' = { s with
    neighbours := s'.neighbours
    neighbours_used := s'.neighbours_used
    neighbour_hint := s'.neighbour_hint
    arp_due := s'.arp_due }
  inv : StateInv c s' q
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q
  rows : s'.neighbours.val = s.neighbours.val ∨ ∃ index old next,
    s.neighbours.val[index]? = some old ∧ next.address = addr ∧ isPending next.kept ∧
      s'.neighbours.val = s.neighbours.val.set index next
  scheduled : (s.addresses_len.val > 0 →
      fictionet_layer_link.Link.arp_group4 Mem s addr = ok false →
      fictionet_layer_link.Link.failed4 Mem s s.now addr = ok false →
      (∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) →
      0 < s'.owed_up_len.val ∨
      (s'.arp_due.val < U64.max ∧ s'.addresses_len.val > 0 ∧
        ((∃ n ∈ s'.neighbours.val, isPending n.kept ∧ n.want = .Yes) ∨
          ((∀ m ∈ s'.neighbours.val,
            ¬ (m.kept = .Empty ∧ m.until = 0#u64) ∧ ¬ ArpSlotReusable m s.now) ∧
            fictionet_layer_link.Link.free_place Mem s' s'.now = ok 8#usize ∧
            (s'.now.val < U64.max - 1 → s'.now.val < s'.arp_due.val)))))

theorem resolve4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    ∃ s', Resolve4SpecPost c s q addr s' := by
  have ofRun := fun s' => (resolve4_effect Mem s s.now addr s').mpr
  obtain ⟨group, groupRead, groupOf⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec Mem s s.ipv4_broadcasts.to_slice rfl addr)
  cases group with
  | true =>
    exact ⟨s, { run := ofRun s (.group groupRead), frame := rfl, inv := inv, requests_recorded := id, rows := .inl rfl, scheduled := (fun _ ordinary _ _ =>
      Bool.noConfusion (Result.ok_injective (groupRead.symm.trans ordinary))) }⟩
  | false =>
    obtain ⟨failed, failedRead, assessment⟩ := failed4_read_at s s.now addr
    cases failed with
    | true =>
      exact ⟨s, { run := ofRun s (.failed groupRead failedRead), frame := rfl, inv := inv, requests_recorded := id, rows := .inl rfl, scheduled := (fun _ _ fresh _ =>
        Bool.noConfusion (Result.ok_injective (failedRead.symm.trans fresh))) }⟩
    | false =>
    have notGroup : ¬ (addr.val / 2 ^ 28 = 14 ∨ addr = core.num.U32.MAX ∨
        (addr &&& 3#u32) = 3#u32 ∧ addr ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val) :=
      fun group => Bool.noConfusion (groupOf.mpr (by simpa only [Array.val_to_slice] using group))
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
    · refine ⟨s, { run := ofRun s (.unaddressed groupRead failedRead h0), frame := rfl, inv := inv, requests_recorded := id, rows := .inl rfl,
                     scheduled := fun hpos _ _ _ => ?_ }⟩
      exfalso
      rw [h0] at hpos
      simp at hpos
    · have hpos : s.addresses_len.val > 0 := by
        have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨idx, place_of_spec_post⟩ := place_of_spec s addr inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
      have hidx := place_of_spec_post.run
      have hidx_le := place_of_spec_post.idx_le
      have hidx_ok := place_of_spec_post.found
      have hidx_prev := place_of_spec_post.none_before
      have hnb8 : s.neighbours.val.length = 8 := nb_len_8 s
      by_cases hlt8 : idx < 8#usize
      · have hidx_ne : idx ≠ 8#usize := by
          intro eq
          rw [eq] at hlt8
          exact (lt_irrefl _) hlt8
        have hidx_lt : idx.val < 8 := by scalar_tac
        obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hidx_lt
        by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
        · exact ⟨s, { run := (ofRun s (.held groupRead failedRead h0 (neighbours_len_eq s) hidx hidx_ne
            (by rw [held_eq_spec, hn_get]; simp [hheld]))), frame := rfl, inv := inv, requests_recorded := id, rows := .inl rfl, scheduled := fun _ _ _ hnot => absurd hheld (hnot n (List.mem_of_getElem? hn_get) haddr) }⟩
        · have heldFalse : fictionet_layer_link.Link.held Mem s idx s.now = ok false := by
            rw [held_eq_spec, hn_get]; simp [hheld]
          obtain ⟨before, beforeRead, beforeVal⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.neighbours.to_slice idx
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
          have beforeEq : before = n := by
            simp only [Array.val_to_slice] at beforeVal
            rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
            exact beforeVal.trans (Option.some.inj hn_get)
          obtain ⟨creditGranted, credit⟩ : ∃ granted,
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok granted :=
            ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le⟩
          by_cases blocked : ¬ isPending n.kept ∧
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok false
          · obtain ⟨notPending, noCredit⟩ := blocked
            have work := denied_resolution_has_upward_work (ipv6 := false) inv.owed_up_len_le
              (pending_arp_count_lt_of_available_slot (List.mem_of_getElem? hn_get)
                (by cases hk : n.kept <;> simp_all [isPendingArp])) noCredit
            have same : s = { s with
                neighbours := s.neighbours
                neighbours_used := s.neighbours_used
                neighbour_hint := s.neighbour_hint
                arp_due := s.arp_due } := by
              cases s
              rfl
            have settled : pendingAt idx 8#usize before = false := by
              rw [beforeEq]; unfold pendingAt; rw [ite_eq_right hidx_ne]
              cases hk : n.kept <;> simp_all
            exact ⟨s, { run := (ofRun s (.taken groupRead failedRead h0 (neighbours_len_eq s) hidx
              (.own hidx_ne heldFalse) (.noCredit (mem_nb_ref s.neighbours) beforeRead settled noCredit))),
                        frame := same, inv := inv, requests_recorded := id, rows := .inl rfl, scheduled := fun _ _ _ _ => Or.inl work }⟩
          obtain ⟨used1, hused1, hused1_val⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
          have h1v : (1#usize : Usize).val = 1 := rfl
          have hu1_eq : used1.val = idx.val + 1 := by omega
          have hgu_le : (grownUsed s.neighbours_used used1).val ≤ 8 := by
            have := inv.nb_used_bound.1
            unfold grownUsed; split <;> omega
          have hgu_ge_old : s.neighbours_used.val ≤ (grownUsed s.neighbours_used used1).val := by
            unfold grownUsed; split
            · rename_i hgt; have : s.neighbours_used.val < used1.val := hgt; omega
            · exact le_refl _
          have hgu_gt_idx : idx.val < (grownUsed s.neighbours_used used1).val := by
            unfold grownUsed; split
            · omega
            · rename_i hle; have : ¬ (s.neighbours_used.val < used1.val) := hle; omega
          let mid0 : ArrayLink := { s with neighbours_used := grownUsed s.neighbours_used used1 }
          let mid1 : ArrayLink := { mid0 with neighbour_hint := forgottenHint s.neighbour_hint idx }
          have hforget : Link.forget_neighbour_hint Mem mid0 idx = ok mid1 :=
            forget_neighbour_hint_eq Mem mid0 idx
          obtain ⟨⟨n1, back_nb⟩, hmut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hidx_lt))
          have hn1_eq : n1 = n := by
            simp only [Array.val_to_slice] at hn1v
            rw [List.getElem?_eq_getElem (by rw [hnb8]; exact hidx_lt)] at hn_get
            exact hn1v.trans (Option.some.inj hn_get)
          subst hn1_eq
          let n_new : Neighbour := { roundRow (isPending n1.kept) n1 with want := .Yes, origin := .Ours }
          have newAddress : n_new.address = n1.address := roundRow_address _ _
          have newAsked : n_new.asked = n1.asked := roundRow_asked _ _
          have newPending : isPending n_new.kept := roundRow_pending n1
          let s1 : ArrayLink := { mid1 with neighbours := arrayMutBack s.neighbours (back_nb n_new) }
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
          have hs'_f0 : s' = { s with
              neighbours := s'.neighbours
              neighbours_used := s'.neighbours_used
              neighbour_hint := s'.neighbour_hint
              arp_due := s'.arp_due } := by
            rw [hs'_f]
          have hrdy_eq : rdy.val = whenReady n_new.asked 1000 := by
            apply hrdyv n_new
            rw [hs1_nb, List.getElem?_set_self (by rw [hnb8]; exact hidx_lt)]
          have hinv' : StateInv c s' q :=
            (LinkStateFrame.inv_frame inv [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] []
              (by frame_same [hs'_f0, hs'_nb])
              (by frame_same)
              (by
                state_frame_rest
                case nbNodup =>
                  exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                      rw [hs'_nb] at hm1 hm2
                      have hg : ∀ k (hk : k < 8) m, (s.neighbours.val.set idx.val n_new)[k]? = some m →
                          ∃ m0, s.neighbours.val[k]? = some m0 ∧ (m.kept ≠ .Empty → m0.kept ≠ .Empty) ∧ m.address = m0.address := by
                        intro k hk m hm
                        by_cases hki : k = idx.val
                        · subst hki; rw [List.getElem?_set_self (by rw [hnb8]; exact hk)] at hm; cases hm
                          exact ⟨n1, hn_get, fun _ => hne, newAddress⟩
                        · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, id, rfl⟩
                      obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                      obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                      rw [ha1, ha2]
                      exact inv.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 hne1) (hk2 hne2)
                case nbClaimsDistinct =>
                  have clock : s'.now = s.now := by rw [hs'_f]
                  rw [hs'_nb, clock]
                  exact inv.nb_claims_distinct.replace hn_get newAddress (fun _ => .inl hne)
                case nbResolvedInTable =>
                  exact fun m hm hmr hmu => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                      rw [hs'_now] at hmu; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx.val
                      · subst hji; rw [List.getElem_set_self] at hmr; exact absurd newPending (by rw [hmr]; decide)
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                        rw [hs'_keep]
                        exact inv.nb_resolved_in_table _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmr hmu
                case askedBound =>
                  exact fun p hp => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]
                      rcases inv.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                      · left
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                        by_cases hji : j = idx.val
                        · subst hji
                          have hmj : s.neighbours.val[idx.val] = n1 := by rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                          refine ⟨n_new, ?_, fun empty => absurd newPending (by rw [empty]; decide), by rw [newAddress, ← hmj]; exact hma, a,
                            by rw [newAsked, ← hmj]; exact hmask, hpa⟩
                          rw [hs'_nb]
                          have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                          rwa [List.getElem_set_self] at hmem'
                        · refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                          rw [hs'_nb]
                          have hmem' : (s.neighbours.val.set idx.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                          rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                      · exact Or.inr h1000
                case nbAskedLe =>
                  exact fun m hm a hma => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx.val
                      · subst hji; rw [List.getElem_set_self, newAsked] at hma
                        exact inv.nb_asked_le n1 (List.mem_of_getElem? hn_get) a hma
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                        exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                case nbEmptySpaced =>
                  exact fun m hm he a hma => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx.val
                      · subst hji; rw [List.getElem_set_self] at he; exact absurd newPending (by rw [he]; decide)
                      · rw [List.getElem_set_ne (Ne.symm hji)] at he hma
                        exact inv.nb_empty_spaced _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he a hma
                case arpDueBound =>
                  exact fun hp m hm hmk hmw => by
                      rw [hdue_eq]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx.val
                      · subst hji; rw [List.getElem_set_self]
                        rw [← hrdy_eq]; exact Nat.min_le_left _ _
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        have hb := inv.arp_due_bound hpos _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                        exact Nat.le_trans (Nat.min_le_right _ _) hb
                case nbWantUnicast =>
                  exact fun m hm hmk hmw => by
                      rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx.val
                      · subst hji; rw [List.getElem_set_self]
                        exact ⟨by rw [newAddress, haddr]; exact hne_max, by rw [newAddress, haddr]; exact hne_14⟩
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        exact inv.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                case nbArpUnresolvedWanted =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_unresolved_wanted row old unresolved
                      · rfl
                case nbArpAttempts =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_attempts row old unresolved
                      · by_cases original : isPending n1.kept
                        · have prior := inv.nb_arp_attempts n1 (List.mem_of_getElem? hn_get) original
                          refine ⟨by simpa [n_new, roundRow, original] using prior.1, fun positive => ⟨rfl, ?_⟩⟩
                          have positive' : 0 < n1.sent.val := by simpa [n_new, roundRow, original] using positive
                          simpa [ArpFailureAttemptHistory, n_new, roundRow, original] using (prior.2 positive').2
                        · have zero : n_new.sent.val = 0 := by simp [n_new, roundRow, original]
                          omega
                case nbArpWaiting =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      have clock : s'.now = s.now := by rw [hs'_f]
                      have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                      rw [clock, keep]
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_waiting row old unresolved
                      · refine ⟨by rw [newAddress, haddr]; exact cooldownOver, ?_⟩
                        intro counted
                        have original : isPending n1.kept := by
                          by_contra wasNot
                          have zero : n_new.sent.val = 0 := by simp [n_new, roundRow, wasNot]
                          omega
                        have positive : 0 < n1.sent.val := by simpa [n_new, roundRow, original] using counted
                        rw [newAddress]
                        exact (inv.nb_arp_waiting n1 (List.mem_of_getElem? hn_get) original).2 positive
                case nbArpCooldown =>
                  intro address expiry live
                  have clock : s'.now = s.now := by rw [hs'_f]
                  rw [clock] at live
                  rw [hs'_nb]
                  refine inv.arp_cooldown_set idx.val n_new (fun row read empty => ?_)
                    (fun empty => absurd newPending (by rw [empty]; decide)) address expiry live
                  rw [hn_get] at read
                  obtain rfl := Option.some.inj read
                  exact False.elim (hne empty)
                case nbUsedBound =>
                  have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                  rw [hu_eq]
                  refine ⟨hgu_le, fun j hj_ge hj8 m hm => ?_⟩
                  rw [hs'_nb, List.getElem?_set_ne (by omega)] at hm
                  exact inv.nb_used_bound.2 j (by omega) hj8 m hm
                case nbHintValid =>
                  intro hnz
                  have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                  have hh_eq : s'.neighbour_hint = forgottenHint s.neighbour_hint idx := by rw [hs'_f]
                  rw [hh_eq] at hnz ⊢
                  unfold forgottenHint at hnz ⊢
                  by_cases hsame : s.neighbour_hint.at = idx
                  · rw [ite_eq_left hsame] at hnz
                    exact absurd rfl hnz
                  · rw [ite_eq_right hsame] at hnz ⊢
                    obtain ⟨hlt_u, m, hget_m, hres_m, hma, hml, hmu⟩ := inv.nb_hint_valid hnz
                    have hne_val : idx.val ≠ s.neighbour_hint.at.val := fun heq =>
                      hsame (UScalar.eq_of_val_eq heq.symm)
                    refine ⟨by rw [hu_eq]; omega, m, ?_, hres_m, hma, hml, hmu⟩
                    rw [hs'_nb, List.getElem?_set_ne hne_val]
                    exact hget_m))
          have hs'_eq : s' = { s with
              neighbours := s'.neighbours
              neighbours_used := s'.neighbours_used
              neighbour_hint := s'.neighbour_hint
              arp_due := s'.arp_due } := by
            rw [hs'_f]
          have keepRequests (old : ArpRequestsRecorded s q) : ArpRequestsRecorded s' q :=
            old.write hs'_nb fun at_ named => by
              rw [newAddress]
              exact old n1 (List.mem_of_getElem? hn_get) at_ (newAsked ▸ named)
          refine ⟨s', { run := ?_, frame := hs'_eq, inv := hinv', requests_recorded := keepRequests,
                        rows := .inr ⟨idx.val, _, _, hn_get, newAddress.trans haddr, newPending, hs'_nb⟩, scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, newPending, rfl⟩⟩ }⟩
          · have beforeRead' : Slice.index_usize s.neighbours.to_slice idx = ok n1 := by
              rw [beforeRead, beforeEq]
            have row : lookupRow idx 8#usize (pendingAt idx 8#usize n1) addr n1 = n_new := by
              unfold lookupRow startRow pendingAt
              rw [ite_eq_right hidx_ne, ite_eq_right hidx_ne]
            have creditP : Resolve4Credit Mem s (pendingAt idx 8#usize n1) := by
              cases hk : n1.kept with
              | Wanted | Unresolved =>
                have pend : pendingAt idx 8#usize n1 = true := by
                  simp [pendingAt, hidx_ne, hk]
                rw [pend]; exact .pending
              | Empty | Resolved =>
                have pend : pendingAt idx 8#usize n1 = false := by
                  simp [pendingAt, hidx_ne, hk]
                have granted : fictionet_layer_link.Link.has_resolution_credit Mem s false = ok true := by
                  cases creditGranted with
                  | true => exact credit
                  | false => exact False.elim (blocked ⟨by rw [hk]; decide, credit⟩)
                rw [pend]; exact .credit granted
            exact ofRun s' (.taken groupRead failedRead h0 (neighbours_len_eq s) hidx (.own hidx_ne heldFalse)
              (.write (mem_nb_ref s.neighbours) beforeRead' creditP hused1 hforget
                (by rw [mem_nb_mut, array_as_mut_eq]) hmut
                (by rw [row]; exact hrdy) (by rw [row]; exact hask)))
          rw [hs'_nb]
          have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set, hnb8]; exact hidx_lt) ∈ _ := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'
      · have hidx8 : idx.val = 8 := by
          have : ¬ (idx.val < 8) := fun hc => hlt8 (by scalar_tac)
          omega
        have hidx_eq : idx = 8#usize := UScalar.eq_of_val_eq hidx8
        obtain ⟨fp, place_post⟩ := place_for_spec s s.now .Ours
        have hfp := place_post.run
        by_cases hfp8 : fp = 8#usize
        · obtain ⟨freed, hfreed, -, freeFrom⟩ := freed_at_spec s
          obtain ⟨due0, hdue0, -, hdue0_pos⟩ := next_arp_spec s
          obtain ⟨s', ask_at_spec_post⟩ := ask_at_spec { s with arp_due := due0 } freed
          have hask := ask_at_spec_post.run
          have hs'_f := ask_at_spec_post.frame
          have hdue_eq := ask_at_spec_post.due_eq
          have hdue_lt := ask_at_spec_post.due_lt
          have hinv' : StateInv c s' q := by
            rw [hs'_f]
            exact
              (LinkStateFrame.inv_frame inv [.arpDue] []
                (by frame_same)
                (by frame_same)
                (by
                  state_frame_rest
                  case arpDueBound =>
                    exact fun hp m hm hmk hmw => by
                        have hle : s'.arp_due.val ≤ due0.val := by rw [hdue_eq]; exact Nat.min_le_right _ _
                        exact hle.trans ((hdue0_pos hpos).below m hm hmk hmw)))
          have capacity := place_post.none (by rw [hfp8]; rfl)
          have unchangedRows : s'.neighbours = s.neighbours := by rw [hs'_f]
          have unchangedClock : s'.now = s.now := by rw [hs'_f]
          refine ⟨s', { run := ofRun s' (.full groupRead failedRead h0 (neighbours_len_eq s) hidx hidx_eq
                          (by rw [hfp8] at hfp; exact hfp) hfreed hdue0 hask),
                        frame := by rw [hs'_f]
                        inv := hinv'
                        requests_recorded := fun old => old.same (congrArg (·.val) unchangedRows)
                        rows := .inl (congrArg (·.val) unchangedRows)
                        scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, ?_, ?_⟩ }⟩
          · rw [hs'_f]
            exact hpos
          · by_cases pending : ∃ row ∈ s.neighbours.val, isPending row.kept ∧ row.want = .Yes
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
                  obtain ⟨notFresh, notReusable, -⟩ := capacity row member
                  rcases free with fresh | expired
                  · exact notFresh fresh
                  · exact notReusable expired
                have exactIndex : index = 8#usize := UScalar.eq_of_val_eq atEnd
                rwa [exactIndex] at read
              refine ⟨fun m hm => ?_, stillFull, ?_⟩
              · rw [unchangedRows] at hm
                obtain ⟨notFresh, notReusable, -⟩ := capacity m hm
                exact ⟨notFresh, notReusable⟩
              intro beforeLimit
              rw [unchangedClock] at beforeLimit ⊢
              have nextMax : due0.val = U64.max := by
                rcases (hdue0_pos hpos).reached with asleep | ⟨row, member, kept, want, _⟩
                · exact asleep
                · exact False.elim (pending ⟨row, member, kept, want⟩)
              obtain ⟨row, member, freeAt⟩ := freeFrom
              have notWaiting : ¬ isPending row.kept := by
                intro waits
                exact pending ⟨row, member, waits, inv.nb_arp_unresolved_wanted row member waits⟩
              obtain ⟨-, notReusable, peerKeeps, oursKeep⟩ := capacity row member
              have future : s.now.val < freed.val := by
                rw [freeAt, arpFreeAt, ite_eq_right notWaiting]
                by_cases empty : row.kept = .Empty
                · rw [ite_eq_left empty]
                  by_contra notFuture
                  apply notReusable
                  have pastUntil : row.until.val ≤ s.now.val := by omega
                  refine ⟨notWaiting, pastUntil, ?_⟩
                  cases asked : row.asked with
                  | Never => trivial
                  | At at' =>
                    rw [asked] at notFuture
                    unfold whenReady at notFuture
                    dsimp only at notFuture ⊢
                    have retry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
                    have maxTime := u64_max_nat
                    omega
                · rw [ite_eq_right empty]
                  have resolved : row.kept = .Resolved := by
                    cases kept : row.kept with
                    | Empty => exact absurd kept empty
                    | Wanted | Unresolved => exact absurd (by rw [kept]; rfl) notWaiting
                    | Resolved => rfl
                  have notSpaced : spacedNow row.asked s.now = false := by
                    cases made : row.origin
                    · simpa [givesWay, resolved, sameOrigin, made] using oursKeep rfl
                    · simpa [givesWay, resolved, sameOrigin, made] using peerKeeps
                  cases asked : row.asked with
                  | Never => simp [spacedNow, asked] at notSpaced
                  | At at' =>
                    simp only [spacedNow, asked, decide_eq_false_iff_not, not_le] at notSpaced
                    unfold whenReady
                    dsimp only
                    have maxTime := u64_max_nat
                    omega
              rw [hdue_eq, nextMax]
              unfold activeAt
              have maxTime := u64_max_nat
              omega
        · have hfp_lt : fp.val < 8 := by
            have : fp.val ≠ 8 := fun e => hfp8 (UScalar.eq_of_val_eq e)
            have := place_post.le
            omega
          obtain ⟨old, hold_get, hold_free⟩ := place_post.found hfp_lt
          have notWaiting : ¬ isPending old.kept := by
            rcases hold_free with (⟨empty, -⟩ | ⟨notWaiting, -⟩) | gives | ⟨-, gives⟩
            · rw [empty]; intro same; cases same
            · exact notWaiting
            · rw [(givesWay_true gives).resolved]; intro same; cases same
            · rw [(givesWay_true gives).resolved]; intro same; cases same
          have emptyPast : old.kept = .Empty → old.until.val ≤ s.now.val := by
            intro empty
            rcases hold_free with (⟨-, fresh⟩ | ⟨-, expired, -⟩) | gives | ⟨-, gives⟩
            · rw [fresh]; exact Nat.zero_le _
            · exact expired
            · rw [(givesWay_true gives).resolved] at empty; cases empty
            · rw [(givesWay_true gives).resolved] at empty; cases empty
          have spacedOld : old.kept ≠ .Empty →
              (match old.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val) := by
            intro kept
            rcases hold_free with (⟨empty, -⟩ | ⟨-, -, spaced⟩) | gives | ⟨-, gives⟩
            · exact absurd empty kept
            · cases asked : old.asked with
              | Never => trivial
              | At t => simpa [asked, LinkEffect.retry_ms_eq] using spaced
            · exact (spacedNow_iff _ _).mp (givesWay_true gives).spaced
            · exact (spacedNow_iff _ _).mp (givesWay_true gives).spaced
          obtain ⟨before, beforeRead, _⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.neighbours.to_slice fp
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hfp_lt))
          have notPendingAt : pendingAt idx 8#usize before = false := by
            unfold pendingAt; rw [ite_eq_left hidx_eq]
          obtain ⟨granted, credit⟩ : ∃ granted,
              fictionet_layer_link.Link.has_resolution_credit Mem s false = ok granted :=
            ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le⟩
          cases granted
          case false =>
            have notPending : isPendingArp old = false := by
              cases h : old.kept <;> simp_all [isPendingArp]
            have available := pending_arp_count_lt_of_available_slot
              (List.mem_of_getElem? hold_get) notPending
            have work := denied_resolution_has_upward_work (ipv6 := false)
              inv.owed_up_len_le available credit
            have same : s = { s with
                neighbours := s.neighbours
                neighbours_used := s.neighbours_used
                neighbour_hint := s.neighbour_hint
                arp_due := s.arp_due } := by
              cases s
              rfl
            exact ⟨s, { run := (ofRun s (.taken groupRead failedRead h0 (neighbours_len_eq s) hidx
              (.fresh hidx_eq hfp hfp8) (.noCredit (mem_nb_ref s.neighbours) beforeRead notPendingAt credit))),
                        frame := same, inv := inv, requests_recorded := id, rows := .inl rfl, scheduled := fun _ _ _ _ => Or.inl work }⟩
          obtain ⟨used1, hused1, hused1_val⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := fp) (y := 1#usize) (by scalar_tac))
          have h1v : (1#usize : Usize).val = 1 := rfl
          have hu1_eq : used1.val = fp.val + 1 := by omega
          have hgu_le : (grownUsed s.neighbours_used used1).val ≤ 8 := by
            have := inv.nb_used_bound.1
            unfold grownUsed; split <;> omega
          have hgu_ge_old : s.neighbours_used.val ≤ (grownUsed s.neighbours_used used1).val := by
            unfold grownUsed; split
            · rename_i hgt; have : s.neighbours_used.val < used1.val := hgt; omega
            · exact le_refl _
          have hgu_gt_fp : fp.val < (grownUsed s.neighbours_used used1).val := by
            unfold grownUsed; split
            · omega
            · rename_i hle; have : ¬ (s.neighbours_used.val < used1.val) := hle; omega
          let mid0 : ArrayLink := { s with neighbours_used := grownUsed s.neighbours_used used1 }
          let mid1 : ArrayLink := { mid0 with neighbour_hint := forgottenHint s.neighbour_hint fp }
          have hforget : Link.forget_neighbour_hint Mem mid0 fp = ok mid1 :=
            forget_neighbour_hint_eq Mem mid0 fp
          let fresh : Neighbour := { NO_NEIGHBOUR with address := addr }
          obtain ⟨⟨oldRow, back_nb⟩, hmut, _, hback_nb⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s.neighbours.to_slice fp
              (by simp [Slice.length, Array.val_to_slice, hnb8]; exact hfp_lt))
          let n_new : Neighbour :=
            { fresh with kept := .Wanted, «until» := 0#u64, sent := 0#u8, want := .Yes, origin := .Ours }
          let s1 : ArrayLink := { mid1 with neighbours := arrayMutBack s.neighbours (back_nb n_new) }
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
          have hs'_nb : s'.neighbours.val = s.neighbours.val.set fp.val n_new := by rw [hs'_f]; exact hs1_nb
          have hs'_f0 : s' = { s with
              neighbours := s'.neighbours
              neighbours_used := s'.neighbours_used
              neighbour_hint := s'.neighbour_hint
              arp_due := s'.arp_due } := by
            rw [hs'_f]
          have hrdy_eq : rdy.val = whenReady n_new.asked 1000 := by
            apply hrdyv n_new
            rw [hs1_nb, List.getElem?_set_self (by rw [hnb8]; exact hfp_lt)]
          have hall_ne : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
            intro m hm hmk
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
            have hj8 : j < 8 := by rw [hnb8] at hj; exact hj
            exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) hmk
          have hinv' : StateInv c s' q :=
            (LinkStateFrame.inv_frame inv [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] []
              (by frame_same [hs'_f0, hs'_nb])
              (by frame_same)
              (by
                state_frame_rest
                case nbNodup =>
                  exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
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
                case nbClaimsDistinct =>
                  have clock : s'.now = s.now := by rw [hs'_f]
                  rw [hs'_nb, clock]
                  refine inv.nb_claims_distinct.write (by rw [hnb8]; exact hfp_lt) (fun _ _ row present _ claimed => ?_)
                  intro same
                  have named : row.address = addr := same.symm
                  rcases claimed with used | cooling
                  · exact hall_ne row (List.mem_of_getElem? present) used named
                  · by_cases empty : row.kept = .Empty
                    · cases assessment.mpr ⟨row, List.mem_of_getElem? present, empty, named, cooling⟩
                    · exact hall_ne row (List.mem_of_getElem? present) empty named
                case nbResolvedInTable =>
                  exact fun m hm hmr hmu => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      have hs'_keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                      rw [hs'_now] at hmu; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = fp.val
                      · subst hji; rw [List.getElem_set_self] at hmr; cases hmr
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                        rw [hs'_keep]
                        exact inv.nb_resolved_in_table _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmr hmu
                case askedBound =>
                  exact fun p hp => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]
                      rcases inv.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                        by_cases hji : j = fp.val
                        · subst hji
                          have hmj : s.neighbours.val[fp.val] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                          rw [hmj] at hmk hmask
                          right
                          have hsp := spacedOld hmk
                          rw [hmask] at hsp
                          dsimp only at hsp
                          omega
                        · left
                          refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                          rw [hs'_nb]
                          have hmem' : (s.neighbours.val.set fp.val n_new)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                          rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                      · exact Or.inr h1000
                case nbAskedLe =>
                  exact fun m hm a hma => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = fp.val
                      · subst hji; rw [List.getElem_set_self] at hma; simp [n_new, fresh, LinkEffect.no_neighbour_eq] at hma
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                        exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                case nbEmptySpaced =>
                  exact fun m hm he a hma => by
                      have hs'_now : s'.now = s.now := by rw [hs'_f]
                      rw [hs'_now]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = fp.val
                      · subst hji; rw [List.getElem_set_self] at he; cases he
                      · rw [List.getElem_set_ne (Ne.symm hji)] at he hma
                        exact inv.nb_empty_spaced _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he a hma
                case arpDueBound =>
                  exact fun hp m hm hmk hmw => by
                      rw [hdue_eq]; rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = fp.val
                      · subst hji; rw [List.getElem_set_self]
                        rw [← hrdy_eq]; exact Nat.min_le_left _ _
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        have hb := inv.arp_due_bound hpos _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                        exact Nat.le_trans (Nat.min_le_right _ _) hb
                case nbWantUnicast =>
                  exact fun m hm hmk hmw => by
                      rw [hs'_nb] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = fp.val
                      · subst hji; rw [List.getElem_set_self]
                        exact ⟨hne_max, hne_14⟩
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        exact inv.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                case nbArpUnresolvedWanted =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_unresolved_wanted row old unresolved
                      · rfl
                case nbArpAttempts =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_attempts row old unresolved
                      · have zero : n_new.sent.val = 0 := by simp [n_new]
                        omega
                case nbArpWaiting =>
                  exact fun row member unresolved => by
                      rw [hs'_nb] at member
                      have clock : s'.now = s.now := by rw [hs'_f]
                      have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                      rw [clock, keep]
                      rcases List.mem_or_eq_of_mem_set member with old | rfl
                      · exact inv.nb_arp_waiting row old unresolved
                      · refine ⟨cooldownOver, ?_⟩
                        have zero : n_new.sent.val = 0 := by simp [n_new]
                        omega
                case nbArpCooldown =>
                  intro address expiry live
                  have clock : s'.now = s.now := by rw [hs'_f]
                  rw [clock] at live
                  rw [hs'_nb]
                  refine inv.arp_cooldown_set fp.val n_new (fun row read empty => ?_)
                    (fun empty => by cases empty) address expiry live
                  rw [hold_get] at read
                  obtain rfl := Option.some.inj read
                  exact emptyPast empty
                case nbUsedBound =>
                  have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                  rw [hu_eq]
                  refine ⟨hgu_le, fun j hj_ge hj8 m hm => ?_⟩
                  rw [hs'_nb, List.getElem?_set_ne (by omega)] at hm
                  exact inv.nb_used_bound.2 j (by omega) hj8 m hm
                case nbHintValid =>
                  intro hnz
                  have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                  have hh_eq : s'.neighbour_hint = forgottenHint s.neighbour_hint fp := by rw [hs'_f]
                  rw [hh_eq] at hnz ⊢
                  unfold forgottenHint at hnz ⊢
                  by_cases hsame : s.neighbour_hint.at = fp
                  · rw [ite_eq_left hsame] at hnz
                    exact absurd rfl hnz
                  · rw [ite_eq_right hsame] at hnz ⊢
                    obtain ⟨hlt_u, m, hget_m, hres_m, hma, hml, hmu⟩ := inv.nb_hint_valid hnz
                    have hne_val : fp.val ≠ s.neighbour_hint.at.val := fun heq =>
                      hsame (UScalar.eq_of_val_eq heq.symm)
                    refine ⟨by rw [hu_eq]; omega, m, ?_, hres_m, hma, hml, hmu⟩
                    rw [hs'_nb, List.getElem?_set_ne hne_val]
                    exact hget_m))
          have hs'_eq : s' = { s with
              neighbours := s'.neighbours
              neighbours_used := s'.neighbours_used
              neighbour_hint := s'.neighbour_hint
              arp_due := s'.arp_due } := by
            rw [hs'_f]
          have keepRequests (old : ArpRequestsRecorded s q) : ArpRequestsRecorded s' q :=
            old.write hs'_nb fun _ named => by
              change NO_NEIGHBOUR.asked = _ at named
              rw [no_neighbour_eq] at named
              cases named
          refine ⟨s', { run := ?_, frame := hs'_eq, inv := hinv', requests_recorded := keepRequests,
                        rows := .inr ⟨fp.val, _, _, hold_get, rfl, rfl, hs'_nb⟩, scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, rfl, rfl⟩⟩ }⟩
          · have row : lookupRow idx 8#usize (pendingAt idx 8#usize before) addr oldRow = n_new := by
              rw [notPendingAt]; unfold lookupRow startRow; rw [ite_eq_left hidx_eq]; rfl
            exact ofRun s' (.taken groupRead failedRead h0 (neighbours_len_eq s) hidx (.fresh hidx_eq hfp hfp8)
              (.write (mem_nb_ref s.neighbours) beforeRead (by rw [notPendingAt]; exact .credit credit)
                hused1 hforget (by rw [mem_nb_mut, array_as_mut_eq]) hmut (by rw [row]; exact hrdy) (by rw [row]; exact hask)))
          rw [hs'_nb]
          have hmem' : (s.neighbours.val.set fp.val n_new)[fp.val]'(by rw [List.length_set, hnb8]; exact hfp_lt) ∈ _ := List.getElem_mem _
          rwa [List.getElem_set_self] at hmem'

end LinkLayerArp
