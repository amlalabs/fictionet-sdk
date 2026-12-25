import LinkLayer.Lemmas.Arp.MergeInv
import LinkLayer.Lemmas.Arp.Receive

/-! # A new ARP row keeps the Link invariant

The insert part of `LinkLayerArp.arp_spec` (`LinkLayer/Lemmas/Arp/Receive.lean`), for any link
address: the public neighbour call has no packet, and no check of the address it is given. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- `learn` at an address no live row has, while the rule's table has no pair for it either. The
table takes the new pair whether or not the cache had a place. -/
theorem insert_keeps_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (sender : U32) (sender_link : Std.Array U8 6#usize)
    (ordinary : Link.arp_group4 Mem s sender = ok false)
    (notHeld : ∀ n ∈ s.neighbours.val, n.address = sender → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val))
    (unpaired : ∀ ea ∈ q.arp.table, ea.1.spa ≠ bytes4 sender) :
    ∃ out, Link.learn Mem s sender sender_link s.now .Yes .No = ok (false, out) ∧
      out = { s with
        neighbours := out.neighbours
        neighbours_used := out.neighbours_used
        neighbour_hint := out.neighbour_hint } ∧
      StateInv c out { q with
        arp := { q.arp with table := q.arp.table ++
          [(⟨0x0800, bytes4 sender, sender_link.val.map _root_.Link.ofWire⟩, s.now.val)] }
        failed4 := q.failed4.filter (fun row => row.1 != bytes4 sender) } := by
  let sha := sender_link.val.map _root_.Link.ofWire
  have hsha_eq : sha = sender_link.val.map _root_.Link.ofWire := rfl
  let s2 : ArrayLink := s
  have hs2_now : s2.now = s.now := rfl
  have hs2_keep : s2.keep_ms = s.keep_ms := rfl
  have hinv_s2 : StateInv c s2 q := inv
  let mergeSpec : Bool := false
  let table1 := q.arp.table
  let table2 := if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, sha⟩, s.now.val)]
  have htable2_eq : table2 = if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, sha⟩, s.now.val)] := rfl
  let q2_tbl : _root_.Link.Calls.State := { q with
    arp := { q.arp with table := table2 }
    failed4 := q.failed4.filter (fun row => row.1 != bytes4 sender) }
  change ∃ out, _ ∧ _ ∧ StateInv c out q2_tbl
  obtain ⟨s3, hlearn2, hs3_f, hs3_used, hs3_hint, hs3_cases⟩ :=
    learn_insert_spec s2 sender sender_link .Yes .No nofun ordinary notHeld hinv_s2.nb_nodup hinv_s2.nb_claims_distinct hinv_s2.nb_used_bound
      hinv_s2.nb_hint_valid
  have htbl2_pro : ∀ ea ∈ table2, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧ ea.2 ≤ s.now.val := by
    intro ea hea
    rw [htable2_eq] at hea
    by_cases hms : mergeSpec
    · simp only [hms, ↓reduceIte] at hea; have := hinv_s2.table_pro ea hea; rwa [hs2_now] at this
    · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hea
      rcases hea with h1 | rfl
      · have := hinv_s2.table_pro ea h1; rwa [hs2_now] at this
      · exact ⟨rfl, bytes4_length sender, by rw [hsha_eq]; simp [sender_link.property], le_refl _⟩
  have hsender_in_tbl2 : (⟨0x0800, bytes4 sender, sha⟩, s.now.val) ∈ table2 :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have htbl2_nodup : (table2.map (fun ea => ea.1.spa)).Nodup := by
    change (List.map (fun ea : _root_.Link.Arp.Entry × Nat => ea.1.spa) (q.arp.table ++ [_])).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨inv.table_nodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp hx
    cases List.mem_singleton.mp hy
    exact unpaired ea hea heq
  have table2Waiting (row : Neighbour) (member : row ∈ s2.neighbours.val)
      (unresolved : isPending row.kept) (different : row.address ≠ sender)
      (counted : 0 < row.sent.val) (entry : _root_.Link.Arp.Entry × Nat)
      (found : entry ∈ table2) (same : entry.1.spa = bytes4 row.address) :
      entry.2 + s2.keep_ms.val ≤ s2.now.val := by
    have prior := (hinv_s2.nb_arp_waiting row member unresolved).2 counted entry
    rw [htable2_eq] at found
    by_cases merges : mergeSpec = true
    · simp only [merges, ↓reduceIte] at found
      exact prior found same
    · rw [ite_eq_right merges] at found
      rcases List.mem_append.mp found with old | added
      · exact prior old same
      · have value := List.mem_singleton.mp added
        rw [value] at same
        exact False.elim (different (bytes4_inj same.symm))
  rcases hs3_cases with ⟨hs3_nb, noSender⟩ | ⟨idx, hidx8, old, asked, origin, hold_get, hold_ok, oldCooldown, hask_same, hask_new, hs3_nb_val, othersUnclaimed⟩
  · -- No place for the sender: the cache stays as it was.
    refine ⟨s3, hlearn2, hs3_f, ?_⟩
    exact
      (LinkStateFrame.inv_frame hinv_s2 [.neighboursUsed, .neighbourHint] [.arpTable, .failed4]
        (by frame_same [hs3_f, hs2_now, hs3_nb, hs2_keep])
        (by frame_same)
        (by
          state_frame_rest
          case nbResolvedInTable =>
            exact fun m hm hmr hmu => by
                rw [hs3_nb] at hm
                have hs3_now : s3.now = s2.now := by rw [hs3_f]
                have hs3_keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                rw [hs3_now] at hmu
                obtain ⟨t0, t0_held⟩ := hinv_s2.nb_resolved_in_table m hm hmr hmu
                refine ⟨t0, { t0_held with mem := ?_, until_eq := by rw [hs3_keep]; exact t0_held.until_eq }⟩
                dsimp only [q2_tbl]; rw [htable2_eq]
                by_cases hms : mergeSpec
                · simp only [hms, ↓reduceIte]; exact t0_held.mem
                · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl t0_held.mem
          case tablePro =>
            exact fun ea hea => by
                have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                rw [hs3_now]; exact htbl2_pro ea hea
          case tableNodup =>
            exact htbl2_nodup
          case nbArpAttempts =>
            intro row member pending
            rw [hs3_nb] at member
            obtain ⟨bound, history⟩ := hinv_s2.nb_arp_attempts row member pending
            refine ⟨bound, fun positive => ?_⟩
            obtain ⟨wanted, attempt⟩ := history positive
            exact ⟨wanted, attempt.filter_failed4 sender (noSender row member
              (.inl (LinkEffect.isPending_ne_empty pending)))⟩
          case nbArpWaiting =>
            exact fun row member unresolved => by
                rw [hs3_nb] at member
                have room : row.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
                have old := (hinv_s2.nb_arp_waiting row member unresolved).1
                have clock : s3.now = s2.now := by rw [hs3_f]
                have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                refine ⟨fun expiry prior => by rw [clock]; exact old expiry (List.mem_filter.mp prior).1, ?_⟩
                rw [clock, keep]
                exact table2Waiting row member unresolved (noSender row member (.inl room))
          case nbArpCooldown =>
            intro address expiry live
            have clock : s3.now = s2.now := by rw [hs3_f]
            rw [clock] at live
            rw [hs3_nb]
            exact hinv_s2.arp_cooldown_filter sender
              (fun row member _ named => Nat.le_of_not_gt (fun held =>
                noSender row member (.inr held) named)) address expiry live
          case nbUsedBound => exact hs3_used
          case nbHintValid => exact hs3_hint))
  · -- Inserted at slot `idx` in `s3.neighbours`
    let n_ins : Neighbour :=
      LinkEffect.learnedRow sender sender_link (LinkEffect.learnUntil s2.now s2.keep_ms) s2.now asked origin
    have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
    have hs3_keep : s3.keep_ms = s.keep_ms := by rw [hs3_f, hs2_keep]
    have hask_le : ∀ a : U64, asked = .At a → a.val ≤ s.now.val := by
      intro a ha
      by_cases hsame : old.address = sender ∧ (old.kept ≠ .Empty ∨ s2.now.val < old.until.val)
      · obtain ⟨askedOld, -⟩ := hask_same hsame
        rw [askedOld] at ha
        have := hinv_s2.nb_asked_le old (List.mem_of_getElem? hold_get) a ha
        rwa [hs2_now] at this
      · obtain ⟨askedNever, -⟩ := hask_new hsame
        rw [askedNever] at ha; cases ha
    refine ⟨s3, hlearn2, hs3_f, ?_⟩
    exact
      (LinkStateFrame.inv_frame hinv_s2 [.neighbours, .neighboursUsed, .neighbourHint] [.arpTable, .failed4]
        (by frame_same [hs3_f, hs3_now, hs3_nb_val, hsha_eq, hs2_now, hs2_keep, hs3_keep])
        (by frame_same)
        (by
          state_frame_rest
          case nbNodup =>
            intro i j _ _ different row other here there used otherUsed
            rw [hs3_nb_val] at here there
            have claims := hinv_s2.nb_claims_distinct.write
              (row := n_ins) (by rwa [nb_len_8]) (fun j apart row read _ holds =>
                (othersUnclaimed j apart row read holds).symm)
            exact claims i j different row other here there (.inl used) (.inl otherUsed)
          case nbClaimsDistinct =>
            rw [hs3_nb_val, hs3_now, ← hs2_now]
            exact hinv_s2.nb_claims_distinct.write (by rwa [nb_len_8]) (fun j apart row read _ holds =>
              (othersUnclaimed j apart row read holds).symm)
          case nbResolvedInTable =>
            exact fun m hm hmr hmu => by
                rw [hs3_now] at hmu; rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmr hmu ⊢
                  refine ⟨s.now.val, { mem := by simpa [hsha_eq, LinkEffect.learnedRow] using hsender_in_tbl2,
                                       until_eq := ?_, updated_eq := by rw [← hs2_now]; rfl }⟩
                  simp only [LinkEffect.learnedRow, LinkEffect.learnUntil]
                  rw [Library.u64_saturating_add_val, hs2_now, hs2_keep, hs3_keep]
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                  have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  obtain ⟨t0, t0_held⟩ := hinv_s2.nb_resolved_in_table _ (List.getElem_mem hj0) hmr (by rw [hs2_now]; exact hmu)
                  refine ⟨t0, { t0_held with mem := ?_, until_eq := by rw [hs3_keep]; exact t0_held.until_eq }⟩
                  dsimp only [q2_tbl]; rw [htable2_eq]
                  by_cases hms : mergeSpec
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hms)]; exact t0_held.mem
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hms)]; exact List.mem_append_left _ t0_held.mem
          case tablePro =>
            exact fun ea hea => by rw [hs3_now]; exact htbl2_pro ea hea
          case tableNodup =>
            exact htbl2_nodup
          case askedBound =>
            exact fun p hp => by
                rw [hs3_now]
                rcases hinv_s2.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  by_cases hji : j = idx
                  · subst hji
                    have hmj : s2.neighbours.val[j] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                    rw [hmj] at hmk hma hmask
                    rcases hold_ok with hke | haddr | ⟨-, hsp⟩
                    · exact absurd hke hmk
                    · left
                      obtain ⟨hask_eq, -⟩ := hask_same ⟨haddr, .inl hmk⟩
                      refine ⟨n_ins, ?_, by simp [n_ins, LinkEffect.learnedRow], by dsimp [n_ins, LinkEffect.learnedRow]; rw [← haddr]; exact hma, a, by dsimp [n_ins, LinkEffect.learnedRow]; rw [hask_eq]; exact hmask, hpa⟩
                      rw [hs3_nb_val]
                      have hmem' : (s2.neighbours.val.set j n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                      rwa [List.getElem_set_self] at hmem'
                    · right
                      rw [hmask, hs2_now] at hsp; omega
                  · left
                    refine ⟨s2.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                    rw [hs3_nb_val]
                    have hmem' : (s2.neighbours.val.set idx n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · exact Or.inr (by rw [← hs2_now]; exact h1000)
          case nbAskedLe =>
            exact fun m hm a hma => by
                rw [hs3_now]; rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hma; exact hask_le a hma
                · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                  have := hinv_s2.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                  rwa [hs2_now] at this
          case nbEmptySpaced =>
            exact fun m hm he a hma => by
                rw [hs3_now]; rw [hs3_nb_val] at hm
                rcases List.mem_or_eq_of_mem_set hm with prior | rfl
                · exact hinv_s2.nb_empty_spaced m prior he a hma
                · cases he
          case arpDueBound =>
            exact fun hp m hm hmk hmw => by
                rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                  have hb := hinv_s2.arp_due_bound (by rw [hs3_f] at hp; exact hp) _ (List.getElem_mem hj0) hmk hmw
                  have hdue_eq : s3.arp_due = s2.arp_due := by rw [hs3_f]
                  rw [hdue_eq]; exact hb
          case nbWantUnicast =>
            exact fun m hm hmk hmw => by
                rw [hs3_nb_val] at hm
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                by_cases hji : j = idx
                · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                  exact hinv_s2.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
          case nbArpUnresolvedWanted =>
            exact fun row member unresolved => by
                rw [hs3_nb_val] at member
                rcases List.mem_or_eq_of_mem_set member with prior | rfl
                · exact hinv_s2.nb_arp_unresolved_wanted row prior unresolved
                · cases unresolved
          case nbArpAttempts =>
            intro row member pending
            rw [hs3_nb_val] at member
            obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
            by_cases selected : j = idx
            · subst j
              rw [List.getElem_set_self] at pending
              cases pending
            · rw [List.getElem_set_ne (Ne.symm selected)] at pending ⊢
              have was : j < s2.neighbours.val.length := by rwa [List.length_set] at inside
              obtain ⟨bound, history⟩ := hinv_s2.nb_arp_attempts _ (List.getElem_mem was) pending
              refine ⟨bound, fun positive => ?_⟩
              obtain ⟨wanted, attempt⟩ := history positive
              exact ⟨wanted, attempt.filter_failed4 sender (othersUnclaimed j (Ne.symm selected) _
                (List.getElem?_eq_getElem was) (.inl (LinkEffect.isPending_ne_empty pending)))⟩
          case nbArpWaiting =>
            exact fun row member unresolved => by
                rw [hs3_nb_val] at member
                obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
                by_cases sameIndex : j = idx
                · subst j
                  rw [List.getElem_set_self] at unresolved
                  cases unresolved
                · rw [List.getElem_set_ne (Ne.symm sameIndex)] at unresolved ⊢
                  have oldInside : j < s2.neighbours.val.length := by rwa [List.length_set] at inside
                  let prior := s2.neighbours.val[j]
                  have member := List.getElem_mem oldInside
                  have notEmpty : prior.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
                  have different : prior.address ≠ sender :=
                    othersUnclaimed j (Ne.symm sameIndex) prior (List.getElem?_eq_getElem oldInside) (.inl notEmpty)
                  have oldWaiting := (hinv_s2.nb_arp_waiting prior member unresolved).1
                  have clock : s3.now = s2.now := by rw [hs3_f]
                  have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                  refine ⟨fun expiry recorded => by rw [clock]; exact oldWaiting expiry (List.mem_filter.mp recorded).1, ?_⟩
                  rw [clock, keep]
                  exact table2Waiting prior member unresolved different
          case nbArpCooldown =>
            intro address expiry live
            have clock : s3.now = s2.now := by rw [hs3_f]
            rw [clock] at live
            rw [hs3_nb_val]
            exact hinv_s2.arp_cooldown_learn sender idx n_ins (by rwa [nb_len_8]) rfl rfl
              (fun row read empty => by
                rw [hold_get] at read
                obtain rfl := Option.some.inj read
                exact oldCooldown empty)
              (hinv_s2.nb_claims_distinct.write (by rwa [nb_len_8]) (fun j apart row read _ holds =>
                (othersUnclaimed j apart row read holds).symm))
              address expiry live
          case nbUsedBound => exact hs3_used
          case nbHintValid => exact hs3_hint))

#print axioms insert_keeps_stateInv

end LinkLayerArp
