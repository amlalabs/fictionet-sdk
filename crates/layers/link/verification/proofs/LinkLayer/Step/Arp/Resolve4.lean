import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Place
import LinkLayer.Lemmas.Arp.RefusedLookup
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.OwesFailure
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

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-! ## Part 7: IPv4 `resolve4`, `header`, and `wrap` -/

/-- What `resolve4_spec` gives about `s'`, `es`, `q'`. -/
structure Resolve4SpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State)
    (addr : U32) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.resolve4 lm.mem s s.now addr = ok s'
  frame : s' = { s with
    neighbours := s'.neighbours
    neighbours_used := s'.neighbours_used
    neighbour_hint := s'.neighbour_hint
    owed_up := s'.owed_up
    owed_up_len := s'.owed_up_len
    arp_due := s'.arp_due }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ArpSilentAt c s.now es
  inv : StateInv c s' q'
  nd_stable : ArpPreservesNdAt c s.now q q'
  table_sublist : q'.arp.table.Sublist q.arp.table
  asked_eq : q'.arp.asked = q.arp.asked
  owed_up_v4 : ∀ u ∈ q'.nd.owedUp.drop q.nd.owedUp.length,
    ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'
  scheduled : (s.addresses_len.val > 0 →
      fictionet_layer_link.Link.arp_group4 lm.mem s addr = ok false →
      fictionet_layer_link.Link.failed4 lm.mem s s.now addr = ok false →
      (∀ n ∈ s.neighbours.val, n.address = addr → ¬ (n.kept = .Resolved ∧ s.now.val < n.until.val)) →
      0 < s'.owed_up_len.val ∨
      (s'.arp_due.val < U64.max ∧ s'.addresses_len.val > 0 ∧
        ((∃ n ∈ s'.neighbours.val, isPending n.kept ∧ n.want = .Yes) ∨
          ((∀ m ∈ s'.neighbours.val, ¬ ArpSlotReusable m s.now) ∧
            fictionet_layer_link.Link.free_place lm.mem s' s'.now = ok s'.neighbours.to_slice.len ∧
            (s'.now.val < U64.max - 1 → s'.now.val < s'.arp_due.val)))))

private theorem resolve4_after_due_spec {c : _root_.Link.Calls.Config}
    {sOrig s : lm.State} {qOrig q : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (inv : StateInv c s q) (addr : U32)
    (groupRead : Link.arp_group4 lm.mem sOrig addr = ok false)
    (due : Resolve4Due lm.mem sOrig sOrig.now s)
    (hframe0 : s = { sOrig with neighbours := s.neighbours, owed_up := s.owed_up, owed_up_len := s.owed_up_len })
    (hruns0 : Machines.Rfc.Runs (fun x => x = qOrig) (_root_.Link.Calls.Step c) es q)
    (hsil0 : ArpSilentAt c sOrig.now es)
    (hnd0 : ArpPreservesNdAt c sOrig.now qOrig q)
    (hsub0 : q.arp.table.Sublist qOrig.arp.table)
    (hasked0 : q.arp.asked = qOrig.arp.asked)
    (hov4 : ∀ u ∈ q.nd.owedUp.drop qOrig.nd.owedUp.length, ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4)
    (hreq0 : ArpRequestsRecorded sOrig qOrig → ArpRequestsRecorded s q)
    (hcases0 : 0 < s.owed_up_len.val ∨ s = sOrig) :
    ∃ s', Resolve4SpecPost c sOrig qOrig addr s' es q := by
  have hs_now : s.now = sOrig.now := by rw [hframe0]
  have hs_bcast : s.ipv4_broadcasts = sOrig.ipv4_broadcasts := by rw [hframe0]
  have hs_blen : s.broadcasts_len = sOrig.broadcasts_len := by rw [hframe0]
  have ofRun := fun s' (r : Resolve4Run lm.mem sOrig sOrig.now addr s') =>
    (resolve4_effect lm.mem sOrig sOrig.now addr s').mpr r
  obtain ⟨group, groupReadS, groupOf⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl addr)
  have groupEq : group = false := by
    obtain ⟨g0, g0Read, g0Of⟩ :=
      LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec lm.mem sOrig sOrig.ipv4_broadcasts.to_slice rfl addr)
    have hg0 : g0 = false := Result.ok_injective (g0Read.symm.trans groupRead)
    subst hg0
    cases group with
    | false => rfl
    | true =>
      have h1 := groupOf.mp rfl
      rw [hs_bcast, hs_blen] at h1
      exact Bool.noConfusion (g0Of.mpr h1)
  subst groupEq
  have mkFrame : ∀ {s' : lm.State},
      (s' = { s with
        neighbours := s'.neighbours, neighbours_used := s'.neighbours_used,
        neighbour_hint := s'.neighbour_hint, arp_due := s'.arp_due }) →
      (s' = { sOrig with
        neighbours := s'.neighbours, neighbours_used := s'.neighbours_used,
        neighbour_hint := s'.neighbour_hint, owed_up := s'.owed_up, owed_up_len := s'.owed_up_len,
        arp_due := s'.arp_due }) := by
    intro s' hf
    calc s' = { s with
          neighbours := s'.neighbours, neighbours_used := s'.neighbours_used,
          neighbour_hint := s'.neighbour_hint, arp_due := s'.arp_due } := hf
      _ = _ := by rw [hf, hframe0]
  clear hframe0
  obtain ⟨failed, failedRead, assessment⟩ := failed4_read_at s s.now addr
  cases failed with
  | true =>
    exact ⟨s, { run := ofRun s (.failed groupRead (.cooling (hs_now ▸ failedRead)) due),
                frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                requests_recorded := hreq0,
                scheduled := fun _ _ fresh _ => hcases0.imp id fun hs => by
                  subst hs; exact Bool.noConfusion (Result.ok_injective (failedRead.symm.trans fresh)) }⟩
  | false =>
  obtain ⟨owes, owesRead, owed⟩ := LinkLayerOwesFailure.owes_failure4 inv addr
  cases owes with
  | true =>
    exact ⟨s, { run := ofRun s (.failed groupRead (.owed (hs_now ▸ failedRead) owesRead) due),
                frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                requests_recorded := hreq0,
                scheduled := fun _ _ _ _ => .inl (LinkLayerOwesFailure.owes_failure_waits owesRead) }⟩
  | false =>
  have told : ∀ silent, _root_.Link.Calls.Up.unreachable (bytes4 addr) silent ∉ q.nd.owedUp :=
    fun silent here => Bool.false_ne_true (owed.mpr ⟨silent, here⟩)
  have notGroup : ¬ (addr.val / 2 ^ 28 = 14 ∨ addr = core.num.U32.MAX ∨
      (addr &&& 3#u32) = 3#u32 ∧ addr ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val) :=
    fun group => Bool.noConfusion (groupOf.mpr (by simpa only [Array.val_to_slice] using group))
  have cooldownOver : ∀ expiry, (bytes4 addr, expiry) ∈ q.failed4 → expiry ≤ s.now.val := by
    intro expiry found
    by_contra h
    have active : s.now.val < expiry := by omega
    obtain ⟨row, member, same, date⟩ := (inv.nb_arp_cooldown addr expiry active).mp found
    have contradiction := assessment.mpr ⟨row, member, same, by rwa [date]⟩
    cases contradiction
  have hne_max : addr ≠ core.num.U32.MAX := fun h => notGroup (Or.inr (Or.inl h))
  have hne_14 : addr.val / 2 ^ 28 ≠ 14 := fun h => notGroup (Or.inl h)
  by_cases h0 : s.addresses_len = 0#usize
  · refine ⟨s, { run := ofRun s (.unaddressed groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 due),
                 frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                 nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                 requests_recorded := hreq0,
                 scheduled := fun hpos _ _ _ => hcases0.imp id fun hs => by
                   subst hs; rw [h0] at hpos; simp at hpos }⟩
  · have hpos : s.addresses_len.val > 0 := by
      have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨idx, place_of_spec_post⟩ := place_of_spec s addr inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid
    have hidx := place_of_spec_post.run
    have hidx_le := place_of_spec_post.idx_le
    have hidx_ok := place_of_spec_post.found
    have hidx_prev := place_of_spec_post.none_before
    by_cases hlt8 : idx < s.neighbours.to_slice.len
    · have hidx_ne : idx ≠ s.neighbours.to_slice.len := by
        intro eq
        rw [eq] at hlt8
        exact (lt_irrefl _) hlt8
      have hidx_lt : idx.val < s.neighbours.val.length := by scalar_tac
      obtain ⟨n, hn_get, hne, haddr⟩ := hidx_ok hidx_lt
      by_cases hheld : n.kept = .Resolved ∧ s.now.val < n.until.val
      · exact ⟨s, { run := ofRun s (.held groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx hidx_ne
                      (by rw [← hs_now, held_eq_spec, hn_get]; simp [hheld]) due),
                    frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                    nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                    requests_recorded := hreq0,
                    scheduled := fun _ _ _ hnot => hcases0.imp id fun hs => by
                      subst hs; exact absurd hheld (hnot n (List.mem_of_getElem? hn_get) haddr) }⟩
      · have heldFalse : fictionet_layer_link.Link.held lm.mem s idx sOrig.now = ok false := by
          rw [← hs_now, held_eq_spec, hn_get]; simp [hheld]
        obtain ⟨before, beforeRead, beforeVal⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.neighbours.to_slice idx
            (by simp [Slice.length]; exact hidx_lt))
        have beforeEq : before = n := by
          simp only [nb_slice_val] at beforeVal
          rw [List.getElem?_eq_getElem hidx_lt] at hn_get
          exact beforeVal.trans (Option.some.inj hn_get)
        obtain ⟨creditGranted, credit⟩ : ∃ granted,
            fictionet_layer_link.Link.has_resolution_credit lm.mem s false = ok granted :=
          ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le inv.notice_places.room⟩
        by_cases blocked : ¬ isPending n.kept ∧
            fictionet_layer_link.Link.has_resolution_credit lm.mem s false = ok false
        · obtain ⟨notPending, noCredit⟩ := blocked
          have work := denied_resolution_has_upward_work (ipv6 := false) inv.owed_up_len_le inv.notice_places.room
            (.inl ⟨n, List.mem_of_getElem? hn_get, Bool.eq_false_iff.mpr notPending⟩) noCredit
          have settled : pendingAt idx s.neighbours.to_slice.len before = false := by
            rw [beforeEq]; unfold pendingAt; rw [ite_eq_right hidx_ne]
            exact Bool.eq_false_iff.mpr notPending
          exact ⟨s, { run := ofRun s (.taken groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx
                        (.own hidx_ne heldFalse) (.noCredit (mem_nb_ref s.neighbours) beforeRead settled noCredit) due),
                      frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                      nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                      requests_recorded := hreq0, scheduled := fun _ _ _ _ => Or.inl work }⟩
        obtain ⟨used1, hused1, hused1_val⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        have h1v : (1#usize : Usize).val = 1 := rfl
        have hu1_eq : used1.val = idx.val + 1 := by omega
        have hgu_le : (grownUsed s.neighbours_used used1).val ≤ s.neighbours.val.length := by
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
        let mid0 : lm.State := { s with neighbours_used := grownUsed s.neighbours_used used1 }
        let mid1 : lm.State := { mid0 with neighbour_hint := forgottenHint s.neighbour_hint idx }
        have hforget : Link.forget_neighbour_hint lm.mem mid0 idx = ok mid1 :=
          forget_neighbour_hint_eq lm.mem mid0 idx
        obtain ⟨⟨n1, back_nb⟩, hmut, hn1v, hback_nb⟩ := LinkStationSend.ok_of_spec
          (Slice.index_mut_usize_spec s.neighbours.to_slice idx (by simp [Slice.length]; exact hidx_lt))
        have hn1_eq : n1 = n := by
          simp only [nb_slice_val] at hn1v
          rw [List.getElem?_eq_getElem hidx_lt] at hn_get
          exact hn1v.trans (Option.some.inj hn_get)
        subst hn1_eq
        let n_new : Neighbour := { roundRow (isPending n1.kept) n1 with want := .Yes, origin := .Ours }
        have newAddress : n_new.address = n1.address := roundRow_address _ _
        have newAsked : n_new.asked = n1.asked := roundRow_asked _ _
        have newPending : isPending n_new.kept := roundRow_pending n1
        let s1 : lm.State := { mid1 with neighbours := s.neighbours.back (back_nb n_new) }
        have hs1_nb : s1.neighbours.val = s.neighbours.val.set idx.val n_new :=
          (nb_index_mut_bounds s.neighbours idx n1 back_nb hmut).2.2 n_new
        obtain ⟨rdy, hrdy, hrdyv⟩ := ready_at_spec s1 idx (by rw [hs1_nb, List.length_set]; exact hidx_lt)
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
          rw [hs1_nb, List.getElem?_set_self hidx_lt]
        have hinv' : StateInv c s' q :=
          (LinkStateFrame.inv_frame inv [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] []
            (by frame_same [hs'_f0, hs'_nb])
            (by frame_same)
            (by
              state_frame_rest
              case noticePlaces =>
                exact inv.notice_places.same (tablePlaces_eq.mpr ⟨by rw [hs'_nb, List.length_set], by rw [hs'_f0], by rw [hs'_f0]⟩) (by rw [hs'_f0])
              case nbNodup =>
                exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                    rw [hs'_nb, List.length_set] at hi hj
                    rw [hs'_nb] at hm1 hm2
                    have hg : ∀ k (hk : k < s.neighbours.val.length) m, (s.neighbours.val.set idx.val n_new)[k]? = some m →
                        ∃ m0, s.neighbours.val[k]? = some m0 ∧ (m.kept ≠ .Empty → m0.kept ≠ .Empty) ∧ m.address = m0.address := by
                      intro k hk m hm
                      by_cases hki : k = idx.val
                      · subst hki; rw [List.getElem?_set_self hk] at hm; cases hm
                        exact ⟨n1, hn_get, fun _ => hne, newAddress⟩
                      · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, id, rfl⟩
                    obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                    obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                    rw [ha1, ha2]
                    exact inv.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 hne1) (hk2 hne2)
              case nbUnfailed =>
                intro m member used
                rw [hs'_nb] at member
                rw [show s'.now = s.now by rw [hs'_f]]
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_unfailed m old used
                · rw [newAddress]
                  exact inv.nb_unfailed n1 (List.mem_of_getElem? hn_get) hne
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
              case nbEmptyCleared =>
                exact fun m hm he => by
                    rw [hs'_nb] at hm
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                    by_cases hji : j = idx.val
                    · subst hji; rw [List.getElem_set_self] at he; exact absurd newPending (by rw [he]; decide)
                    · rw [List.getElem_set_ne (Ne.symm hji)] at he ⊢
                      exact inv.nb_empty_cleared _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he
              case arpDueBound =>
                exact fun hp m hm hmk hmw => by
                    rw [hdue_eq]; rw [hs'_nb] at hm
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                    by_cases hji : j = idx.val
                    · subst hji; rw [List.getElem_set_self]
                      refine (Nat.min_le_left _ _).trans (activeAt_mono ?_)
                      rw [hrdy_eq]; exact whenReady_le_arpRetryAt _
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
              case nbTold =>
                rw [hs'_nb]
                exact inv.nb_told.set fun _ => by rw [newAddress, haddr]; exact told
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
              case nbArpCounted =>
                rw [hs'_nb]
                exact inv.nb_arp_counted.set hn_get fun open_ => by simp [n_new, roundRow, open_]
              case nbHoldEnds =>
                rw [show s'.now = s.now by rw [hs'_f], show s'.unreachable_ms = s.unreachable_ms by rw [hs'_f], hs'_nb]
                refine HoldEnds.set inv.nb_hold_ends hn_get (roundRow_failed _ _) fun _ counted => ?_
                by_cases original : isPending n1.kept
                · exact ⟨original, by simp [n_new, roundRow, original], by simp [n_new, roundRow, original]⟩
                · simp [n_new, roundRow, original] at counted
              case nbArpWaiting =>
                exact fun row member unresolved => by
                    rw [hs'_nb] at member
                    have clock : s'.now = s.now := by rw [hs'_f]
                    have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                    rw [clock, keep]
                    rcases List.mem_or_eq_of_mem_set member with old | rfl
                    · exact inv.nb_arp_waiting row old unresolved
                    · intro counted
                      have original : isPending n1.kept := by
                        by_contra wasNot
                        have zero : n_new.sent.val = 0 := by simp [n_new, roundRow, wasNot]
                        omega
                      have positive : 0 < n1.sent.val := by simpa [n_new, roundRow, original] using counted
                      rw [newAddress]
                      exact inv.nb_arp_waiting n1 (List.mem_of_getElem? hn_get) original positive
              case nbArpCooldown =>
                intro address expiry live
                have clock : s'.now = s.now := by rw [hs'_f]
                rw [clock] at live
                rw [hs'_nb]
                exact inv.arp_cooldown_set (replacement := n_new) hn_get (roundRow_failed _ _) address expiry live
              case nbUsedBound =>
                have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                rw [hu_eq, hs'_nb, List.length_set]
                refine ⟨hgu_le, fun j hj_ge hj8 m hm => ?_⟩
                rw [List.getElem?_set_ne (by omega)] at hm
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
        have keepRequests (old : ArpRequestsRecorded sOrig qOrig) : ArpRequestsRecorded s' q :=
          (hreq0 old).write hs'_nb fun at_ named => by
            rw [newAddress]
            exact hreq0 old n1 (List.mem_of_getElem? hn_get) at_ (newAsked ▸ named)
        refine ⟨s', { run := ?_, frame := mkFrame hs'_f0, runs := hruns0, silent := hsil0, inv := hinv',
                      nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                      requests_recorded := keepRequests,
                      scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, newPending, rfl⟩⟩ }⟩
        · have beforeRead' : Slice.index_usize s.neighbours.to_slice idx = ok n1 := by
            rw [beforeRead, beforeEq]
          have row : lookupRow idx s.neighbours.to_slice.len (pendingAt idx s.neighbours.to_slice.len n1) addr n1 = n_new := by
            unfold lookupRow startRow pendingAt
            rw [ite_eq_right hidx_ne, ite_eq_right hidx_ne]
          have creditP : Resolve4Credit lm.mem s (pendingAt idx s.neighbours.to_slice.len n1) := by
            cases hk : n1.kept with
            | Wanted | Unresolved =>
              have pend : pendingAt idx s.neighbours.to_slice.len n1 = true := by
                simp [pendingAt, hidx_ne, hk]
              rw [pend]; exact .pending
            | Empty | Resolved =>
              have pend : pendingAt idx s.neighbours.to_slice.len n1 = false := by
                simp [pendingAt, hidx_ne, hk]
              have granted : fictionet_layer_link.Link.has_resolution_credit lm.mem s false = ok true := by
                cases creditGranted with
                | true => exact credit
                | false => exact False.elim (blocked ⟨by rw [hk]; decide, credit⟩)
              rw [pend]; exact .credit granted
          exact ofRun s' (.taken groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx (.own hidx_ne heldFalse)
            (.write (mem_nb_ref s.neighbours) beforeRead' creditP hused1 hforget
              (by rw [mem_nb_mut]) hmut
              (by rw [row]; exact hrdy) (by rw [row]; exact hask)) due)
        rw [hs'_nb]
        have hmem' : (s.neighbours.val.set idx.val n_new)[idx.val]'(by rw [List.length_set]; exact hidx_lt) ∈ _ := List.getElem_mem _
        rwa [List.getElem_set_self] at hmem'
    · have hidx8 : idx.val = s.neighbours.val.length := by
        have : ¬ (idx.val < s.neighbours.val.length) := fun hc => hlt8 (by scalar_tac)
        omega
      have hidx_eq : idx = s.neighbours.to_slice.len := UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact hidx8)
      obtain ⟨fp, place_post⟩ := place_for_spec s s.now .Ours
      have hfp := place_post.run
      by_cases hfp8 : fp = s.neighbours.to_slice.len
      · obtain ⟨freed, hfreed, -, free⟩ := freed_at_spec s
        have freeFrom := free.resolve_left fun none_ =>
          inv.notice_places.room.neighbour.ne' (List.length_eq_zero_iff.mpr none_.1)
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
        have capacity := place_post.none (by rw [hfp8, nb_slice_len])
        have unchangedRows : s'.neighbours = s.neighbours := by rw [hs'_f]
        have unchangedClock : s'.now = s.now := by rw [hs'_f]
        refine ⟨s', { run := ofRun s' (.full groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx hidx_eq
                        (by rw [hs_now, hfp8] at hfp; exact hfp) hfreed hdue0 hask due),
                      frame := mkFrame (by rw [hs'_f]), runs := hruns0, silent := hsil0,
                      inv := hinv', nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0,
                      owed_up_v4 := hov4,
                      requests_recorded := fun old => (hreq0 old).same (congrArg (·.val) unchangedRows),
                      scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, ?_, ?_⟩ }⟩
        · rw [hs'_f]
          exact hpos
        · by_cases pending : ∃ row ∈ s.neighbours.val, isPending row.kept ∧ row.want = .Yes
          · left
            rw [unchangedRows]; exact pending
          · right
            have stillFull : fictionet_layer_link.Link.free_place lm.mem s' s'.now = ok s'.neighbours.to_slice.len := by
              obtain ⟨index, free_place_spec_post⟩ := free_place_spec s' s'.now
              have read := free_place_spec_post.run
              have bound := free_place_spec_post.le
              have reusable := free_place_spec_post.found
              have atEnd : index.val = s.neighbours.val.length := by
                rw [unchangedRows] at bound reusable
                by_contra smaller
                obtain ⟨row, found, free⟩ := reusable (by omega)
                have member := List.mem_of_getElem? found
                rw [unchangedClock] at free
                exact (capacity row member).1 free
              have exactIndex : index = s'.neighbours.to_slice.len :=
                UScalar.eq_of_val_eq (by rw [nb_slice_len, unchangedRows]; exact atEnd)
              rwa [exactIndex] at read
            refine ⟨fun m hm => ?_, stillFull, ?_⟩
            · rw [unchangedRows] at hm
              rw [← hs_now]
              exact (capacity m hm).1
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
            obtain ⟨notReusable, peerKeeps, oursKeep⟩ := capacity row member
            have future : s.now.val < freed.val := by
              rw [freeAt, arpFreeAt, ite_eq_right notWaiting]
              have resolved : row.kept = .Resolved := by
                cases kept : row.kept with
                | Empty => exact absurd (.inl kept) notReusable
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
      · have hfp_lt : fp.val < s.neighbours.val.length := by
          have : fp.val ≠ s.neighbours.val.length := fun e => hfp8 (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact e))
          have := place_post.le
          omega
        obtain ⟨old, hold_get, hold_free⟩ := place_post.found hfp_lt
        have notWaiting : ¬ isPending old.kept := by
          rcases hold_free with reusable | gives | ⟨-, gives⟩
          · rw [reusable.not_pending]; decide
          · rw [(givesWay_true gives).resolved]; intro same; cases same
          · rw [(givesWay_true gives).resolved]; intro same; cases same
        have spacedOld : old.kept ≠ .Empty →
            (match old.asked with | .Never => True | .At t => t.val + 1000 ≤ s.now.val) := by
          intro kept
          rcases hold_free with (empty | ⟨-, -, spaced⟩) | gives | ⟨-, gives⟩
          · exact absurd empty kept
          · cases asked : old.asked with
            | Never => trivial
            | At t => simpa [asked, LinkEffect.retry_ms_eq] using spaced
          · exact (spacedNow_iff _ _).mp (givesWay_true gives).spaced
          · exact (spacedNow_iff _ _).mp (givesWay_true gives).spaced
        obtain ⟨before, beforeRead, _⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.neighbours.to_slice fp
            (by simp [Slice.length]; exact hfp_lt))
        have notPendingAt : pendingAt idx s.neighbours.to_slice.len before = false := by
          unfold pendingAt; rw [ite_eq_left hidx_eq]
        obtain ⟨granted, credit⟩ : ∃ granted,
            fictionet_layer_link.Link.has_resolution_credit lm.mem s false = ok granted :=
          ⟨_, has_resolution_credit_spec s false inv.owed_up_len_le inv.notice_places.room⟩
        cases granted
        case false =>
          have work := LinkLayerArp.refused_lookup_owes inv.owed_up_len_le inv.notice_places.room (.fresh hidx_eq hfp hfp8)
            (mem_nb_ref s.neighbours) beforeRead notPendingAt credit
          exact ⟨s, { run := ofRun s (.taken groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx
                        (.fresh hidx_eq (hs_now ▸ hfp) hfp8) (.noCredit (mem_nb_ref s.neighbours) beforeRead notPendingAt credit) due),
                      frame := mkFrame rfl, runs := hruns0, silent := hsil0, inv := inv,
                      nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                      requests_recorded := hreq0, scheduled := fun _ _ _ _ => Or.inl work }⟩
        obtain ⟨used1, hused1, hused1_val⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := fp) (y := 1#usize) (by scalar_tac))
        have h1v : (1#usize : Usize).val = 1 := rfl
        have hu1_eq : used1.val = fp.val + 1 := by omega
        have hgu_le : (grownUsed s.neighbours_used used1).val ≤ s.neighbours.val.length := by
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
        let mid0 : lm.State := { s with neighbours_used := grownUsed s.neighbours_used used1 }
        let mid1 : lm.State := { mid0 with neighbour_hint := forgottenHint s.neighbour_hint fp }
        have hforget : Link.forget_neighbour_hint lm.mem mid0 fp = ok mid1 :=
          forget_neighbour_hint_eq lm.mem mid0 fp
        let fresh : Neighbour := { emptiedRow old with address := addr }
        obtain ⟨⟨oldRow, back_nb⟩, hmut, oldRowVal, hback_nb⟩ := LinkStationSend.ok_of_spec
          (Slice.index_mut_usize_spec s.neighbours.to_slice fp
            (by simp [Slice.length]; exact hfp_lt))
        have oldRowIs : oldRow = old := by
          simp only [nb_slice_val] at oldRowVal
          rw [List.getElem?_eq_getElem hfp_lt] at hold_get
          exact oldRowVal.trans (Option.some.inj hold_get)
        rw [oldRowIs] at hmut
        let n_new : Neighbour :=
          { fresh with kept := .Wanted, «until» := 0#u64, sent := 0#u8, want := .Yes, origin := .Ours }
        let s1 : lm.State := { mid1 with neighbours := s.neighbours.back (back_nb n_new) }
        have hs1_nb : s1.neighbours.val = s.neighbours.val.set fp.val n_new :=
          (nb_index_mut_bounds s.neighbours fp old back_nb hmut).2.2 n_new
        obtain ⟨rdy, hrdy, hrdyv⟩ := ready_at_spec s1 fp (by rw [hs1_nb, List.length_set]; exact hfp_lt)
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
          rw [hs1_nb, List.getElem?_set_self hfp_lt]
        have hall_ne : ∀ m ∈ s.neighbours.val, m.kept ≠ .Empty → m.address ≠ addr := by
          intro m hm hmk
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
          have hj8 : j < s.neighbours.val.length := hj
          exact hidx_prev j (by omega) _ (List.getElem?_eq_getElem hj) hmk
        have hinv' : StateInv c s' q :=
          (LinkStateFrame.inv_frame inv [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] []
            (by frame_same [hs'_f0, hs'_nb])
            (by frame_same)
            (by
              state_frame_rest
              case noticePlaces =>
                exact inv.notice_places.same (tablePlaces_eq.mpr ⟨by rw [hs'_nb, List.length_set], by rw [hs'_f0], by rw [hs'_f0]⟩) (by rw [hs'_f0])
              case nbNodup =>
                exact fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                    rw [hs'_nb, List.length_set] at hi hj
                    rw [hs'_nb] at hm1 hm2
                    by_cases hi_eq : i = fp.val
                    · subst hi_eq
                      rw [List.getElem?_set_self hfp_lt] at hm1; cases hm1
                      rw [List.getElem?_set_ne (Ne.symm (Ne.symm hij))] at hm2
                      exact (hall_ne m2 (List.mem_of_getElem? hm2) hne2).symm
                    · by_cases hj_eq : j = fp.val
                      · subst hj_eq
                        rw [List.getElem?_set_self hfp_lt] at hm2; cases hm2
                        rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                        exact hall_ne m1 (List.mem_of_getElem? hm1) hne1
                      · rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                        rw [List.getElem?_set_ne (Ne.symm hj_eq)] at hm2
                        exact inv.nb_nodup i j hi hj hij m1 m2 hm1 hm2 hne1 hne2
              case nbUnfailed =>
                intro m member used
                rw [hs'_nb] at member
                rw [show s'.now = s.now by rw [hs'_f]]
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact inv.nb_unfailed m old used
                · exact cooldownOver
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
                    · subst hji; rw [List.getElem_set_self] at hma; simp [n_new, fresh, emptiedRow] at hma
                    · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                      exact inv.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
              case nbEmptyCleared =>
                exact fun m hm he => by
                    rw [hs'_nb] at hm
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                    by_cases hji : j = fp.val
                    · subst hji; rw [List.getElem_set_self] at he; cases he
                    · rw [List.getElem_set_ne (Ne.symm hji)] at he ⊢
                      exact inv.nb_empty_cleared _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he
              case arpDueBound =>
                exact fun hp m hm hmk hmw => by
                    rw [hdue_eq]; rw [hs'_nb] at hm
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                    by_cases hji : j = fp.val
                    · subst hji; rw [List.getElem_set_self]
                      refine (Nat.min_le_left _ _).trans (activeAt_mono ?_)
                      rw [hrdy_eq]; exact whenReady_le_arpRetryAt _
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
              case nbTold =>
                rw [hs'_nb]
                exact inv.nb_told.set fun _ => told
              case nbArpAttempts =>
                exact fun row member unresolved => by
                    rw [hs'_nb] at member
                    rcases List.mem_or_eq_of_mem_set member with old | rfl
                    · exact inv.nb_arp_attempts row old unresolved
                    · have zero : n_new.sent.val = 0 := by simp [n_new]
                      omega
              case nbArpCounted =>
                rw [hs'_nb]
                exact inv.nb_arp_counted.set hold_get fun open_ => absurd (by rw [open_]; rfl) notWaiting
              case nbHoldEnds =>
                rw [show s'.now = s.now by rw [hs'_f], show s'.unreachable_ms = s.unreachable_ms by rw [hs'_f], hs'_nb]
                exact HoldEnds.set inv.nb_hold_ends hold_get rfl fun _ counted => by simp [n_new] at counted
              case nbArpWaiting =>
                exact fun row member unresolved => by
                    rw [hs'_nb] at member
                    have clock : s'.now = s.now := by rw [hs'_f]
                    have keep : s'.keep_ms = s.keep_ms := by rw [hs'_f]
                    rw [clock, keep]
                    rcases List.mem_or_eq_of_mem_set member with old | rfl
                    · exact inv.nb_arp_waiting row old unresolved
                    · have zero : n_new.sent.val = 0 := by simp [n_new]
                      omega
              case nbArpCooldown =>
                intro address expiry live
                have clock : s'.now = s.now := by rw [hs'_f]
                rw [clock] at live
                rw [hs'_nb]
                exact inv.arp_cooldown_set (replacement := n_new) hold_get rfl address expiry live
              case nbUsedBound =>
                have hu_eq : s'.neighbours_used = grownUsed s.neighbours_used used1 := by rw [hs'_f]
                rw [hu_eq, hs'_nb, List.length_set]
                refine ⟨hgu_le, fun j hj_ge hj8 m hm => ?_⟩
                rw [List.getElem?_set_ne (by omega)] at hm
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
        have keepRequests (old : ArpRequestsRecorded sOrig qOrig) : ArpRequestsRecorded s' q :=
          (hreq0 old).write hs'_nb fun _ named => by
            cases (named : When.Never = _)
        refine ⟨s', { run := ?_, frame := mkFrame hs'_f0, runs := hruns0, silent := hsil0, inv := hinv',
                      nd_stable := hnd0, table_sublist := hsub0, asked_eq := hasked0, owed_up_v4 := hov4,
                      requests_recorded := keepRequests,
                      scheduled := fun _ _ _ _ => Or.inr ⟨hdue_lt, by rw [hs'_f]; exact hpos, Or.inl ⟨n_new, ?_, rfl, rfl⟩⟩ }⟩
        · have row : lookupRow idx s.neighbours.to_slice.len (pendingAt idx s.neighbours.to_slice.len before) addr old = n_new := by
            rw [notPendingAt]; unfold lookupRow startRow; rw [ite_eq_left hidx_eq]; rfl
          exact ofRun s' (.taken groupRead ⟨hs_now ▸ failedRead, owesRead⟩ h0 (neighbours_len_eq s) hidx
            (.fresh hidx_eq (hs_now ▸ hfp) hfp8)
            (.write (mem_nb_ref s.neighbours) beforeRead (by rw [notPendingAt]; exact .credit credit)
              hused1 hforget (by rw [mem_nb_mut]) hmut (by rw [row]; exact hrdy) (by rw [row]; exact hask)) due)
        rw [hs'_nb]
        have hmem' : (s.neighbours.val.set fp.val n_new)[fp.val]'(by rw [List.length_set]; exact hfp_lt) ∈ _ := List.getElem_mem _
        rwa [List.getElem_set_self] at hmem'

theorem resolve4_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U32) :
    ∃ s' es q', Resolve4SpecPost c s q addr s' es q' := by
  obtain ⟨group, groupRead, _⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.arp_group4_spec lm.mem s s.ipv4_broadcasts.to_slice rfl addr)
  cases group with
  | true =>
    exact ⟨s, [], q, { run := (resolve4_effect lm.mem s s.now addr s).mpr (.group groupRead),
                       frame := rfl, runs := .nil rfl, silent := by simp [ArpSilentAt], inv := inv,
                       nd_stable := fun _ _ => rfl, table_sublist := .refl _, asked_eq := rfl,
                       owed_up_v4 := by simp, requests_recorded := id,
                       scheduled := fun _ ordinary _ _ => Bool.noConfusion (Result.ok_injective (groupRead.symm.trans ordinary)) }⟩
  | false =>
    by_cases hge : s.now ≥ s.arp_due
    · obtain ⟨s0, failed, run, trace⟩ := fail_due_arp_read s s.now inv.owed_up_start_lt inv.owed_up_len_le
      obtain ⟨es0, q0, scan_post⟩ := arp_failure_scan_runs trace inv rfl
      have hov4 : ∀ u ∈ q0.nd.owedUp.drop q.nd.owedUp.length, ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
        intro u hu
        have hq_ou : q.nd.owedUp = (ringElems s.owed_up.val s.owed_up_start.val
            s.owed_up_len.val s.owed_up.val.length).map readOwedUp := inv.owed_up_eq
        rw [scan_post.inv.owed_up_eq, trace.ring_eq, List.map_append, hq_ou, List.drop_left] at hu
        obtain ⟨item, hmem_i, rfl⟩ := List.mem_map.mp hu
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hmem_i
        exact ⟨bytes4 a, _, rfl, by simp [bytes4]⟩
      have hreq0 : ArpRequestsRecorded s q → ArpRequestsRecorded s0 q0 := fun old => by
        have h1 := (fail_due_arp_keeps_record (q := q) run).2 old
        intro row member at_ asked
        rw [scan_post.asked_eq]
        exact h1 row member at_ asked
      have hcases0 : 0 < s0.owed_up_len.val ∨ s0 = s := by
        have hq := trace.len_eq
        cases failed with
        | nil => exact .inr trace.nil_eq
        | cons _ _ => exact .inl (by simp only [List.length_cons] at hq; omega)
      obtain ⟨s', post⟩ := resolve4_after_due_spec scan_post.inv addr groupRead (.fail hge run)
        scan_post.frame scan_post.runs scan_post.silent scan_post.nd_stable scan_post.table_sublist
        scan_post.asked_eq hov4 hreq0 hcases0
      exact ⟨s', es0, q0, post⟩
    · obtain ⟨s', post⟩ := resolve4_after_due_spec inv addr groupRead (.skip hge)
        rfl (.nil rfl) (by simp [ArpSilentAt]) (fun _ _ => rfl) (.refl _) rfl (by simp) id (.inr rfl)
      exact ⟨s', [], q, post⟩

end LinkLayerArp
