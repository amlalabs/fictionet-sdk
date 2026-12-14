import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `filterMap_set_duplicate`, `found_duplicate_stateInv`, `overdue_dest_irrel`, `overdue_of_act_quiet`, `overdue_append_fresh_sol`, `lift_runs_dest`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem filterMap_set_duplicate (l : List nd.Own) (idx : Nat) (o : nd.Own) (dad' : nd.Dad)
    (hget : l[idx]? = some o) (hnodup : (l.map nd.Own.address).Nodup) :
    ((l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none) =
    _root_.Link.Nd.Host.without
      (l.filterMap fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none)
      (ip6Of o.address) := by
  let fm : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  change (l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fm =
    _root_.Link.Nd.Host.without (l.filterMap fm) (ip6Of o.address)
  induction l generalizing idx with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.set_cons_zero, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have htl : (tl.filterMap fm).filter (fun y => y.address != ip6Of a.address) = tl.filterMap fm := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_filterMap] at hy
        obtain ⟨x, hx, hfx⟩ := hy
        have hne : x.address ≠ a.address := fun e => hnodup.1 (e ▸ List.mem_map_of_mem hx)
        have hne' : ip6Of x.address ≠ ip6Of a.address := fun e => hne (ip6Of_inj e)
        cases hxst : x.state <;> simp [fm, hxst] at hfx <;> cases hfx <;> simp [hne']
      cases host : a.state <;> simp [fm, host, htl]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hne : a.address ≠ o.address := by
        intro e
        have hmem : o ∈ tl := List.mem_of_getElem? hget
        exact hnodup.1 (e ▸ List.mem_map_of_mem hmem)
      have hne' : ip6Of a.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have hrec := ih k hget hnodup.2
      unfold _root_.Link.Nd.Host.without at hrec
      cases hast : a.state <;> simp [fm, hast, hne', hrec]

/-- Shared StateInv preservation when `found_duplicate` transitions a tentative
address `o` at `at'` to `Duplicate` under `Step.nd`. -/
theorem found_duplicate_stateInv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (o : nd.Own) (dad' : nd.Dad)
    (hat_lt : at'.val < s.nd.own_len.val)
    (ho : s.nd.own.val[at'.val]? = some o)
    (htent : o.state = .Tentative)
    (hs'_eq : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len })
    (hown_val : s'.nd.own.val = s.nd.own.val.set at'.val { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
    (hup_len' : s'.owed_up_len.val ≤ 32)
    (hup_ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
        [readOwedUp (OwedUp.Address (.Duplicate o.address false))])
    {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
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
    q.nd.Ends c (ip6Of o.address) .duplicate n' ∧
    n'.ipv6Disabled = false ∧
    q.nd.tentative (ip6Of o.address) = true ∧
    n'.tentative (ip6Of o.address) = false ∧
    n'.assigned (ip6Of o.address) = false ∧
    StateInv c s' q' := by
  intro n' q'
  have hlen := inv.own_len_le
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hat4 : at'.val < 4 := by omega
  have htake_set : s'.nd.own.val.take s'.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val
        { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX } := by
    have h1 : s'.nd.own_len = s.nd.own_len := by rw [hs'_eq]
    rw [h1, hown_val, List.take_set]
  have htake_get : (s.nd.own.val.take s.nd.own_len.val)[at'.val]? = some o := by
    rw [List.getElem?_take_of_lt hat_lt, ho]
  have hown_eq' : n'.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none := by
    rw [htake_set, filterMap_set_duplicate _ _ o dad' htake_get inv.own_nodup]
    exact congrArg (fun l => _root_.Link.Nd.Host.without l (ip6Of o.address)) inv.own_eq
  have hmap_addr : (s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address =
      (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address := by
    rw [htake_set]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      by_cases hi : i = at'.val
      · subst hi
        rw [List.getElem_set_self]
        have h2' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
          simp only [List.length_map] at h2; exact h2
        have hg := List.getElem?_eq_getElem h2'
        rw [htake_get] at hg; cases hg; rfl
      · rw [List.getElem_set_ne (Ne.symm hi)]
  have hnodup' : ((s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [hmap_addr]; exact inv.own_nodup
  have hends : q.nd.Ends c (ip6Of o.address) .duplicate n' := by
    refine ⟨_root_.Link.Nd.Host.without q.nd.own (ip6Of o.address),
      [.duplicate (ip6Of o.address).toList false], ⟨false, by simp, rfl, rfl⟩, ?_⟩
    simp [n', inv.ipv6_enabled]
  have ht_before : q.nd.tentative (ip6Of o.address) = true := by
    have h := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
    simp [_root_.Link.Calls.NdState.tentative, h.1]
  have hta_after : n'.tentative (ip6Of o.address) = false ∧ n'.assigned (ip6Of o.address) = false := by
    have hnotmem : ∀ x ∈ n'.own, x.address ≠ ip6Of o.address := by
      intro x hx
      simp only [n', _root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at hx
      exact hx.2
    refine ⟨?_, ?_⟩
    · unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
      have hfn : n'.own.findSome? (fun x => if x.address = ip6Of o.address then
          match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; simp [hnotmem x hx]
      exact congrArg Option.isSome hfn
    · unfold _root_.Link.Calls.NdState.assigned
      rw [List.any_eq_false]
      intro x hx; simp [hnotmem x hx]
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hm_or : (n'.missedDeadline || m) = m := by
    change (q.nd.missedDeadline || m) = m
    cases hq : q.nd.missedDeadline
    · simp
    · simp [hm_mono hq]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hnot_in_dups : q.dups.any (fun p => p.1 == ip6Of o.address) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    have hmem := (inv.dups_mem (ip6Of o.address)).mp ⟨p.2, heq ▸ hp⟩
    obtain ⟨o2, ho2m, ho2st, ho2a⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
    have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
    have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    have hij := own_nodup_unique inv.own_nodup hlen hj' hat_lt hg2 ho (ip6Of_inj ho2a)
    subst hij; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
  have hq'_dups : q'.dups = q.dups ++ [(ip6Of o.address, false)] := by
    simp [q', hnot_in_dups]
  have hinv_fields : LinkRecord.Keeps [.owedUp, .owedUpLen, .ndOwn, .ndGeneration] s s' := by
    frame_same [hs'_eq]
  refine ⟨hends, inv.ipv6_enabled, ht_before, hta_after.1, hta_after.2, ?_⟩
  refine
    (LinkStateFrame.inv_frame inv [.owedUp, .owedUpLen, .ndOwn, .ndGeneration] [.arpClock, .dups, .ndOwn, .ndOwedUp, .ndMissedDeadline]
      (by frame_same using hinv_fields)
      (by frame_same [hqat, hq'_dups])
      (by
        state_frame_rest
        case clockEq =>
          rw [hinv_fields.now]; simp only [q', hqat]; exact inv.clock_eq
        case owedNdRel =>
          obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dr, lv, hperm, ?_, ?_⟩
          · intro x hx
            left
            have := missed_of_dropped_mem inv hperm hdrop hm x hx
            simp [q', n', this]
          · rw [hinv_fields.address, hinv_fields.owed, hinv_fields.owed_start,
              hinv_fields.owed_len]
            refine hlive.imp fun out sol hrel => ?_
            have hne_tar : sol.target ≠ ip6Of o.address := by
              intro heq
              have ha : q.nd.assigned sol.target = true := hrel.target_assigned
              rw [heq] at ha
              have := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
              rw [this.2] at ha; cases ha
            have hanyc_eq : (q'.nd.own.any fun x => x.address == sol.target && x.anycast) =
                (q.nd.own.any fun x => x.address == sol.target && x.anycast) := by
              rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Nd.Host.without, List.any_eq_true,
                List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
              constructor
              · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
              · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
            have hass_eq : q'.nd.assigned sol.target = q.nd.assigned sol.target := by
              rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Calls.NdState.assigned,
                _root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
                beq_iff_eq, bne_iff_ne]
              constructor
              · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
              · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
            have hanyc_n : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := hanyc_eq
            have hrep_n : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
              simp only [ndNaReplyOf, hanyc_n]
            exact { hrel with
              received_le := by simpa [q', hqat, n'] using hrel.received_le
              header_source := by rw [hrep_n]; exact hrel.header_source
              destination_eq := by rw [hrep_n]; exact hrel.destination_eq
              option_eq := by rw [hrep_n]; exact hrel.option_eq
              reply_link_ok := by
                have hrl := hrel.reply_link_ok
                rw [hrep_n]; exact hrl
              anycast_at_ok := by rw [hanyc_n]; exact hrel.anycast_at_ok
              target_assigned := by
                have hass : q.nd.assigned sol.target = true := hrel.target_assigned
                change q'.nd.assigned sol.target = true
                rwa [hass_eq] }
        case owedUpLenLe =>
          exact hup_len'
        case owedUpEq =>
          rw [hup_ring, ← inv.owed_up_eq]
          simp [q', n', inv.maxOwedUp_eq, readOwedUp, readAddressReport, ip6Of_toList]
        case ownNonzero =>
          intro i hi o' ho'
          rw [hinv_fields.nd_own_len] at hi
          rw [hown_val] at ho'
          by_cases heq : i = at'.val
          · subst heq
            rw [List.getElem?_set_self (by omega)] at ho'; cases ho'
            exact inv.own_nonzero at'.val hat_lt o ho
          · rw [List.getElem?_set_ne (Ne.symm heq)] at ho'
            exact inv.own_nonzero i hi o' ho'
        case ownNodup =>
          exact hnodup'
        case ownEq =>
          exact hown_eq'
        case dupsMem =>
          intro a
          rw [hq'_dups]
          constructor
          · rintro ⟨d, hd⟩
            rcases List.mem_append.mp hd with h1 | h2
            · obtain ⟨o2, ho2m, ho2st, ho2a⟩ := (inv.dups_mem a).mp ⟨d, h1⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
              have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
              have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
                rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
              have hne : j ≠ at'.val := by
                intro e; subst e; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
              have hmem' : (s.nd.own.val.take s.nd.own_len.val)[j]'hj ∈ s'.nd.own.val.take s'.nd.own_len.val := by
                rw [htake_set]
                have hlt' : j < ((s.nd.own.val.take s.nd.own_len.val).set at'.val
                    { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).length := by simpa using hj
                have hge := List.getElem_set_ne (l := s.nd.own.val.take s.nd.own_len.val)
                  (i := at'.val) (j := j) (a := { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
                  (Ne.symm hne) hlt'
                rw [← hge]; exact List.getElem_mem hlt'
              exact ⟨_, hmem', ho2st, ho2a⟩
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2
              refine ⟨{ o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }, ?_, rfl, h2.1.symm⟩
              rw [htake_set]
              have hlt' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
                rw [List.length_take]; omega
              have hmem_s := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set at'.val
                { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
                (n := at'.val) (by simpa using hlt')
              simpa [List.getElem_set_self] using hmem_s
          · rintro ⟨o2, ho2m, ho2st, ho2a⟩
            rw [htake_set] at ho2m
            obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ho2m
            have hj_len : j < (s.nd.own.val.take s.nd.own_len.val).length := by simpa using hj
            by_cases hja : j = at'.val
            · subst hja
              rw [List.getElem_set_self] at hjeq
              subst hjeq
              exact ⟨false, List.mem_append_right _ (List.mem_singleton.mpr (Prod.ext ho2a.symm rfl))⟩
            · rw [List.getElem_set_ne (Ne.symm hja)] at hjeq
              subst hjeq
              obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨_, List.getElem_mem hj_len, ho2st, ho2a⟩
              exact ⟨d, List.mem_append_left _ hd⟩
        case dupsFalse =>
          intro p hp
          rw [hq'_dups] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact inv.dups_false p h1
          · simp only [List.mem_singleton] at h2; subst h2; rfl
        case ownDadInv =>
          intro i hi o' ho' htent'
          rw [hinv_fields.nd_own_len] at hi
          rw [hown_val] at ho'
          by_cases hia : i = at'.val
          · subst hia
            rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
          · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
            rw [hinv_fields.now,
              hinv_fields.nd_retrans_ms]
            exact inv.own_dad_inv i hi o' ho' htent'
        case ownRefusedInv =>
          intro i hi o' ho' htent'
          rw [hinv_fields.nd_own_len] at hi
          rw [hown_val] at ho'
          by_cases hia : i = at'.val
          · subst hia
            rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
          · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
            try rw [hinv_fields.now]
            exact inv.own_refused_inv i hi o' ho' htent'
        case ownNonceInv =>
          intro i hi o' ho' htent'
          rw [hinv_fields.nd_own_len] at hi
          rw [hown_val] at ho'
          by_cases hia : i = at'.val
          · subst hia
            rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
          · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
            exact inv.own_nonce_inv i hi o' ho' htent'
        case dueBoundFld =>
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hinv_fields.due,
              hinv_fields.nd_solicit_at]
            exact inv.due_bound.1
          · intro i hi o' ho' htent'
            rw [hinv_fields.nd_own_len] at hi
            rw [hinv_fields.due]
            rw [hown_val] at ho'
            by_cases hia : i = at'.val
            · subst hia; rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
            · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
              exact inv.due_bound.2.1 i hi o' ho' htent'
          · rw [hinv_fields.due,
              hinv_fields.nd_cache,
              hinv_fields.nd_retrans_ms]
            exact inv.due_bound.2.2.1
          · rw [hinv_fields.due,
              hinv_fields.nd_routers]
            exact inv.due_bound.2.2.2))

/-! ### Step-lifting helpers for `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa` -/

theorem overdue_dest_irrel (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (d : _root_.Link.Nd.Host.DestinationCache) :
    ({ n with dest := d } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t := by
  rfl

/-- Actions that owe no solicitation and report no unreachable neighbour
(at most removing the router `a`) create no overdue timer. -/
theorem overdue_of_act_quiet {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {acts : List _root_.Link.Nd.Host.Action} {cap : Option Nat} {t : Nat}
    (hf : acts.filter (fun x => x == .multicastNs || x == .unicastNs) = [])
    (hu : _root_.Link.Nd.Host.Action.addressUnreachable ∉ acts)
    (h : (n.act a acts cap).Overdue c t) : n.Overdue c t := by
  have hcu : acts.contains .addressUnreachable = false := by simpa using hu
  obtain ⟨hen, hb⟩ := h
  refine ⟨hen, ?_⟩
  rcases _root_.Link.Calls.or5_last hb with ⟨b, d, hb', hlt⟩ | h1 | ⟨x, en, hc, hcase⟩ | ⟨x, act, hm, hlt⟩ |
      ⟨s, hs, hany, hr, hlt⟩
  · right; right; right; right
    refine ⟨b, d, ?_, hlt⟩
    simp only [_root_.Link.Calls.NdState.act] at hb'
    split at hb'
    · by_cases hba : b = a
      · subst hba; simp at hb'
      · simpa [hba] using hb'
    · exact hb'
  · exact Or.inl h1
  · right; left
    refine ⟨x, en, hc, ?_⟩
    simpa [_root_.Link.Calls.NdState.act, hf] using hcase
  · right; right; left
    exact ⟨x, act, by simpa [_root_.Link.Calls.NdState.act, hf] using hm, hlt⟩
  · right; right; right; left
    exact ⟨s, by simpa [_root_.Link.Calls.NdState.act, hu] using hs, hany, hr, hlt⟩

theorem overdue_append_fresh_sol (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t) :
    ({ n with owedNa := n.owedNa ++ [sol] } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  constructor
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · rcases List.mem_append.mp hx with hm | hm
      · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hm, hanyc, hres, hexp⟩)))⟩
      · simp only [List.mem_singleton] at hm; subst hm
        rw [hrec] at hexp; unfold _root_.Link.Nd.Host.maxAnycastDelayTime at hexp; omega
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, hanyc, hres, hexp⟩)))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Lift a run of `evict` / `nsUnsendable` / `retargetNa` steps across a `dest` replacement. -/
theorem lift_runs_dest {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (d : _root_.Link.Nd.Host.DestinationCache)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ cl a, e = .evict t cl a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨ (∃ sol mac, e = .retargetNa sol mac)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with dest := d } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with dest := d } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨sol, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, not_router := hstep.not_router, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer => obtain ⟨en, h1, h2, h3, h4, hq'⟩ := hb; exact ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
      | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨en, h1, h2, h3, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨en, h1, h2, h3, by subst hq'; rfl⟩
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post, { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split, specified := hstep.specified, resolved := hstep.resolved, next := by have hq' := hstep.next; subst hq'; rfl }⟩

/-- Lift a run of `evict` / `nsUnsendable` / `retargetNa`
steps at time `t` across appending a freshly received `sol` (`sol.received = t`)
to `owedNa`. -/
theorem lift_runs_append_sol {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es,
      (∃ cl a, e = .evict t cl a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨
      (∃ s0 mac, e = .retargetNa s0 mac)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with owedNa := q₁.nd.owedNa ++ [sol] } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with owedNa := q₂.nd.owedNa ++ [sol] } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨s0, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, not_router := hstep.not_router, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer => obtain ⟨en, h1, h2, h3, h4, hq'⟩ := hb; exact ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
      | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨en, h1, h2, h3, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨en, h1, h2, h3, by subst hq'; rfl⟩
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      rename_i qm qn
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post ++ [sol], { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := by simp [hstep.owed_split, List.append_assoc], specified := hstep.specified, resolved := hstep.resolved, next := ?_ }⟩
      have hq' := hstep.next; subst hq'; simp [List.append_assoc]

/-- `Overdue` reads neither `failedUntil` nor `missedDeadline`. -/
theorem overdue_after_failed_cleared {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {f : _root_.Link.Nd.Ip6 → Option Nat} {m : Bool}
    (h : ({ n with failedUntil := f, missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := h

theorem overdue_after_collect {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {m : Bool}
    (h : ({ n.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          rw [List.mem_filter]; exact ⟨hm, by simp [hxa]⟩
        · intro hu; apply hnu
          rw [List.mem_filter]; exact ⟨hu, by simp [hxa]⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    have hne : x ≠ a := by
      intro hxa; subst hxa
      simp at hmem
    simp only [hne, false_and, ↓reduceIte] at hto
    exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, ?_, hexp⟩)))⟩
    rcases hres with hunsp | hca
    · exact Or.inl hunsp
    · right
      by_cases hxa : s0.ip.src = a
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hca
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hca
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

theorem overdue_after_nsUnsendable {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action} {m : Bool}
    (h : ({ n with
        owedNs := n.owedNs.erase (a, act)
        sent := fun x => if x = a then n.sent x + 1 else n.sent x
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act', hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa
      rcases hbody with ⟨_, hto⟩ | ⟨_, _, _, hto⟩ <;> simp at hto <;> omega
    · simp only [hxa, ↓reduceIte] at hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          have hne_pair : (x, _root_.Link.Nd.Host.Action.multicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hm
        · intro hu; apply hnu
          have hne_pair : (x, _root_.Link.Nd.Host.Action.unicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hu
  · have hmem' : (x, act') ∈ n.owedNs := List.mem_of_mem_erase hmem
    by_cases hxa : x = a
    · subst hxa; simp at hto; omega
    · simp only [hxa, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act', hmem', hto⟩))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, hres, hexp⟩)))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- The 4th (anycast NA) disjunct of `Overdue`, which is independent of `vars`,
`routers`, `dest`, `ras`, `retransChangedAt`, and `owedUp`. -/
def OverdueAnycastNa (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧
  ∃ s0 ∈ n.owedNa, (n.own.any fun o => o.address == s0.target && o.anycast) = true ∧
    (_root_.Link.Nd.isUnspecified s0.ip.src = true ∨
      (n.cache s0.ip.src).any (·.reach != .incomplete) = true) ∧
    s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime < t ∧
    ¬ n.Moved t (s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime) (fun _ => True)

theorem overdue_of_anycastNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (h : OverdueAnycastNa n t) : n.Overdue c t :=
  ⟨h.1, Or.inr (Or.inr (Or.inr (Or.inl h.2)))⟩

theorem owedNs_reach_compat {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {x : _root_.Link.Nd.Ip6} {ex : _root_.Link.Nd.Host.Entry}
    (hcx : q.nd.cache x = some ex) :
    ((x, _root_.Link.Nd.Host.Action.multicastNs) ∈ q.nd.owedNs → ex.reach = .incomplete) ∧
    ((x, _root_.Link.Nd.Host.Action.unicastNs) ∈ q.nd.owedNs → ex.reach = .probe) := by
  have hfind : ∀ act, (x, act) ∈ q.nd.owedNs →
      ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ ip6Of nb.address = x ∧
        readSolicit nb.want_ns = some act := by
    intro act hmem
    have hm' := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      obtain ⟨a', ha', hx, rfl⟩ := hfm
      exact ⟨nb, hnb, hnz, hx, ha'⟩
  have hnb_eq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ip6Of nb.address = x →
      readEntry nb.entry = ex := by
    intro nb hnb hnz hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    have hi8 : i < 8 := by omega
    rw [inv.cache_eq x] at hcx
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = x)) with
    | none => rw [hf] at hcx; cases hcx
    | some nb0 =>
      rw [hf] at hcx; simp only [Option.bind_some] at hcx
      split at hcx
      · cases hcx
      simp only [Option.some.injEq] at hcx
      obtain ⟨hpred, j, hj, hj_eq, _⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hj8 : j < 8 := by omega
      have hij : i = j := by
        by_contra hne
        have h1 := inv.cache_nodup i j hi8 hj8 hne _ _
          (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hnz (hj_eq ▸ hpred.1)
        exact h1 (ip6Of_inj (hx.trans (hj_eq ▸ hpred.2).symm))
      subst hij; rw [← hj_eq] at hcx; exact hcx
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .multicastNs hm
    have hw : nb.want_ns = .Multicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hinc := hcf.multicast_incomplete hw
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hinc, readReach]
  · intro hu
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .unicastNs hu
    have hw : nb.want_ns = .Unicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hne_inc := hcf.unicast_resolved hw
    have hip := (hcf.want_ns_sent (by rw [hw]; intro h; cases h)).2
    have hpr : nb.entry.reach = .Probe := by rcases hip with h | h; exact absurd h hne_inc; exact h
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hpr, readReach]

theorem overdue_after_raLearn_or_na {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {t : Nat} {src : _root_.Link.Nd.Ip6} {slla : Option _root_.Link.Eth.Mac}
    (h : (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false).Overdue c t) :
    q.nd.Overdue c t ∨
    OverdueAnycastNa (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false) t := by
  let e' := _root_.Link.Nd.Host.raLearn slla (q.nd.cache src)
  have he'_reach : ∀ ex, e' = some ex →
      ex.reach = .stale ∨ (∃ ex0, q.nd.cache src = some ex0 ∧ ex0.reach = ex.reach) := by
    intro ex hex
    simp only [e', _root_.Link.Nd.Host.raLearn] at hex
    cases hc : q.nd.cache src with
    | none =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex
      | some m => simp at hex; subst hex; exact Or.inl rfl
    | some en =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex; subst hex; exact Or.inr ⟨en, rfl, rfl⟩
      | some m =>
        simp only at hex
        split at hex
        · cases hex; exact Or.inr ⟨en, rfl, rfl⟩
        · cases hex; exact Or.inl rfl
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | hna⟩
  · exact Or.inl ⟨hen, Or.inl h1⟩
  · left
    by_cases hxs : x = src
    · subst hxs
      simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, ↓reduceIte, Bool.or_false, true_and] at hcx hbody
      rcases he'_reach ex hcx with hst | ⟨ex0, hcx0, hreq⟩
      · rcases hbody with ⟨hd, _⟩ | ⟨hinc | hpr, _⟩
        · rw [hst] at hd; cases hd
        · rw [hst] at hinc; cases hinc
        · rw [hst] at hpr; cases hpr
      · have hnotmoved : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = false := by
          have hcx'' : _root_.Link.Nd.Host.raLearn slla (some ex0) = some ex := hcx0 ▸ hcx
          simp [hcx0, hcx'', hreq]
        simp only [hnotmoved] at hbody
        refine ⟨hen, Or.inr (Or.inl ⟨x, ex0, hcx0, ?_⟩)⟩
        rcases hbody with ⟨hd, hto⟩ | ⟨hreach, hnm, hnu, hto⟩
        · exact Or.inl ⟨hreq.trans hd, hto⟩
        · right
          have hcompat := owedNs_reach_compat inv hcx0
          refine ⟨by rw [hreq]; exact hreach, ?_, ?_, hto⟩
          · intro hm
            have hinc0 := hcompat.1 hm
            apply hnm; rw [List.mem_filter]; refine ⟨hm, ?_⟩
            simp [hcx, ← hreq, hinc0]
          · intro hu
            have hpr0 := hcompat.2 hu
            apply hnu; rw [List.mem_filter]; refine ⟨hu, ?_⟩
            simp [hcx, ← hreq, hpr0]
    · simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hxs, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hxs]⟩
        · intro hu; apply hnu; rw [List.mem_filter]; exact ⟨hu, by simp [hxs]⟩
  · left
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    by_cases hxs : x = src
    · subst hxs
      by_cases hmv : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = true
      · simp only [hmv, Bool.true_or, true_and, ↓reduceIte] at hto
        omega
      · simp only [Bool.not_eq_true] at hmv
        simp only [hmv, Bool.false_or] at hto
        exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
    · simp only [hxs, false_and, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · rcases hna with hna | hro
    · exact Or.inr ⟨hen, hna⟩
    · exact Or.inl ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr hro)))⟩

theorem overdue_after_retargetNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {pre post : List _root_.Link.Calls.Solicited} {s0 : _root_.Link.Calls.Solicited}
    {mac : _root_.Link.Eth.Mac}
    (hsplit : n.owedNa = pre ++ s0 :: post)
    (h : ({ n with
        owedNa := pre ++ { s0 with replyMac := some mac } :: post } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · exact ⟨hen, Or.inr (Or.inl h2)⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rcases List.mem_append.mp hx with hpre | hcons
    · exact ⟨x, by rw [hsplit]; exact List.mem_append_left _ hpre, hanyc, hres, hexp⟩
    · rcases List.mem_cons.mp hcons with rfl | hpost
      · exact ⟨s0, by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self, hanyc, hres, hexp⟩
      · exact ⟨x, by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hanyc, hres, hexp⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Commute an `.evict` step at `v ≠ src` before `setObservedEntry t src after false`
so that eviction's upward notice precedes an RA's parameter notice in `owedUp`. -/
theorem commute_evict_before_setObserved {c : _root_.Link.Calls.Config}
    {q q_mid : _root_.Link.Calls.State} {t : Nat} {cl : _root_.Link.Calls.EvictClaim}
    {src v : _root_.Link.Nd.Ip6} {after : Option _root_.Link.Nd.Host.Entry}
    {m0 : Bool} (hclk : q.arp.clock = t) (hm0 : _root_.Link.Calls.missedAt c q.nd t m0)
    (hne : v ≠ src)
    (hstep : _root_.Link.Calls.Step c
      { q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) }
      (.evict t cl v) q_mid) :
    ∃ q_ev : _root_.Link.Calls.State,
      _root_.Link.Calls.Step c q (.evict t cl v) q_ev ∧
      q_ev.arp = q.arp ∧ q_ev.addrs4 = q.addrs4 ∧ q_ev.dups = q.dups ∧ q_ev.failed4 = q.failed4 ∧
      q_ev.nd.own = q.nd.own ∧ q_ev.nd.routers = q.nd.routers ∧ q_ev.nd.dest = q.nd.dest ∧
      q_ev.nd.vars = q.nd.vars ∧ q_ev.nd.owedNa = q.nd.owedNa ∧ q_ev.nd.ras = q.nd.ras ∧
      q_ev.nd.retransChangedAt = q.nd.retransChangedAt ∧ q_ev.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
      q_ev.nd.cache src = q.nd.cache src ∧ q_ev.nd.owedUp = q_mid.nd.owedUp ∧
      q_ev.nd.missedDeadline = m0 ∧ q_ev.nd.routerNext = q.nd.routerNext ∧
      q_ev.nd.routerPlaces = q.nd.routerPlaces ∧
      (∀ (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
        (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
        (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
        ({ q_ev with nd := { q_ev.nd.setObservedEntry t src after false with
            vars := vars', routers := routers', routerPlaces := places', dest := dest',
            ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
          _root_.Link.Calls.State) =
        { q_mid with nd := { q_mid.nd with
            vars := vars', routers := routers', routerPlaces := places', dest := dest',
            ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } }) := by
  replace hstep := LinkStep.evict_iff.mp hstep
  obtain ⟨m_ev, hstep⟩ := hstep
  have hqat : q.at t = q := state_at_eq hclk
  have hqapp_at : ({ q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) } : _root_.Link.Calls.State).at t =
      { q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) } := state_at_eq hclk
  have hne_s : src ≠ v := hne.symm
  have hcache_v : ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).cache v = q.nd.cache v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne]
  have hfu_v : ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).failedUntil v = q.nd.failedUntil v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne]
  have hns_v : ∀ act, (v, act) ∉ ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).owedNs →
      (v, act) ∉ q.nd.owedNs := by
    intro act hnm hm
    apply hnm
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter, hm, hne]
  -- Helper proving the two `setEntry` operations commute up to overwritten RA fields.
  have hcomm_setEntry : ∀ (up_ev : List _root_.Link.Calls.Up)
      (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
      (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
      (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
      ({ q with nd := { ({ q.nd.setEntry t v none false with owedUp := up_ev, missedDeadline := m0 }.setObservedEntry t src after false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
        _root_.Link.Calls.State) =
      { q with nd := { (({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).setEntry t v none false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } := by
    intro up_ev vars' routers' places' dest' ras' rca' owedUp' m_nd
    congr 1
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    congr 1
    · funext x
      by_cases hx1 : x = src <;> by_cases hx2 : x = v <;> simp [hx1, hx2, hne, hne_s]
    · funext x
      by_cases hx1 : x = src
      · subst hx1; simp [hne_s, hne]
      · by_cases hx2 : x = v
        · subst hx2; simp [hne, hne_s]
        · simp [hx1, hx2]
    · funext x
      by_cases hx1 : x = src
      · subst hx1; simp [hne_s, hne]
      · by_cases hx2 : x = v
        · subst hx2; simp [hne, hne_s]
        · simp [hx1, hx2]
    · simp [hne_s]
    · rw [List.filter_filter, List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hp1 : p.1 = src
      · subst hp1; simp [hne_s]
      · by_cases hp2 : p.1 = v
        · subst hp2; simp [hne]
        · simp [hp1, hp2]
  have hcomm_fu : ∀ (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
      (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
      (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
      ({ q with nd := { ({ q.nd with failedUntil := fun x => if x = v then none else q.nd.failedUntil x, missedDeadline := m0 }.setObservedEntry t src after false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
        _root_.Link.Calls.State) =
      { q with nd := { ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) with
          failedUntil := fun x => if x = v then none else ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).failedUntil x
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } := by
    intro vars' routers' places' dest' ras' rca' owedUp' m_nd
    congr 1
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    congr 1
    funext x
    by_cases hx1 : x = src <;> by_cases hx2 : x = v <;> simp [hx1, hx2, hne, hne_s]
  have claimAllowed : cl.Allowed q.nd v := by
    have allowed := hstep.claim_allowed
    cases cl with
    | peer _ | router _ => exact allowed
    | send _ =>
      exact ⟨allowed.1, allowed.2.1,
        allowed.2.2.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)⟩
  have hb := hstep.body
  cases cl with
  | peer =>
    obtain ⟨en, hc, hst, hnm, hnu, hqmid⟩ := hb
    rw [hcache_v] at hc
    rw [hqapp_at] at hqmid
    let q_ev : _root_.Link.Calls.State :=
      { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
    refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
      ⟨en, hc, hst, hns_v _ hnm, hns_v _ hnu, by rw [hqat]⟩⟩⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
      by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
        rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
  | send =>
    rcases hb with ⟨en, hc, hst, hnm, hnu, hqmid⟩ | ⟨en, hc, hinc, hroom, hqmid⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inl ⟨en, hc, hst, hns_v _ hnm, hns_v _ hnu, by rw [hqat]⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with
            owedUp := q.nd.owedUp ++ [.unreachable v.toList], missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr ⟨en, hc, hinc, hroom, by rw [hqat]; rfl⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry (q.nd.owedUp ++ [.unreachable v.toList]) vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
  | router =>
    rcases hb with ⟨en, hc, hinc, hroom, hqmid⟩ | ⟨en, hc, hne_inc, hqmid⟩ | ⟨hc, hfu, hqmid⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with
            owedUp := q.nd.owedUp ++ [.unreachable v.toList], missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inl ⟨en, hc, hinc, hroom, by rw [hqat]; rfl⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry (q.nd.owedUp ++ [.unreachable v.toList]) vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inl ⟨en, hc, hne_inc, by rw [hqat]⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hfu_v] at hfu; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd with
            failedUntil := fun x => if x = v then none else q.nd.failedUntil x
            missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inr ⟨hc, hfu, by rw [hqat]⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_fu vars' routers' places' dest' ras' rca' owedUp' m_nd⟩

/-- Lift a run of `nsUnsendable` / `retargetNa` steps at time `t` across RA field
updates (`vars`, `routers`, `dest`, `ras`, `retransChangedAt`, `owedUp`,
`missedDeadline`), preserving `q₂.nd.missedDeadline = true → m2 = true` whenever
every `Overdue` condition in `q₁` is already accounted for by `q₁.nd.missedDeadline`
or `OverdueAnycastNa q₁.nd t`. -/
theorem lift_runs_ra_fields {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
    (dest' : _root_.Link.Nd.Host.DestinationCache)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (routerTold' : Option _root_.Link.Nd.Ip6)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : q₁.nd.Overdue c t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a act, e = .nsUnsendable t a act) ∨
      (∃ sol mac, e = .retargetNa sol mac)) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      (q₂.nd.Overdue c t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m2 } } := by
  induction hrun with
  | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
    rcases hk_e with ⟨a, act, rfl⟩ | ⟨sol, mac, rfl⟩
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have hnoa := hstep.unassigned; have hmiss := hstep.missed; have hq' := hstep.next
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', routerPlaces := places', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 (LinkStep.nsUnsendable_iff.mpr ⟨m2, { clock_le := hclk, ipv6_on := hen, owed := hmem, unassigned := hnoa, missed := hm2, next := ?_ }⟩)⟩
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
        exact hmiss.mpr (Or.inr (overdue_after_nsUnsendable hovn))
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      rename_i qm qn
      have hq' := hstep.next; subst hq'
      refine ⟨m1, hm1, ?_, .snoc hrun1 (LinkStep.retargetNa_iff.mpr ⟨pre, post,
        { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split,
          specified := hstep.specified, resolved := hstep.resolved, next := rfl }⟩)⟩
      intro hovn
      rcases hovm (overdue_after_retargetNa hstep.owed_split hovn) with hmd | hna
      · exact Or.inl hmd
      · right
        obtain ⟨hen, s1, hs1, ha, hr, hlt, hmv⟩ := hna
        refine ⟨hen, ?_⟩
        rw [hstep.owed_split] at hs1
        rcases List.mem_append.mp hs1 with hpre | hcons
        · exact ⟨s1, List.mem_append_left _ hpre, ha, hr, hlt, hmv⟩
        · rcases List.mem_cons.mp hcons with rfl | hpost
          · exact ⟨{ s1 with replyMac := some mac }, List.mem_append_right _ List.mem_cons_self, ha, hr, hlt, hmv⟩
          · exact ⟨s1, List.mem_append_right _ (List.mem_cons_of_mem _ hpost), ha, hr, hlt, hmv⟩

end LinkLayerNdRecv
