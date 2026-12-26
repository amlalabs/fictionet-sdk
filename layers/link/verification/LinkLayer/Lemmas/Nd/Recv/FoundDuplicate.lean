import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: an address found to be a duplicate, `filterMap_set_duplicate` and
`found_duplicate_stateInv`. -/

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
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due })
    (hbound : dueBound s')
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
  have hinv_fields : LinkRecord.Keeps [.owedUp, .owedUpLen, .ndOwn, .ndGeneration, .due] s s' := by
    frame_same [hs'_eq]
  refine ⟨hends, inv.ipv6_enabled, ht_before, hta_after.1, hta_after.2, ?_⟩
  refine
    (LinkStateFrame.inv_frame inv [.owedUp, .owedUpLen, .ndOwn, .ndGeneration, .due] [.arpClock, .dups, .ndOwn, .ndOwedUp, .ndMissedDeadline]
      (by frame_same using hinv_fields)
      (by frame_same [hqat, hq'_dups])
      (by
        state_frame_rest
        case clockEq =>
          rw [hinv_fields.now]; simp only [q', hqat]; exact inv.clock_eq
        case owedNdRel =>
          obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          have hne_tar : ∀ {target}, q.nd.assigned target = true → target ≠ ip6Of o.address := by
            intro target ha heq
            rw [heq] at ha
            have := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
            rw [this.2] at ha; cases ha
          have hanyc_eq : ∀ {target}, q.nd.assigned target = true →
              (q'.nd.own.any fun x => x.address == target && x.anycast) =
              (q.nd.own.any fun x => x.address == target && x.anycast) := by
            intro target held
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Nd.Host.without, List.any_eq_true,
              List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar held⟩, h1, h2⟩
          have hass_eq : ∀ {target}, q.nd.assigned target = true →
              q'.nd.assigned target = q.nd.assigned target := by
            intro target held
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Calls.NdState.assigned,
              _root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
              beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar held⟩, h1, h2⟩
          refine ⟨dr, lv, hperm, ?_, ?_⟩
          · intro x hx
            obtain ⟨held, anycast⟩ := (hdrop x hx).1
            refine ⟨⟨(hass_eq held).trans held, (hanyc_eq held).trans anycast⟩, .inl ?_⟩
            have := missed_of_dropped_mem inv hperm hdrop hm x hx
            simp [q', n', this]
          · rw [hinv_fields.address, hinv_fields.owed, hinv_fields.owed_start,
              hinv_fields.owed_len]
            refine hlive.imp fun out sol hrel => ?_
            have hanyc_n : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := hanyc_eq hrel.target_assigned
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
                rwa [hass_eq hass] }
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

end LinkLayerNdRecv
