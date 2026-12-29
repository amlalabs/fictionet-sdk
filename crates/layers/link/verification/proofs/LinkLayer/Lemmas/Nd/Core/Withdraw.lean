import LinkLayer.Lemmas.Nd.Core.DropOwed

/-! # `discovery.Link.withdraw`

This file: `withdraw_core`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- Pure + `StateInv`-preserving core lemma for `discovery.Link.withdraw`: drops owed NAs for
`address`, removes `address` from `own` via `withdraw_own_pure`, and preserves `StateInv`. -/
theorem withdraw_core {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let own' := _root_.Link.Nd.Host.without q.nd.own (ip6Of address)
    let q_w : _root_.Link.Calls.State :=
      { q with
        dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
        nd := { q.nd with
          own := own'
          owedNa := _root_.Link.Calls.filterAssignedNa own' q.nd.owedNa
          missedDeadline := m } }
    ∃ s',
      discovery.Link.withdraw lm.mem s address = ok s' ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } ∧
      s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
        then s.nd.own_len.val - 1 else s.nd.own_len.val) ∧
      s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) ∧
      owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) ∧
      StateInv c s' q_w := by
  intro own' q_w
  obtain ⟨s1, hs1_exec, hs1_eq, hs1_ost, hs1_olen_le, hs1_ring⟩ :=
    drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
  have hs1_olen : s1.owed_len.val ≤ 8 := by have := inv.owed_len_le; omega
  let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
    | .NeighborAdvertisement _ _ _ target => target != address
    | _ => true
  have hs1_arps : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hs1_ring]; exact owedArps_filter_nd_only _ keep_na_nd
  have hs1_nds : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
    rw [hs1_ring]; erw [owedNds_filter_nd_only _ keep_na_nd]
    obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
    have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
        List.Forall₂ (NdNaRel c q s.address) xs ys →
        xs.filter keep_na_nd =
        xs.filter (fun out => out.source != address) := by
      intro xs ys hxy
      induction hxy with
      | nil => rfl
      | @cons out sol _ _ hrel _ ih =>
        obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
        simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
    exact hcongr _ _ hl
  have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨s', withdraw_own_pure_post⟩ :=
    withdraw_own_pure s1 address (by rw [hs1_nd]; exact inv.own_len_le) (by rw [hs1_nd]; exact inv.own_nodup)
  have hs'_wo := withdraw_own_pure_post.run
  have hs'_wo_eq := withdraw_own_pure_post.frame
  have hs'_len := withdraw_own_pure_post.own_len
  have hs'_take := withdraw_own_pure_post.take_eq
  have hs'_due := withdraw_own_pure_post.due_bound
  have hw_exec : discovery.Link.withdraw lm.mem s address = ok s' := by
    unfold discovery.Link.withdraw; rw [hs1_exec, Std.bind_ok]; exact hs'_wo
  have hs'_eq_s : s' = { s with
      nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } := by
    rw [hs'_wo_eq, hs1_eq]
  have hs'_nd : s'.nd = { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation } := by
    rw [hs'_wo_eq, hs1_nd]
  have hs'_keep : LinkRecord.Keeps [.owed, .owedStart, .owedLen, .due, .ndOwn, .ndOwnLen, .ndGeneration] s s' := by frame_same [hs'_eq_s]
  have hs'_keep1 : LinkRecord.Keeps [.due, .ndOwn, .ndOwnLen, .ndGeneration] s1 s' := by frame_same [hs'_wo_eq]
  rw [hs1_nd] at hs'_len hs'_take
  have hown_filter_eq : own' =
      ((s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address)).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    dsimp only [own', _root_.Link.Nd.Host.without]
    rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have howed_nd_w : ∃ dropped live, q_w.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, (q_w.nd.assigned x.target = true ∧
          (q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
        (q_w.nd.missedDeadline = true ∨
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q_w.nd.deferrals t = none)) ∧
      List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
    let p_na : _root_.Link.Calls.Solicited → Bool := fun sol =>
      own'.any fun o => o.address == sol.target && match o.status with
        | .assigned _ => true | .tentative _ => false
    have hperm_f : q_w.nd.owedNa.Perm (dr.filter p_na ++ lv.filter p_na) := by
      dsimp only [q_w, _root_.Link.Calls.filterAssignedNa]
      rw [← List.filter_append]
      exact hp.filter p_na
    have hdrop_f : ∀ x ∈ dr.filter p_na, (q_w.nd.assigned x.target = true ∧
          (q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
        (q_w.nd.missedDeadline = true ∨
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q_w.nd.deferrals t = none) := by
      intro x hx
      obtain ⟨hx_dr, hx_p⟩ := List.mem_filter.mp hx
      obtain ⟨⟨-, hany⟩, late⟩ := hd x hx_dr
      refine ⟨⟨hx_p, ?_⟩,
        late.imp_left fun hmd => hm.mpr (Or.inl hmd)⟩
      · obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
        have ho_a : o.address = x.target := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hop; exact hop.1
        have hne_addr : x.target ≠ ip6Of address := by
          dsimp only [own', _root_.Link.Nd.Host.without] at ho
          obtain ⟨_, ho_ne⟩ := List.mem_filter.mp ho
          rw [← ho_a]; simpa using ho_ne
        obtain ⟨o2, ho2, ho2p⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at ho2p
        refine List.any_eq_true.mpr ⟨o2, ?_, by simp [ho2p]⟩
        dsimp only [q_w, own', _root_.Link.Nd.Host.without]
        exact List.mem_filter.mpr ⟨ho2, by simp [ho2p.1, hne_addr]⟩
    have hl_f : List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) (lv.filter p_na) := by
      rw [hs1_nds]
      have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
          List.Forall₂ (NdNaRel c q s.address) xs ys →
          List.Forall₂ (NdNaRel c q_w s.address) (xs.filter (fun out => out.source != address)) (ys.filter p_na) := by
        intro xs ys hxy
        induction hxy with
        | nil => exact .nil
        | @cons out sol xs' ys' hrel _ ih =>
          simp only [List.filter_cons]
          obtain ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩ := hrel.header_source
          have hass := hrel.target_assigned
          by_cases heq : out.source = address
          · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
            have hfalse : p_na sol = false := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              rw [List.any_eq_false]; intro o ho
              obtain ⟨_, hne⟩ := List.mem_filter.mp ho
              have hne' : o.address ≠ ip6Of address := by simpa using hne
              simp [htarget, hne']
            simp [heq, hfalse]; exact ih
          · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
            have htrue : p_na sol = true := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              refine List.any_eq_true.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]; exact hop
            have hany_eq : ndNaAnycastOf q_w.nd.own sol = ndNaAnycastOf q.nd.own sol := by
              simp only [ndNaAnycastOf]
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨o, ho, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without] at ho
                exact ⟨o, (List.mem_filter.mp ho).1, h1, h2⟩
              · rintro ⟨o, ho, h1, h2⟩
                refine ⟨o, ?_, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without]
                exact List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩
            have hrep_eq : ndNaReplyOf q_w.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
              simp only [ndNaReplyOf, hany_eq]
            have hba : (out.source != address) = true := by simp [heq]
            rw [hba, htrue]; simp only [↓reduceIte]
            refine .cons ?_ ih
            exact { hrel with
              header_source := by rw [hrep_eq]; exact hrel.header_source
              destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
              option_eq := by rw [hrep_eq]; exact hrel.option_eq
              reply_link_ok := by rw [hrep_eq]; exact hrel.reply_link_ok
              anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
              target_assigned := htrue }
      exact hgen _ _ hl
    exact ⟨dr.filter p_na, lv.filter p_na, hperm_f, hdrop_f, hl_f⟩
  have hdups_w : ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q_w.dups) ↔
      ∃ o ∈ s'.nd.own.val.take s'.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a := by
    intro a; dsimp only [q_w]; rw [hs'_take]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
      refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, hst, hip⟩
      have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
      have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
      simp [hne_u]
    · rintro ⟨o, ho, hst, hip⟩
      obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
      refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
      have hne_u : o.address ≠ address := by simpa using ho_ne
      have hne_list : a.toList ≠ bytes16 address := fun e => by
        have ha_eq : a = ip6Of address := by
          apply Vector.ext; intro j hj
          have h1 := congrArg (·[j]?) (e.trans (ip6Of_toList address).symm)
          have h2 : a.toList[j]? = some a[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          rw [h2, h3] at h1; exact Option.some.inj h1
        exact hne_u (ip6Of_inj (hip.trans ha_eq))
      simp [hne_list]
  have hmem_s' : ∀ j < s'.nd.own_len.val, ∀ o, s'.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s'.nd.own.val.take s'.nd.own_len.val := by
      have h : (s'.nd.own.val.take s'.nd.own_len.val)[j]? = some o := by rw [List.getElem?_take_of_lt hj]; exact hget
      exact List.mem_of_getElem? h
    rw [hs'_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hs1_due_b : dueBound s1 := by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1_nd]
    have hs1_d : s1.due = s.due := by rw [hs1_eq]
    rw [hs1_d]; exact hd
  refine ⟨s', hw_exec, hs'_eq_s, hs'_len, hs'_take,
    by rw [hs'_keep1.owed, hs'_keep1.owed_start, hs'_keep1.owed_len]; exact hs1_nds, ?_⟩
  exact
    (LinkStateFrame.inv_frame hinv_m [.owed, .owedStart, .owedLen, .due, .ndOwn, .ndOwnLen, .ndGeneration] [.dups, .ndOwn, .ndOwedNa]
      (by frame_same using hs'_keep)
      (by frame_same)
      (by
        state_frame_rest
        case owedStartLt =>
          rw [hs'_keep1.owed_start]; exact hs1_ost
        case owedLenLe =>
          rw [hs'_keep1.owed_len]; exact hs1_olen
        case deferredNowFresh =>
          exact deferredNowFresh_of_sublist inv.deferred_now_fresh hs'_keep.now hs'_keep.last_deferral
            hs'_keep.prior_deferral (fun o ho => by
              rw [hs'_keep1.owed, hs'_keep1.owed_start, hs'_keep1.owed_len, hs1_nds] at ho
              exact List.mem_of_mem_filter ho)
        case owedArpRel =>
          rw [hs'_keep.address, hs'_keep1.owed, hs'_keep1.owed_start, hs'_keep1.owed_len, hs1_arps]; exact inv.owed_arp_rel
        case owedNdRel =>
          rw [hs'_keep.address, hs'_keep1.owed, hs'_keep1.owed_start, hs'_keep1.owed_len, hs'_keep.now]; exact howed_nd_w
        case ownLenLe =>
          rw [hs'_len]; have := inv.own_len_le; split_ifs <;> omega
        case ownNonzero =>
          exact fun j hj o hget => let ⟨j', hj', hget'⟩ := hmem_s' j hj o hget; inv.own_nonzero j' hj' o hget'
        case ownNodup =>
          rw [hs'_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
        case ownEq =>
          dsimp only [q_w]; rw [hs'_take]; exact hown_filter_eq
        case dupsMem =>
          exact hdups_w
        case dupsFalse =>
          exact fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
        case ownDadInv =>
          exact fun j hj o hget hst => by
              rw [hs'_keep.now]
              have hret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
              rw [hret]
              obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
              exact inv.own_dad_inv j' hj' o hget' hst
        case ownRefusedInv =>
          exact fun j hj o hget hst => by
              rw [hs'_keep.now]
              obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
              exact inv.own_refused_inv j' hj' o hget' hst
        case ownNonceInv =>
          exact fun j hj o hget hst => by
            obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
            exact inv.own_nonce_inv j' hj' o hget' hst
        case dueBoundFld =>
          exact hs'_due hs1_due_b))

end LinkLayerNdCore
