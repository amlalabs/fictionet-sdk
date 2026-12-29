import LinkLayer.Lemmas.Nd.Core.WithDest

/-! # `discovery.Link.install`: the owed Neighbor Advertisements

`install_owed_nd`: the owed Neighbor Advertisements after an install match
the RFC state's two-stage filter (a step of `install_spec`).
-/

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

theorem install_owed_nd
    (c : Link.Calls.Config)
    (s : lm.State)
    (q : Link.Calls.State)
    (inv : StateInv c s q)
    (address : U128)
    (anycast : Bool)
    (m : Bool)
    (hm : Link.Calls.missedAt c q.nd (s.now.val) m)
    (keep_na : Bool)
    (hkeep_q_iff : keep_na = true ↔ anycast = true ∧
        (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
          match o.status with | .assigned _ => true | .tentative _ => false) = true)
    (s1_a : lm.State)
    (hs1a_nds : owedNds (ringElems (s1_a.owed.val) (s1_a.owed_start.val) (s1_a.owed_len.val) 8) =
        if keep_na = true then owedNds (ringElems (s.owed.val) (s.owed_start.val) (s.owed_len.val) 8)
        else
          List.filter (fun (out : ndwire.NdOut) => out.source != address)
            (owedNds (ringElems (s.owed.val) (s.owed_start.val) (s.owed_len.val) 8)))
    (own_new : nd.Own) :
    let entry_q : _root_.Link.Nd.Host.OwnStatus → _root_.Link.Nd.Host.OwnAddress := fun st =>
      ⟨ip6Of address, anycast, st, none, none⟩
    let own' : List _root_.Link.Nd.Host.OwnAddress :=
      if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then
        _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.tentative ⟨0, 0⟩)]
      else
        _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.assigned false)]
    let reports : List StackBoundary.AddressReport :=
      if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then [] else [.assigned (bytes16 address)]
    ∀ (s' : lm.State),
    let p_inner : _root_.Link.Calls.Solicited → Bool := fun sol =>
      if sol.target.toList == bytes16 address then
        q.nd.own.any fun o => o.address == sol.target && o.anycast == anycast &&
          match o.status with | .assigned _ => true | .tentative _ => false
      else true
    let nonce_opt : Option Nat := if own_new.nonce = 0#u64 then none else some own_new.nonce.val
    let q' : _root_.Link.Calls.State :=
      { q with
        dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
        nd := { q.nd with
          own := own'
          owedNa := _root_.Link.Calls.filterAssignedNa own' (q.nd.owedNa.filter p_inner)
          owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
            else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report
          started := fun x => if x.toList = bytes16 address then s.now.val else q.nd.started x
          dadTimes := fun x => if x.toList = bytes16 address then [] else q.nd.dadTimes x
          dadRefused := fun x => if x.toList = bytes16 address then none else q.nd.dadRefused x
          dadNonce := fun x => if x.toList = bytes16 address then nonce_opt else q.nd.dadNonce x
          enabled := match q.nd.enabled with | none => some s.now.val | some e => some e
          missedDeadline := m } }
    (LinkRecord.Keeps ([.ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .due] ++ LinkRecord.ndParts) s s') →
    (LinkRecord.Keeps ([.owedUp, .owedUpLen, .due] ++ LinkRecord.ndParts) s1_a s') →
    (∀ a : _root_.Link.Nd.Ip6, a.toList = bytes16 address ↔ a = ip6Of address) →
    ∃ dropped live, q'.nd.owedNa.Perm (dropped ++ live) ∧
          (∀ x ∈ dropped, (q'.nd.assigned x.target = true ∧
              (q'.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
            (q'.nd.missedDeadline = true ∨
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val ∧
              ∀ t, s'.now.val ≤ t + 1 → q'.nd.deferrals t = none)) ∧
          List.Forall₂ (NdNaRel c q' s'.address)
            (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
  intro entry_q own' reports s' p_inner nonce_opt q' hs'_keep hs'_keep_a hbytes_eq_iff
  obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
  let p_new : _root_.Link.Calls.Solicited → Bool := fun sol =>
    own'.any fun o => o.address == sol.target && match o.status with
      | .assigned _ => true | .tentative _ => false
  let p_comb : _root_.Link.Calls.Solicited → Bool := fun sol => p_inner sol && p_new sol
  have hperm_f : q'.nd.owedNa.Perm (dr.filter p_comb ++ lv.filter p_comb) := by
    dsimp only [q', _root_.Link.Calls.filterAssignedNa]
    rw [← List.filter_append, List.filter_filter]
    have h1 := (hp.filter p_inner).filter p_new
    rw [List.filter_filter, List.filter_filter] at h1
    have hcomm : (fun a => p_new a && p_inner a) = p_comb := by
      funext a; exact Bool.and_comm _ _
    rw [← hcomm]
    exact h1
  have hdrop_f : ∀ x ∈ dr.filter p_comb, (q'.nd.assigned x.target = true ∧
        (q'.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (q'.nd.missedDeadline = true ∨
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s'.now.val ∧
        ∀ t, s'.now.val ≤ t + 1 → q'.nd.deferrals t = none) := by
    intro x hx
    obtain ⟨hx_dr, hx_pc⟩ := List.mem_filter.mp hx
    have hx_p : p_new x = true := (Bool.and_eq_true _ _).mp hx_pc |>.2
    obtain ⟨⟨-, hany⟩, late⟩ := hd x hx_dr
    refine ⟨⟨hx_p, ?_⟩,
      late.imp (fun hmd => hm.mpr (Or.inl hmd)) fun ⟨hsrc, hexp⟩ => ⟨hsrc, by rw [hs'_keep.now]; exact hexp⟩⟩
    · by_cases hxa : x.target = ip6Of address
      · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
          by_contra hnd_t
          have ht : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
            cases h : _root_.Link.Nd.Host.NeedsDad c.transmits anycast
            · exact absurd h hnd_t
            · rfl
          obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
          dsimp only [own'] at ho; simp only [ht, ↓reduceIte, List.mem_append, List.mem_singleton] at ho
          rcases ho with ho_w | rfl
          · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
            simp only [Bool.and_eq_true, beq_iff_eq] at hop
            rw [hop.1, hxa] at hne; simp only [bne_self_eq_false, Bool.false_eq_true] at hne
          · simp only [entry_q, Bool.and_false, Bool.false_eq_true] at hop
        have hany_t : anycast = true := by
          unfold _root_.Link.Nd.Host.NeedsDad at hnd_f
          have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
          rw [ht1] at hnd_f; cases anycast <;> simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true] at hnd_f ⊢
          cases hnd_f
        refine List.any_eq_true.mpr ⟨entry_q (.assigned false), ?_, by simp only [entry_q, hxa, hany_t, beq_self_eq_true, Bool.and_self]⟩
        dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
      · obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hop
        refine List.any_eq_true.mpr ⟨o, ?_, by simp [hop]⟩
        dsimp only [q', own']
        split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hxa]⟩)
  have hl_f : List.Forall₂ (NdNaRel c q' s'.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (lv.filter p_comb) := by
    rw [hs'_keep.address, hs'_keep_a.owed, hs'_keep_a.owed_start, hs'_keep_a.owed_len, hs1a_nds]
    have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
        List.Forall₂ (NdNaRel c q s.address) xs ys →
        List.Forall₂ (NdNaRel c q' s.address)
          (if keep_na = true then xs else xs.filter (fun out => out.source != address)) (ys.filter p_comb) := by
      intro xs ys hxy
      induction hxy with
      | nil => simp
      | @cons out sol xs' ys' hrel _ ih =>
        obtain ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩ := hrel.header_source
        have hass := hrel.target_assigned
        by_cases heq : out.source = address
        · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
          have hblist : (sol.target.toList == bytes16 address) = true := by
            simp [htarget, ip6Of_toList]
          cases hk : keep_na with
          | true =>
            obtain ⟨hany_t, hq_any⟩ := hkeep_q_iff.mp hk
            have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
              simp [_root_.Link.Nd.Host.NeedsDad, hany_t]
            have hp_in : p_inner sol = true := by
              dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any
            have hp_nw : p_new sol = true := by
              dsimp only [p_new, own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
              exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget]⟩
            have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
            have hany_q' : (q'.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
              dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
              exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget, hany_t]⟩
            have hany_q : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hq_any
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              exact List.any_eq_true.mpr ⟨o, ho, by simp [htarget, hop.1.1, hop.1.2, hany_t]⟩
            have hany_eq : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := by
              simp only [ndNaAnycastOf]; rw [hany_q', hany_q]
            have hrep_eq : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
              simp only [ndNaReplyOf, hany_eq]
            simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
            refine .cons ?_ ih
            exact { hrel with
              header_source := by rw [hrep_eq]; exact hrel.header_source
              destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
              option_eq := by rw [hrep_eq]; exact hrel.option_eq
              reply_link_ok := by rw [hrep_eq]; exact hrel.reply_link_ok
              anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
              target_assigned := hp_nw }
          | false =>
            have hp_cb : p_comb sol = false := by
              by_cases hany_t : anycast = true
              · have hq_any_f : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                    match o.status with | .assigned _ => true | .tentative _ => false) = false := by
                  cases h : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                      match o.status with | .assigned _ => true | .tentative _ => false)
                  · rfl
                  · have hk_t := hkeep_q_iff.mpr ⟨hany_t, h⟩; rw [hk] at hk_t; cases hk_t
                have hp_in : p_inner sol = false := by
                  dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any_f
                simp [p_comb, hp_in]
              · have hany_f : anycast = false := Bool.eq_false_iff.mpr hany_t
                have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
                  unfold _root_.Link.Nd.Host.NeedsDad
                  have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
                  rw [ht1, hany_f]; rfl
                have hp_nw : p_new sol = false := by
                  dsimp only [p_new, own']
                  simp only [hnd_t, ↓reduceIte, List.any_eq_false, List.mem_append, List.mem_singleton]
                  intro o ho
                  rcases ho with ho_w | rfl
                  · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
                    have hne' : o.address ≠ ip6Of address := by simpa using hne
                    simp [htarget, hne']
                  · simp [entry_q]
                simp [p_comb, hp_nw]
            simp only [hk, List.filter_cons, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hp_cb] at ih ⊢
            exact ih
        · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
          have hblist : (sol.target.toList == bytes16 address) = false := by
            rw [beq_eq_false_iff_ne]; intro e; exact hne_ip ((hbytes_eq_iff sol.target).mp e)
          have hp_in : p_inner sol = true := by dsimp only [p_inner]; rw [hblist]; rfl
          have hp_nw : p_new sol = true := by
            dsimp only [p_new, own']
            obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
            simp only [Bool.and_eq_true, beq_iff_eq] at hop
            refine List.any_eq_true.mpr ⟨o, ?_, by simp only [Bool.and_eq_true, beq_iff_eq]; exact hop⟩
            split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩)
          have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
          have hany_eq : ndNaAnycastOf q'.nd.own sol = ndNaAnycastOf q.nd.own sol := by
            simp only [ndNaAnycastOf]
            rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨o, ho, h1, h2⟩
              dsimp only [q', own'] at ho
              split_ifs at ho
              all_goals
                rcases List.mem_append.mp ho with ho_w | ho_s
                · exact ⟨o, (List.mem_filter.mp ho_w).1, h1, h2⟩
                · simp only [List.mem_singleton] at ho_s; subst ho_s; exact absurd h1.symm hne_ip
            · rintro ⟨o, ho, h1, h2⟩
              refine ⟨o, ?_, h1, h2⟩
              dsimp only [q', own']
              split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩)
          have hrep_eq : ndNaReplyOf q'.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
            simp only [ndNaReplyOf, hany_eq]
          have hba : (out.source != address) = true := by simp [heq]
          have hrel' : NdNaRel c q' s.address out sol := { hrel with
            header_source := by rw [hrep_eq]; exact hrel.header_source
            destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
            option_eq := by rw [hrep_eq]; exact hrel.option_eq
            reply_link_ok := by rw [hrep_eq]; exact hrel.reply_link_ok
            anycast_at_ok := by rw [hany_eq]; exact hrel.anycast_at_ok
            target_assigned := hp_nw }
          cases hk : keep_na with
          | true =>
            simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
            exact .cons hrel' ih
          | false =>
            simp only [hk, List.filter_cons, hba, hp_cb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
            exact .cons hrel' ih
    exact hgen _ _ hl
  exact ⟨dr.filter p_comb, lv.filter p_comb, hperm_f, hdrop_f, hl_f⟩

end LinkLayerNdCore
