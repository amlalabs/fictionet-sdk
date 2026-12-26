import LinkLayer.Inv.State.Awaits
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Nd.Core.DadTimerSpec

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `silent_step_owedUp_le`, `silent_runs_owedUp_le`, `owed_up_len_le_of_silent_runs`, `clean_owedNa_of_not_overdue`, `activeCount_zero_of_due_max`. -/
open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

private theorem silent_step_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hsil : SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  cases e with
  | station e' =>
    replace hstep := LinkStep.station_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; have hq' := hstep.next; rw [hq']
  | tick _ =>
    obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep; have hq' := hstep.next; rw [hq']; simp
  | nd _ _ _ _ _ _ _ _ =>
    have h := hsil.below_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | deferred _ =>
    have h := hsil.below_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | na _ _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dropUnresolvedNa _ _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | expireUnresolvedAnycastNa _ _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | ns _ _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
  | nsEnds _ _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']
    simp only [List.length_append, Nat.le_add_right]
  | dadNs _ _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dadEnd _ _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨_, n', _, hstep⟩ := hstep
    obtain ⟨_, reps, _, hn'⟩ := hstep.ends
    have hq' := hstep.next
    rw [hq']; dsimp only; rw [hn']; simp
  | rs _ _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nud _ _ ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']
    dsimp only
    refine Nat.le_trans ?_ (_root_.Link.Calls.NdState.applyNud_owedUp_le_afterNud _ _ _ _ _ _)
    cases ev <;> simp only [_root_.Link.Calls.NdState.applyNud] <;>
      split_ifs <;> simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | send6 _ _ _ _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    have hq' := hstep.next
    rw [hq']
  | evict _ cl _ =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    cases cl with
    | peer =>
      rcases hstep.body with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, hq'⟩
      · rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
      · rw [hq']
    | send =>
      rcases hstep.body with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, _, _, hq'⟩ | ⟨_, _, hq'⟩
      · rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
      · rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
      · rw [hq']
    | router =>
      rcases hstep.body with ⟨_, _, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩
      · rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
      · rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
      · rw [hq']
  | collectDest _ =>
    rw [hstep]
  | collectRouter _ _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep
    obtain ⟨_, hc, rfl⟩ := hstep.next; exact hc.owedUp_length_le
  | routerExpires _ _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep
    obtain ⟨_, hc, rfl⟩ := hstep.next; exact hc.owedUp_length_le
  | age _ _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hq' := hstep.next; rw [hq']; simp
  | address4 rq =>
    cases rq <;> rw [hstep]; split_ifs <;> exact le_refl _
  | request _ _ _ _ =>
    obtain ⟨_, _, _, ⟨_, _, _, hq'⟩ | ⟨_, _, _, _, _, hq'⟩⟩ := hstep
    · rw [hq']
    · rw [hq']; dsimp only; split_ifs <;> simp
  | confirm _ _ =>
    obtain ⟨_, _, _, hcases⟩ := hstep
    rcases hcases with ⟨_, _, hq'⟩ | ⟨_, hq'⟩
    · rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry]
    · rw [hq']
  | queryReport _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | queryParameters _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | sendRefused _ _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | deviceRefusedSend _ _ _ =>
    rw [hstep]
  | deviceRefusedOwn _ _ =>
    have h := hsil.down_nil; dsimp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h; cases h
  | up _ _ =>
    have h := hsil.up_nil; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨_, hq', _⟩ := hstep; rw [hq']

private theorem silent_runs_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  induction hruns with
  | nil h => subst h; exact le_refl _
  | snoc _ hstep ih =>
    have h1 := ih (fun e he => hsil e (List.mem_append_left _ he))
    have h2 := silent_step_owedUp_le hstep (hsil _ (List.mem_append_right _ List.mem_cons_self))
    exact Nat.le_trans h1 h2

theorem owed_up_len_le_of_silent_runs {c : _root_.Link.Calls.Config} {t : Nat}
    {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have h := silent_runs_owedUp_le hruns hsil
  rw [inv.owed_up_eq, inv'.owed_up_eq] at h
  simpa [ringElems] using h

theorem clean_owedNa_of_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false) (hno : ¬ q.nd.Overdue c s.now.val) :
    ∃ live, q.nd.owedNa.Perm live ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live := by
  obtain ⟨dr, lv, hperm, hdrop, hrel⟩ := inv.owed_nd_rel
  have hdr : dr = [] := by
    cases dr with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx := hdrop x List.mem_cons_self
      rw [hnm] at hx
      rcases hx with ⟨⟨-, ha⟩, h | ⟨hr, ht, hnd⟩⟩
      · cases h
      · exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x,
          hperm.mem_iff.mpr (List.mem_append_left lv List.mem_cons_self),
          ha, hr, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega,
          fun ⟨b, hb, _⟩ => by rw [hnd _ (by omega)] at hb; cases hb⟩)))⟩
  subst hdr; exact ⟨lv, hperm, hrel⟩

theorem activeCount_zero_of_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue : s.due = core.num.U64.MAX) :
    activeCount s.nd.cache.val = 0 := by
  by_contra hne
  have hpos : 0 < activeCount s.nd.cache.val := Nat.pos_of_ne_zero hne
  obtain ⟨nb, hnb_mem, hnb_p⟩ := List.countP_pos_iff.mp hpos
  simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
  obtain ⟨⟨hnb_nz, hnb_live⟩, hnb_act⟩ := hnb_p
  have hnb_live' : nb.failed = false := by simpa using hnb_live
  have hcf := inv.cache_fields nb hnb_mem hnb_nz
  have hdb := inv.due_bound.2.2.1 nb hnb_mem hnb_nz
  have hdue_v : s.due.val = U64.max := by rw [hdue]; exact u64_max_val
  cases hwn : nb.want_ns with
  | Nothing =>
    have hdl := hcf.deadline_eq hnb_live'
    unfold cacheDeadline at hdl
    rw [hwn] at hdl
    cases hrc : nb.entry.reach with
    | Incomplete =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Probe =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Delay =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + 5000) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Reachable | Stale => rw [hrc] at hnb_act; cases hnb_act
  | Multicast | Unicast =>
    have hdb2 := hdb.2 (by simp [hwn])
    have : nsDueAt s.nd nb.ns_spaced_from ≤ U64.max - 1 := by
      rw [nsDueAt_sends (inv.sends_of_no_timer hdue)]; exact Nat.min_le_right _ _
    have := u64_max_nat; omega

end LinkLayerNdCore
