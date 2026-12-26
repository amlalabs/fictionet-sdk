import RfcFormLinkCalls.Routers
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station
import LinkLayer.Lemmas.Progress.OwnTest

/-! # Each address is in `own` at most once

Every step keeps `OwnNodup`: an install first removes the address's earlier
entry (`without`), a withdrawal and a duplicate verdict remove entries, aging
drops entries, and the other changes keep every entry's address. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem OwnNodup.sub {n n' : _root_.Link.Calls.NdState} (h : OwnNodup n)
    (hs : (n'.own.map (·.address)).Sublist (n.own.map (·.address))) : OwnNodup n' :=
  List.Nodup.sublist hs h

theorem OwnNodup.frame {n n' : _root_.Link.Calls.NdState} (h : OwnNodup n)
    (ho : n'.own = n.own) : OwnNodup n' := by
  unfold OwnNodup; rw [ho]; exact h

theorem without_sublist (own : List OwnAddress) (a : Ip6) :
    ((without own a).map (·.address)).Sublist (own.map (·.address)) :=
  (List.filter_sublist).map _

theorem not_mem_without (own : List OwnAddress) (a : Ip6) :
    a ∉ (without own a).map (·.address) := by
  simp [without]

theorem age_address {now : Nat} {o o' : OwnAddress} (h : (age now o).1 = some o') :
    o'.address = o.address := by
  unfold age at h
  split at h <;> (try cases h) <;> rfl

theorem ages_sublist (now : Nat) (own : List OwnAddress) :
    ((own.filterMap fun o => (age now o).1).map (·.address)).Sublist (own.map (·.address)) := by
  induction own with
  | nil => exact List.Sublist.slnil
  | cons y ys ih =>
    rw [List.filterMap_cons]
    cases hy : (age now y).1 with
    | none => exact ih.cons _
    | some o' =>
      simp only [List.map_cons, age_address hy]
      exact ih.cons_cons _

theorem setTest_addresses (n : _root_.Link.Calls.NdState) (a : Ip6) (d : Dad) :
    (n.setTest a d).own.map (·.address) = n.own.map (·.address) := by
  unfold _root_.Link.Calls.NdState.setTest
  simp only [List.map_map]
  apply List.map_congr_left
  intro o _
  simp only [Function.comp]
  split
  · split <;> rfl
  · rfl

theorem ownNodup_setTest {n : _root_.Link.Calls.NdState} (h : OwnNodup n) (a : Ip6) (d : Dad) :
    OwnNodup (n.setTest a d) := by
  unfold OwnNodup; rw [setTest_addresses]; exact h

theorem ownNodup_ends {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : Ip6} {v : DadVerdict} (hn : OwnNodup n) (h : n.Ends c a v n') : OwnNodup n' := by
  obtain ⟨own', reports, ⟨disabled, -, -, hv⟩, rfl⟩ := h
  have h' : (own'.map (·.address)).Nodup := by
    cases v with
    | pending => rw [hv]; exact hn
    | unique =>
      rw [hv, List.map_map]
      have : ((fun o : OwnAddress => o.address) ∘ fun o =>
          if o.address = a then { o with status := .assigned false } else o) = (·.address) := by
        funext o; simp only [Function.comp]; split <;> rfl
      rw [this]; exact hn
    | duplicate => rw [hv]; exact List.Nodup.sublist (without_sublist _ _) hn
  unfold OwnNodup
  dsimp only
  split
  · exact List.Nodup.sublist ((List.filter_sublist).map _) h'
  · exact h'

theorem ownNodup_accepts {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {t : Nat} {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool}
    (hn : OwnNodup n) {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) :
    OwnNodup n' := by
  have hob : ∀ (a : Ip6) (e : Option Entry) (d : Bool), OwnNodup (n.observe t a e d) :=
    fun a e d => hn.frame (_root_.Link.Calls.NdState.observe_own n t a e d)
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact hn
          · exact ownNodup_ends hn h
        · split at h
          · rw [h]; exact ownNodup_setTest hn _ _
          · exact ownNodup_ends (ownNodup_setTest hn _ _) h
    · split at h
      · obtain ⟨-, h⟩ := h
        split at h
        · split at h
          · rw [h]; exact (hob _ _ _).frame rfl
          · split at h
            · rw [h]; exact (hob _ _ _).frame rfl
            · rw [h]; exact hob _ _ _
        · rw [h]; exact (hob _ _ _).frame rfl
      · split at h
        · exact h.elim
        · rw [h]; exact hn
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact ownNodup_ends hn h
      · split at h
        · rw [h]; exact hn
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]; exact hn.frame rfl
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩ <;>
      (obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h; rw [h]; exact (hob _ _ _).frame rfl)
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact (hob _ _ _).frame rfl
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact hn

theorem nodup_allowed {transmits now : Nat} {own own' : List OwnAddress}
    {rq : StackBoundary.AddressRequest} {reports : List StackBoundary.AddressReport}
    (hn : (own.map (·.address)).Nodup) (h : AddressRequestAllowed transmits now own rq own' reports) :
    (own'.map (·.address)).Nodup := by
  cases rq with
  | install a anycast preferred valid =>
    rcases h with ⟨addr, -, -, -, -, h⟩ | ⟨-, rfl, -⟩
    · have hw := List.Nodup.sublist (without_sublist own addr) hn
      have hn' := not_mem_without own addr
      split at h <;>
      · obtain ⟨rfl, -⟩ := h
        rw [List.map_append, List.nodup_append]
        refine ⟨hw, List.nodup_singleton _, ?_⟩
        intro x hx y hy
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        rintro rfl
        exact hn' (hy ▸ hx)
    · exact hn
  | withdraw a =>
    rcases h with ⟨addr, -, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact List.Nodup.sublist (without_sublist own addr) hn
    · exact hn

macro "nodup_same" h:term : tactic => `(tactic| exact ($h).frame rfl)

theorem step_ownNodup {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (h : OwnNodup q.nd) : OwnNodup q'.nd := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact h
  | deferred t =>
    obtain ⟨-, m, -, src, -, rfl⟩ := hstep
    nodup_same h
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := hstep
    nodup_same h
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    nodup_same h
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      nodup_same h
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      nodup_same (ownNodup_accepts h hacc)
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | nsEnds t target =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same (ownNodup_setTest h _ _)
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    nodup_same (ownNodup_ends h hends)
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | nud t a ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    refine h.frame ?_
    unfold _root_.Link.Calls.NdState.applyNud
    dsimp only
    split
    · rfl
    · split <;> split <;> rfl
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · nodup_same h
      · nodup_same h
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      split
      · nodup_same h
      · nodup_same h
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> nodup_same h
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> nodup_same h
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> nodup_same h
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    nodup_same h
  | collectDest _ =>
    subst hstep
    nodup_same h
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    nodup_same h
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    nodup_same h
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hages := hstep.ages
    obtain rfl := hstep.next
    obtain ⟨rfl, -⟩ := hages
    exact h.sub (ages_sublist _ _)
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · nodup_same h
      · nodup_same h
    | withdraw _ =>
      subst hstep
      nodup_same h
  | request t _ _ _ =>
    obtain ⟨-, m, -, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨hallow, -, nonce, -, -, rfl⟩
    · nodup_same h
    · exact nodup_allowed h hallow
  | confirm t cf =>
    obtain ⟨-, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · nodup_same h
    · nodup_same h
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hstep
    exact h
  | deviceRefusedSend _ _ _ =>
    subst hstep
    exact h
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs t a =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep
      obtain ⟨d, m, hstep⟩ := hstep
      obtain rfl := hstep.next
      nodup_same h
    | keep => subst hstep; exact h
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_ownNodup hstep h
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    nodup_same h
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact h
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_ownNodup {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {l : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) : OwnNodup q.nd := by
  induction hruns with
  | nil h => subst h; exact List.nodup_nil
  | snoc _ hstep ih => exact step_ownNodup hstep ih

end LinkLayerProgress
