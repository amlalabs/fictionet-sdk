import RfcFormLinkCalls.Routers
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station
import LinkLayer.Lemmas.Progress.NudActs

/-! # Owed solicitations match their entry's state

`NsKind n`: every owed multicast solicitation is for an INCOMPLETE entry and
every owed unicast one for a PROBE entry. Every step keeps it: `setEntry`
drops the owed solicitations that no longer match the entry it sets, and the
solicitations `act` owes are the ones `nudStep` gives with the entry it
leaves. -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

def NsKind (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete)) ∨
    (act = .unicastNs ∧ (n.cache a).any (·.reach == .probe))

/-- The frame: fewer owed solicitations over the same cache. -/
theorem NsKind.sub {n n' : _root_.Link.Calls.NdState} (h : NsKind n)
    (ho : ∀ p ∈ n'.owedNs, p ∈ n.owedNs) (hc : n'.cache = n.cache) : NsKind n' := by
  intro a act hp
  rw [hc]
  exact h a act (ho _ hp)

theorem NsKind.frame {n n' : _root_.Link.Calls.NdState} (h : NsKind n)
    (ho : n'.owedNs = n.owedNs) (hc : n'.cache = n.cache) : NsKind n' :=
  h.sub (fun _ hp => ho ▸ hp) hc

theorem nsKind_nil {n : _root_.Link.Calls.NdState} (h : n.owedNs = []) : NsKind n := by
  intro a act hp
  rw [h] at hp
  cases hp

/-! ## The changes to the Neighbor Discovery state -/

theorem nsKind_setEntry {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (e : Option Entry) (cf : Bool) : NsKind (n.setEntry t a e cf) := by
  intro b act hp
  dsimp only [_root_.Link.Calls.NdState.setEntry] at hp ⊢
  rw [List.mem_filter] at hp
  obtain ⟨hp, hk⟩ := hp
  by_cases hb : b = a
  · subst hb
    simp only [↓reduceIte] at hk ⊢
    cases act <;> simp_all
  · simp only [hb, ↓reduceIte]
    exact h b act hp

theorem nsKind_act {n : _root_.Link.Calls.NdState} (h : NsKind n) {a : Ip6} {acts : List Action}
    {cap : Option Nat}
    (hk : ∀ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true →
      (x = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete) = true) ∨
      (x = .unicastNs ∧ (n.cache a).any (·.reach == .probe) = true)) :
    NsKind (n.act a acts cap) := by
  intro b act hp
  dsimp only [_root_.Link.Calls.NdState.act] at hp ⊢
  rcases List.mem_append.mp hp with hp | hp
  · exact h b act hp
  · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hp
    rw [List.mem_filter] at hx
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [← h1, ← h2]
    exact hk x hx.1 hx.2

/-- An entry set to a `nudStep`-like result, then its owed actions. -/
theorem nsKind_entry_act {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (cf : Bool) (cap : Option Nat) {r : Option Entry × List Action} (hr : NudKind r) :
    NsKind ((n.setEntry t a r.1 cf).act a r.2 cap) := by
  refine nsKind_act (nsKind_setEntry h t a r.1 cf) fun x hx hns => ?_
  have hc : (n.setEntry t a r.1 cf).cache a = r.1 := by
    simp [_root_.Link.Calls.NdState.setEntry]
  rw [hc]
  exact hr x hx hns

theorem nsKind_observed_act {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (cf : Bool) (cap : Option Nat) {r : Option Entry × List Action} (hr : NudKind r) :
    NsKind ((n.setObservedEntry t a r.1 cf).act a r.2 cap) :=
  (nsKind_entry_act h t a cf cap hr).frame rfl rfl

theorem nsKind_observe {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (e : Option Entry) (d : Bool) : NsKind (n.observe t a e d) := by
  unfold _root_.Link.Calls.NdState.observe
  split
  · exact h
  · exact (nsKind_setEntry h t a e false).frame rfl rfl

theorem nsKind_ends {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : Ip6} {v : DadVerdict} (hn : NsKind n) (h : n.Ends c a v n') : NsKind n' := by
  obtain ⟨own', reports, -, rfl⟩ := h
  split
  · exact nsKind_nil (by simp_all)
  · exact hn.frame (by simp_all) (by simp_all)

theorem nsKind_setTest {n : _root_.Link.Calls.NdState} (h : NsKind n) (a : Ip6) (d : Dad) :
    NsKind (n.setTest a d) :=
  h.frame rfl rfl

theorem nsKind_applyNud {n : _root_.Link.Calls.NdState} (h : NsKind n) (cap : Option Nat)
    (hold t : Nat) (a : Ip6) (ev : Event) : NsKind (n.applyNud cap hold t a ev) := by
  have hu := nsKind_entry_act h t a false cap (nudStep_kind (n.cache a) ev)
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  split
  · exact h
  · split <;> split <;> exact hu.frame rfl rfl

theorem nsKind_accepts {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {t : Nat} {ip : IpFields} {icmp : List UInt8} {body : Body} {os : List Option'} {declined : Bool}
    (hn : NsKind n) {selected : Option Ip6}
    (h : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) : NsKind n' := by
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    split at h
    · split at h
      · exact h.elim
      · split at h
        · split at h
          · rw [h]; exact hn
          · exact nsKind_ends hn h
        · split at h
          · rw [h]; exact nsKind_setTest hn _ _
          · exact nsKind_ends (nsKind_setTest hn _ _) h
    · split at h
      · obtain ⟨-, h⟩ := h
        have hob := nsKind_observe hn t ip.src
          (nsLearn ip.src (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
        split at h
        · split at h
          · rw [h]; exact hob.frame rfl rfl
          · split at h
            · rw [h]; exact hob.frame rfl rfl
            · rw [h]; exact hob
        · rw [h]; exact hob.frame rfl rfl
      · split at h
        · exact h.elim
        · rw [h]; exact hn
  | na router solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · split at h
      · exact nsKind_ends hn h
      · split at h
        · rw [h]; exact hn
        · obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged h; rw [h]
          exact nsKind_observed_act hn t target _ none (naUpdate_kind _ _ _ _ _)
  | ra hop a b lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨sample, vars', -, -, -, h⟩ := h
    have hob := nsKind_observe hn t ip.src
      (raLearn (_root_.Link.Calls.slla os) (n.cache ip.src)) declined
    rcases h with ⟨-, -, -, -, h⟩ | ⟨-, -, h⟩ <;>
      (obtain ⟨_, _, h⟩ := _root_.Link.Calls.NdState.eq_of_tellIf h; rw [h]; exact hob.frame rfl rfl)
  | redirect target destination =>
    simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at h
    obtain ⟨-, h⟩ := h
    rw [h]
    exact (nsKind_observe hn t target _ declined).frame rfl rfl
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at h
    split at h
    · exact h.elim
    · rw [h]; exact hn

/-! ## Steps -/

/-- Closes a step whose next state keeps the owed solicitations and the cache. -/
macro "kind_same" h:term : tactic => `(tactic| exact ($h).frame rfl rfl)

theorem step_nsKind {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (h : NsKind q.nd) : NsKind q'.nd := by
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep
    obtain rfl := hstep.next
    exact h
  | deferred t =>
    obtain ⟨-, m, -, src, -, rfl⟩ := hstep
    kind_same h
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := hstep
    kind_same h
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    kind_same h
  | nd _ _ t _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard =>
      obtain rfl := hstep.discard_next
      kind_same h
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      kind_same (nsKind_accepts h hacc)
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | dropUnresolvedNa t _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | expireUnresolvedAnycastNa t _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | ns t target act _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    exact h.sub (fun _ hp => List.mem_of_mem_erase hp) rfl
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | nsEnds t _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep
    obtain ⟨m, en, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same (nsKind_setEntry h t _ _ false)
  | dadNs t _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | dadEnd t _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    have hends := hstep.ends
    obtain rfl := hstep.next
    kind_same (nsKind_ends h hends)
  | rs t _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | nud t a ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    kind_same (nsKind_applyNud h _ _ t a ev)
  | resolve t a =>
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same (nsKind_entry_act h t a false none (nudStep_kind none (.send (q.nd.routers a).isSome)))
  | send6 t f hop r w =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest
      subst hrest
      split
      · kind_same h
      · kind_same h
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨en, m', -, -, -, -, rfl⟩ := hrest
      split
      · exact nsKind_entry_act (h.frame rfl rfl) t hop false none (nudStep_kind _ _)
      · exact nsKind_entry_act (h.frame rfl rfl) t hop false none (nudStep_kind _ _)
  | collect t _ =>
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same (nsKind_setEntry h t _ _ false)
  | evict t cl a =>
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hb := hstep.body
    cases cl with
    | peer =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · kind_same (nsKind_setEntry h t a none false)
      · kind_same h
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · kind_same (nsKind_setEntry h t a none false)
      · kind_same (nsKind_setEntry h t a none false)
      · kind_same h
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · kind_same (nsKind_setEntry h t a none false)
      · kind_same (nsKind_setEntry h t a none false)
      · kind_same h
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨_, _, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | collectDest _ =>
    subst hstep
    kind_same h
  | collectRouter t _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    kind_same h
  | routerExpires t _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨d, m, hstep⟩ := hstep
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    kind_same h
  | age t _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain rfl := hstep.next
    kind_same h
  | address4 rq =>
    cases rq with
    | install _ =>
      subst hstep
      split
      · kind_same h
      · kind_same h
    | withdraw _ =>
      subst hstep
      kind_same h
  | request t _ _ _ =>
    obtain ⟨-, m, -, hdisj⟩ := hstep
    rcases hdisj with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩
    · kind_same h
    · kind_same h
  | confirm t cf =>
    obtain ⟨-, m, -, hrest⟩ := hstep
    rcases hrest with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · kind_same (nsKind_observed_act h t a _ none (nudStep_kind (q.nd.cache a) (Confirm.event cf)))
    · kind_same h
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
      kind_same h
    | keep => subst hstep; exact h
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_nsKind hstep h
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep
    kind_same h
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := hstep
    exact h
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_nsKind {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {l : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) : NsKind q.nd := by
  induction hruns with
  | nil h => subst h; exact nsKind_nil rfl
  | snoc _ hstep ih => exact step_nsKind hstep ih

end LinkLayerProgress
