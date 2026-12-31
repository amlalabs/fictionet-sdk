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

/-- Owed solicitations match their entry's state, and every un-owed INCOMPLETE or PROBE entry has
its timer no later than its three-`RetransTimer` base. -/
structure NsKind (n : _root_.Link.Calls.NdState) : Prop where
  kind : ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete)) ∨
    (act = .unicastNs ∧ (n.cache a).any (·.reach == .probe))
  unsendable : ∀ a en, n.cache a = some en → (en.reach = .incomplete ∨ en.reach = .probe) →
    (a, .multicastNs) ∉ n.owedNs → (a, .unicastNs) ∉ n.owedNs →
    n.since a ≤ n.unsendableBase a

/-- The frame: same owed solicitations, cache, timer, and base fields. -/
theorem NsKind.frame {n n' : _root_.Link.Calls.NdState} (h : NsKind n)
    (ho : n'.owedNs = n.owedNs) (hc : n'.cache = n.cache)
    (hs : n'.since = n.since := by rfl) (he : n'.entered = n.entered := by rfl)
    (hse : n'.sent = n.sent := by rfl) (ht : n'.nsTimes = n.nsTimes := by rfl) : NsKind n' where
  kind a act hp := by rw [hc]; exact h.kind a act (ho ▸ hp)
  unsendable a en hca hr hnm hnu := by
    rw [hc] at hca; rw [ho] at hnm hnu
    have hbase : n'.unsendableBase a = n.unsendableBase a := by
      unfold _root_.Link.Calls.NdState.unsendableBase; rw [hse, ht, he]
    rw [hs, hbase]
    exact h.unsendable a en hca hr hnm hnu

theorem nsKind_init {n : _root_.Link.Calls.NdState} (h : n.owedNs = [])
    (hc : ∀ a, n.cache a = none) : NsKind n where
  kind a act hp := by rw [h] at hp; cases hp
  unsendable a en hca := by rw [hc] at hca; cases hca

/-! ## The changes to the Neighbor Discovery state -/

theorem nsKind_setEntry {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (e : Option Entry) (cf : Bool)
    (hcf : cf = true → e.any (·.reach == .reachable) = true := by intro h; cases h) :
    NsKind (n.setEntry t a e cf) where
  kind b act hp := by
    dsimp only [_root_.Link.Calls.NdState.setEntry] at hp ⊢
    rw [List.mem_filter] at hp
    obtain ⟨hp, hk⟩ := hp
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte] at hk ⊢
      cases act <;> simp_all
    · simp only [hb, ↓reduceIte]
      exact h.kind b act hp
  unsendable b en hca hr hnm hnu := by
    dsimp only [_root_.Link.Calls.NdState.setEntry] at hca hnm hnu ⊢
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte] at hca ⊢
      subst hca
      by_cases hmv : (n.cache b).map (·.reach) ≠ (some en).map (·.reach)
      · have hmd : decide ((n.cache b).map (·.reach) ≠ (some en).map (·.reach)) = true := decide_eq_true hmv
        simp only [_root_.Link.Calls.NdState.unsendableBase, eq_self, true_and, hmd, Bool.true_or, ↓reduceIte,
          Nat.lt_irrefl]
        exact Nat.le_refl t
      · have hmd : decide ((n.cache b).map (·.reach) ≠ (some en).map (·.reach)) = false := decide_eq_false hmv
        have hcf_f : cf = false := by
          cases hc : cf with
          | false => rfl
          | true =>
            have hreach := hcf hc
            simp only [Option.any_some, beq_iff_eq] at hreach
            rcases hr with hr | hr <;> rw [hreach] at hr <;> cases hr
        simp only [_root_.Link.Calls.NdState.unsendableBase, eq_self, true_and, hmd, hcf_f, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte]
        cases hcb : n.cache b with
        | none => simp [hcb] at hmv
        | some en0 =>
          have hreq : en0.reach = en.reach := by
            have := Classical.not_not.mp hmv; simp [hcb] at this; exact this
          refine h.unsendable b en0 hcb (hreq ▸ hr) ?_ ?_
          · intro hm; apply hnm; rw [List.mem_filter]; refine ⟨hm, ?_⟩
            rcases h.kind b .multicastNs hm with ⟨-, hi⟩ | ⟨hc, -⟩
            · simp [hcb] at hi; simp [← hreq, hi]
            · cases hc
          · intro hu; apply hnu; rw [List.mem_filter]; refine ⟨hu, ?_⟩
            rcases h.kind b .unicastNs hu with ⟨hc, -⟩ | ⟨-, hi⟩
            · cases hc
            · simp [hcb] at hi; simp [← hreq, hi]
    · simp only [hb, ↓reduceIte, false_and, _root_.Link.Calls.NdState.unsendableBase] at hca ⊢
      refine h.unsendable b en hca hr ?_ ?_
      · intro hm; apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hb]⟩
      · intro hu; apply hnu; rw [List.mem_filter]; exact ⟨hu, by simp [hb]⟩

theorem nsKind_act {n : _root_.Link.Calls.NdState} (h : NsKind n) {a : Ip6} {acts : List Action}
    {cap : Option Nat}
    (hk : ∀ x ∈ acts, (x == .multicastNs || x == .unicastNs) = true →
      (x = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete) = true) ∨
      (x = .unicastNs ∧ (n.cache a).any (·.reach == .probe) = true)) :
    NsKind (n.act a acts cap) where
  kind b act hp := by
    dsimp only [_root_.Link.Calls.NdState.act] at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · exact h.kind b act hp
    · obtain ⟨x, hx, heq⟩ := List.mem_map.mp hp
      rw [List.mem_filter] at hx
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      rw [← h1, ← h2]
      exact hk x hx.1 hx.2
  unsendable b en hca hr hnm hnu :=
    h.unsendable b en hca hr (fun hm => hnm (List.mem_append_left _ hm))
      (fun hu => hnu (List.mem_append_left _ hu))

/-- An entry set to a `nudStep`-like result, then its owed actions. -/
theorem nsKind_entry_act {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (cf : Bool) (cap : Option Nat) {r : Option Entry × List Action} (hr : NudKind r)
    (hcf : cf = true → r.1.any (·.reach == .reachable) = true := by intro h; cases h) :
    NsKind ((n.setEntry t a r.1 cf).act a r.2 cap) := by
  refine nsKind_act (nsKind_setEntry h t a r.1 cf hcf) fun x hx hns => ?_
  have hc : (n.setEntry t a r.1 cf).cache a = r.1 := by
    simp [_root_.Link.Calls.NdState.setEntry]
  rw [hc]
  exact hr x hx hns

theorem nsKind_observed_act {n : _root_.Link.Calls.NdState} (h : NsKind n) (t : Nat) (a : Ip6)
    (cf : Bool) (cap : Option Nat) {r : Option Entry × List Action} (hr : NudKind r)
    (hcf : cf = true → r.1.any (·.reach == .reachable) = true := by intro h; cases h) :
    NsKind ((n.setObservedEntry t a r.1 cf).act a r.2 cap) :=
  (nsKind_entry_act h t a cf cap hr hcf).frame rfl rfl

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
  · exact nsKind_init (by simp_all) (by intro _; simp_all)
  · exact hn.frame (by simp_all) (by simp_all)

theorem nsKind_setTest {n : _root_.Link.Calls.NdState} (h : NsKind n) (a : Ip6) (d : Dad) :
    NsKind (n.setTest a d) :=
  h.frame rfl rfl

theorem nsKind_applyNud {n : _root_.Link.Calls.NdState} (h : NsKind n) (cap : Option Nat)
    (t : Nat) (a : Ip6) (ev : Event) : NsKind (n.applyNud cap t a ev) := by
  have hu := nsKind_entry_act h t a false cap (nudStep_kind (n.cache a) ev)
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  split
  · exact h
  · cases ev with
    | retransTimeout k =>
      dsimp only
      have hstamp : NsKind { (n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
            (nudStep (n.cache a) (.retransTimeout k)).2 cap with
          since := fun x => if x = a then t else
            ((n.setEntry t a (nudStep (n.cache a) (.retransTimeout k)).1 false).act a
              (nudStep (n.cache a) (.retransTimeout k)).2 cap).since x } :=
        { kind := hu.kind
          unsendable := fun b en hca hr hnm hnu => by
            by_cases hb : b = a
            · subst hb
              have hca' : (nudStep (n.cache b) (.retransTimeout k)).1 = some en := by
                simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hca
              rcases nudStep_retrans_owes (n.cache b) k en hca' hr with ⟨-, hm⟩ | ⟨-, hu'⟩
              · exfalso; apply hnm; apply List.mem_append_right
                rw [List.mem_map]; exact ⟨.multicastNs, List.mem_filter.mpr ⟨hm, rfl⟩, rfl⟩
              · exfalso; apply hnu; apply List.mem_append_right
                rw [List.mem_map]; exact ⟨.unicastNs, List.mem_filter.mpr ⟨hu', rfl⟩, rfl⟩
            · simp only [hb, ↓reduceIte]
              exact hu.unsendable b en hca hr hnm hnu }
      split <;> exact hstamp.frame rfl rfl
    | send _ | upperConfirm | reachableTimeout | delayTimeout | linkFailure =>
      dsimp only; split <;> exact hu.frame rfl rfl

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
          exact (nsKind_observed_act hn t target _ none (naUpdate_kind _ _ _ _ _)
            (fun hc => (Bool.and_eq_true _ _ ▸ hc).2)).frame rfl rfl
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
    refine ⟨fun a act' hp => h.kind a act' (List.mem_of_mem_erase hp), fun a en hca hr hnm hnu => ?_⟩
    dsimp only [_root_.Link.Calls.NdState.unsendableBase] at hca hnm hnu ⊢
    by_cases hta : a = target
    · subst hta; simp
    · simp only [hta, ↓reduceIte]
      refine h.unsendable a en hca hr ?_ ?_
      · intro hm; exact hnm ((List.mem_erase_of_ne (fun e => hta (Prod.mk.inj e).1)).mpr hm)
      · intro hu; exact hnu ((List.mem_erase_of_ne (fun e => hta (Prod.mk.inj e).1)).mpr hu)
  | nsUnsendable t target act =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmem := hstep.owed
    obtain rfl := hstep.next
    refine ⟨h.kind, fun a en hca hr hnm hnu => ?_⟩
    dsimp only [_root_.Link.Calls.NdState.unsendableBase] at hca hnm hnu ⊢
    by_cases hta : a = target
    · subst hta
      rcases h.kind a act hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd hmem hnm
      · exact absurd hmem hnu
    · simp only [hta, ↓reduceIte]
      exact h.unsendable a en hca hr hnm hnu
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
    kind_same (nsKind_applyNud h _ t a ev)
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
      · exact (nsKind_entry_act h t hop false none (nudStep_kind _ _)).frame rfl rfl
      · exact (nsKind_entry_act h t hop false none (nudStep_kind _ _)).frame rfl rfl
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
    | peer | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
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
    · kind_same (nsKind_observed_act h t a _ none (nudStep_kind (q.nd.cache a) (Confirm.event cf)) (fun hc => hc))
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
  | nil h => subst h; exact nsKind_init rfl (fun _ => rfl)
  | snoc _ hstep ih => exact step_nsKind hstep ih

end LinkLayerProgress
