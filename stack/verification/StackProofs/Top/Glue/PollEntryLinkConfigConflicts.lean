import StackProofs.Top.Glue.PollEntryLinkConfigNative
import LinkLayer.Top.Form.Station
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs

/-! # Exact static constructor conflicts for direct Link configuration (Lane 10a part 2)

Proves the four exact impossibility theorems against the frozen static
`_root_.Link.Calls.rfc c` and `StateInv c` models:
1. `static_rfc_excludes_direct_address4`: changing `addrs4` without Link-to-IP
   call/answer events contradicts `Kept`.
2. `static_rfc_excludes_direct_request6_install`: adding a fresh IPv6 own
   address without Link-to-IP call/answer events contradicts `Kept`.
3. `static_config_excludes_broadcast_change`: no single fixed `Config` satisfies
   `StateInv` across a live directed-broadcast flip (such as `native_broadcast_change_witness`).
4. `static_stateInv_broadcast_clear_conflicts`: leaving `q.failed4` or
   `q.arp.asked` unfiltered across `Link.set_ipv4_broadcasts` contradicts
   `StateInv.nb_arp_cooldown` / `StateInv.asked_bound` on newly-broadcast rows. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

private theorem step_addrs4_eq_of_above_nil {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (ha : (_root_.Link.Calls.rfc c).above e = []) :
    q'.addrs4 = q.addrs4 := by
  cases e with
  | address4 _ | send6 _ _ _ _ _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha
  | station _ => obtain ⟨_, _, -, -, rfl, -⟩ := hstep; rfl
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := hstep; rfl
  | tick _ => obtain ⟨-, _, -, rfl⟩ := hstep; rfl
  | arpResolutionFailed _ => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hstep; rfl
  | nd _ _ _ _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep; have hrest := hstep.outcome
    cases out with
    | discard => obtain rfl := hstep.discard_next; rfl
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; rfl
    | routerRedirect => cases hrest
  | na _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | dropUnresolvedNa _ _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | expireUnresolvedAnycastNa _ _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | ns _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | dadNs _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | dadEnd _ _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | rs _ _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | nud _ _ _ _ =>
    replace hstep := LinkStep.nud_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud; rfl
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | evict _ claim _ =>
    replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hbody := hstep.body
    cases claim with
    | peer => obtain ⟨_, _, _, _, _, rfl⟩ := hbody; rfl
    | send => rcases hbody with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    | router => rcases hbody with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | collectDest _ => subst hstep; rfl
  | collectRouter _ _ _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; rfl
  | routerExpires _ _ _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; rfl
  | age _ _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hstep; rfl
    | reply _ _ => replace hstep := LinkStepOwn.reply_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
    | request _ _ _ _ _ => replace hstep := LinkStepOwn.request_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
    | na _ _ _ _ _ _ _ _ => replace hstep := LinkStepOwn.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
    | ns _ _ _ _ _ _ _ _ => replace hstep := LinkStepOwn.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
    | dadNs _ _ => replace hstep := LinkStepOwn.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
    | rs _ _ _ _ _ _ => replace hstep := LinkStepOwn.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; rfl
  | deferred _ => obtain ⟨-, _, -, _, -, rfl⟩ := hstep; rfl
  | up _ _ => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep; rfl
  | bareIpIn _ _ => obtain ⟨-, rfl, -⟩ := hstep; rfl

/-- **Constructor Conflict 1 (direct `address4`):** In the frozen static
`_root_.Link.Calls.rfc c`, any event sequence changing `q.addrs4` must contain
`.address4 rq`, which emits nonempty `above` (and `up`), contradicting `Kept`
at unchanged Link-to-IP history `h`. -/
theorem static_rfc_excludes_direct_address4 {c : _root_.Link.Calls.Config}
    {l es : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    {q q' : _root_.Link.Calls.State}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (hes : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hchg : q'.addrs4 ≠ q.addrs4) :
    ¬ Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ es) h := by
  intro hkept'
  have haNil : es.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    have h1 := hkept.above; have h2 := hkept'.above
    rw [List.flatMap_append, h1] at h2
    have hlen := congrArg List.length h2
    simp only [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hSame : ∀ {es q'}, Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' →
      es.flatMap (_root_.Link.Calls.rfc c).above = [] → q'.addrs4 = q.addrs4 := by
    intro es' q'' hrun
    induction hrun with
    | nil h0 => intro _; subst h0; rfl
    | @snoc log _ _ e _ hstep ih =>
      intro hflat
      rw [List.flatMap_append, List.append_eq_nil_iff] at hflat
      exact (step_addrs4_eq_of_above_nil hstep (by simpa using hflat.2)).trans (ih hflat.1)
  exact hchg (hSame hes haNil)

private theorem ends_own_sub {c : _root_.Link.Calls.Config}
    {n n' : _root_.Link.Calls.NdState} {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict}
    (he : n.Ends c a v n') :
    ∀ addr ∈ n'.own.map (·.address), addr ∈ n.own.map (·.address) := by
  obtain ⟨own', reports, ⟨_, _, _, hmatch⟩, rfl⟩ := he
  intro addr hmem; rw [List.mem_map] at hmem ⊢
  obtain ⟨o, ho, rfl⟩ := hmem
  have ho' : o ∈ own' := by split at ho; exact (List.mem_filter.mp ho).1; exact ho
  cases v with
  | pending => rw [hmatch] at ho'; exact ⟨o, ho', rfl⟩
  | unique =>
    rw [hmatch, List.mem_map] at ho'; obtain ⟨o0, ho0, rfl⟩ := ho'
    exact ⟨o0, ho0, by split <;> rfl⟩
  | duplicate => rw [hmatch] at ho'; exact ⟨o, (List.mem_filter.mp ho').1, rfl⟩

private theorem setTest_own_sub (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6)
    (d : _root_.Link.Nd.Host.Dad) :
    ∀ addr ∈ (n.setTest a d).own.map (·.address), addr ∈ n.own.map (·.address) := by
  intro addr hmem; rw [List.mem_map] at hmem ⊢
  obtain ⟨o, ho, rfl⟩ := hmem
  simp only [_root_.Link.Calls.NdState.setTest, List.mem_map] at ho
  obtain ⟨o0, ho0, rfl⟩ := ho
  exact ⟨o0, ho0, by split; cases o0.status <;> rfl; rfl⟩

private theorem tell_own_eq (n : _root_.Link.Calls.NdState) (cap : Option Nat)
    (d : Option _root_.Link.Nd.Ip6) : (n.tell cap d).own = n.own := by
  unfold _root_.Link.Calls.NdState.tell; split <;> rfl

private theorem routersChanged_own_eq {n n' : _root_.Link.Calls.NdState} {cap : Option Nat}
    {d : Option _root_.Link.Nd.Ip6} (h : n.RoutersChanged cap d n') : n'.own = n.own := by
  obtain ⟨-, rfl⟩ := h; split; rfl; exact tell_own_eq _ _ _

private theorem applyNud_own_eq (n : _root_.Link.Calls.NdState) (cap : Option Nat) (hold t : Nat)
    (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event) :
    (n.applyNud cap hold t a ev).own = n.own := by
  unfold _root_.Link.Calls.NdState.applyNud; dsimp only
  split
  · rfl
  · split <;> cases ev <;> rfl

private theorem step_own_sub_of_above_nil {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (ha : (_root_.Link.Calls.rfc c).above e = []) :
    ∀ addr ∈ q'.nd.own.map (·.address), addr ∈ q.nd.own.map (·.address) := by
  cases e with
  | address4 _ | send6 _ _ _ _ _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha
  | station _ => obtain ⟨_, _, -, -, rfl, -⟩ := hstep; exact fun _ h => h
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := hstep; exact fun _ h => h
  | tick _ => obtain ⟨-, _, -, rfl⟩ := hstep; exact fun _ h => h
  | arpResolutionFailed _ => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hstep; exact fun _ h => h
  | nd _ _ _ _ _ out _ _ =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep; have hrest := hstep.outcome
    cases out with
    | discard => obtain rfl := hstep.discard_next; exact fun _ h => h
    | routerRedirect => cases hrest
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      show ∀ addr ∈ n'.own.map (·.address), addr ∈ q.nd.own.map (·.address)
      cases body with
      | rs =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        split at hacc; exact hacc.elim; subst hacc; exact fun _ h => h
      | redirect _ _ => obtain ⟨-, rfl⟩ := hacc; simp
      | ra _ _ _ _ _ _ =>
        obtain ⟨_, _, -, -, -, hdisj⟩ := hacc
        rcases hdisj with ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> (split <;> simp)
      | na _ _ _ _ =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        split at hacc; exact hacc.elim
        split at hacc
        · exact ends_own_sub hacc
        · split at hacc
          · subst hacc; exact fun _ h => h
          · split at hacc
            · intro addr hmem; rw [routersChanged_own_eq hacc] at hmem; exact hmem
            · subst hacc; exact fun _ h => h
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        split at hacc
        · split at hacc; exact hacc.elim
          split at hacc
          · split at hacc; subst hacc; exact fun _ h => h; exact ends_own_sub hacc
          · split at hacc
            · subst hacc; exact setTest_own_sub q.nd target _
            · exact fun addr h => setTest_own_sub q.nd target _ addr (ends_own_sub hacc addr h)
        · split at hacc
          · obtain ⟨-, hbody⟩ := hacc
            split at hbody
            · split at hbody
              · subst hbody; simp
              · split at hbody <;> (subst hbody; simp)
            · subst hbody; simp
          · split at hacc; exact hacc.elim; subst hacc; exact fun _ h => h
  | na _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | dropUnresolvedNa _ _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | expireUnresolvedAnycastNa _ _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | retargetNa _ _ =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | ns _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | dadNs _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next
    exact setTest_own_sub q.nd _ _
  | dadEnd _ _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep
    have hend := hstep.ends; obtain rfl := hstep.next
    dsimp only; exact ends_own_sub hend
  | rs _ _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | nud _ _ _ _ =>
    replace hstep := LinkStep.nud_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    intro addr hmem; simpa [applyNud_own_eq] using hmem
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | evict _ claim _ =>
    replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; have hbody := hstep.body
    cases claim with
    | peer => obtain ⟨_, _, _, _, _, rfl⟩ := hbody; exact fun _ h => h
    | send => rcases hbody with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact fun _ h => h
    | router => rcases hbody with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun _ h => h
  | collectDest _ => subst hstep; exact fun _ h => h
  | collectRouter _ _ _ =>
    obtain ⟨-, -, _, -, _, hrc, rfl⟩ := hstep
    intro addr hmem; rw [routersChanged_own_eq hrc] at hmem; exact hmem
  | routerExpires _ _ _ =>
    obtain ⟨-, _, -, -, _, -, _, hrc, rfl⟩ := hstep
    intro addr hmem; rw [routersChanged_own_eq hrc] at hmem; exact hmem
  | age _ own' _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep
    have hown' := hstep.ages.1; obtain rfl := hstep.next
    intro addr hmem; rw [hown', List.mem_map] at hmem
    obtain ⟨o, ho, rfl⟩ := hmem; rw [List.mem_filterMap] at ho
    obtain ⟨o0, ho0, hage⟩ := ho; rw [List.mem_map]
    refine ⟨o0, ho0, ?_⟩
    unfold _root_.Link.Nd.Host.age at hage; split at hage <;> simp_all <;> (subst hage; rfl)
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hstep; exact fun _ h => h
    | reply _ _ => replace hstep := LinkStepOwn.reply_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
    | request _ _ _ _ _ => replace hstep := LinkStepOwn.request_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
    | na _ _ _ _ _ _ _ _ => replace hstep := LinkStepOwn.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
    | ns _ _ _ _ _ _ _ _ => replace hstep := LinkStepOwn.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
    | dadNs _ _ => replace hstep := LinkStepOwn.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
    | rs _ _ _ _ _ _ => replace hstep := LinkStepOwn.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact fun _ h => h
  | deferred _ => obtain ⟨-, _, -, _, -, rfl⟩ := hstep; exact fun _ h => h
  | up _ _ =>
    obtain ⟨_, _, -, hif⟩ := hstep
    split at hif
    · obtain ⟨-, rfl⟩ := hif
      intro addr hmem; split at hmem; exact hmem; rwa [tell_own_eq] at hmem
    · subst hif; exact fun _ h => h
  | bareIpIn _ _ => obtain ⟨-, rfl, -⟩ := hstep; exact fun _ h => h

/-- **Constructor Conflict 2 (direct `request6` install):** In the frozen static
`_root_.Link.Calls.rfc c`, no event sequence with empty `above` can add a fresh
IPv6 address to `q.nd.own`; any such extension contradicts `Kept` at unchanged `h`. -/
theorem static_rfc_excludes_direct_request6_install {c : _root_.Link.Calls.Config}
    {l es : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    {q q' : _root_.Link.Calls.State} {addr : _root_.Link.Nd.Ip6}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (hes : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hFresh : addr ∉ q.nd.own.map (·.address))
    (hAdded : addr ∈ q'.nd.own.map (·.address)) :
    ¬ Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ es) h := by
  intro hkept'
  have haNil : es.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    have h1 := hkept.above; have h2 := hkept'.above
    rw [List.flatMap_append, h1] at h2
    have hlen := congrArg List.length h2
    simp only [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hSub : ∀ {es q'}, Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' →
      es.flatMap (_root_.Link.Calls.rfc c).above = [] →
      ∀ a ∈ q'.nd.own.map (·.address), a ∈ q.nd.own.map (·.address) := by
    intro es' q'' hrun
    induction hrun with
    | nil h0 => intro _ a ha; subst h0; exact ha
    | @snoc log _ _ e _ hstep ih =>
      intro hflat a ha
      rw [List.flatMap_append, List.append_eq_nil_iff] at hflat
      exact ih hflat.1 a (step_own_sub_of_above_nil hstep (by simpa using hflat.2) a ha)
  exact hFresh (hSub hes haNil addr hAdded)

/-- **Constructor Conflict 3 (fixed station broadcasts):** No single fixed
`c : _root_.Link.Calls.Config` can satisfy `StateInv c s q` and `StateInv c s' q'`
when an address `dir` with `(dir &&& 3#u32) = 3#u32` flips membership in
`linkLiveBroadcasts` (including `native_broadcast_change_witness`). -/
theorem static_config_excludes_broadcast_change {c : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {q q' : _root_.Link.Calls.State}
    {dir : U32} (hLow : (dir &&& 3#u32) = 3#u32)
    (hBefore : dir ∉ linkLiveBroadcasts s) (hAfter : dir ∈ linkLiveBroadcasts s')
    (hInv : StateInv c s q) :
    ¬ StateInv c s' q' := by
  intro hInv'
  exact hBefore ((hInv.station_broadcasts dir hLow).mp ((hInv'.station_broadcasts dir hLow).mpr hAfter))

/-- **Constructor Conflict 4 (broadcast-cleared ARP rows):** When
`Link.set_ipv4_broadcasts` clears a live neighbour row matching a newly added
directed broadcast `a`, keeping `q.failed4` unchanged breaks `StateInv.nb_arp_cooldown`
(for a live cooldown row), and keeping `q.arp.asked` unchanged breaks
`StateInv.asked_bound` (for a row with an ARP request within 1000 ms). -/
theorem static_stateInv_broadcast_clear_conflicts
    {c c' : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState}
    {q q' : _root_.Link.Calls.State} {bs : Slice U32}
    (hInv : StateInv c s q)
    (hrun : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s')
    (hInv' : StateInv c' s' q') :
    (∀ (a : U32) (expiry : Nat),
      Link.broadcast4 StackEffect.Tx.linkMem s' a = ok true →
      s.now.val < expiry →
      (bytes4 a, expiry) ∉ q'.failed4) ∧
    (∀ (a : U32) (t : Nat),
      Link.broadcast4 StackEffect.Tx.linkMem s' a = ok true →
      s.now.val < t + 1000 →
      (bytes4 a, t) ∉ q'.arp.asked) := by
  obtain ⟨_, hnow, _⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  obtain ⟨_, _, _, hPts, _, _⟩ := link_set_ipv4_broadcasts_live_native hrun
  have hNoNbEmpty : NO_NEIGHBOUR.kept = .Empty := by unfold NO_NEIGHBOUR; rfl
  have hNoNbUntil : NO_NEIGHBOUR.«until».val = 0 := by unfold NO_NEIGHBOUR; rfl
  constructor
  · intro a expiry hb hlt hmem
    have hlt' : s'.now.val < expiry := by rw [hnow]; exact hlt
    obtain ⟨row, hrow, _, haddr, huntil⟩ := (hInv'.nb_arp_cooldown a expiry hlt').mp hmem
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrow
    have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
    by_cases hltUsed : j < s.neighbours_used.val
    · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl
          (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address)
      cases r with
      | true =>
        have hClr := (hPts j hj8).1 hltUsed |>.1 hr
        rw [hClr] at hget; rw [← hget, hNoNbUntil] at huntil; omega
      | false =>
        have hKept := (hPts j hj8).1 hltUsed |>.2 hr
        have hOldAddr : (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address = a := by
          rw [← hKept, hget, haddr]
        rw [hOldAddr] at hr; exact Bool.noConfusion (Library.ok_inj (hr.symm.trans hb))
    · have hKept := (hPts j hj8).2 (Nat.le_of_not_lt hltUsed)
      have hOld : s.neighbours.val[j]? = some row := by
        rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact hj8), ← hKept, hget]
      have h0 := (hInv.nb_used_bound.2 j (Nat.le_of_not_lt hltUsed) hj8 row hOld).2
      have hv0 : row.«until».val = 0 := by rw [h0]; rfl
      omega
  · intro a t hb hlt hmem
    rcases hInv'.asked_bound (bytes4 a, t) hmem with ⟨row, hrow, hne, haddr, _, _, _⟩ | hge
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hrow
      have hj8 : j < 8 := by rw [s'.neighbours.property] at hj; exact hj
      have hAeq : row.address = a := bytes4_inj haddr
      by_cases hltUsed : j < s.neighbours_used.val
      · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
          (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s' s'.ipv4_broadcasts.to_slice rfl
            (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address)
        cases r with
        | true =>
          have hClr := (hPts j hj8).1 hltUsed |>.1 hr
          rw [hClr] at hget; exact hne (by rw [← hget]; exact hNoNbEmpty)
        | false =>
          have hKept := (hPts j hj8).1 hltUsed |>.2 hr
          have hOldAddr : (s.neighbours.val[j]'(by rw [s.neighbours.property]; exact hj8)).address = a := by
            rw [← hKept, hget, hAeq]
          rw [hOldAddr] at hr; exact Bool.noConfusion (Library.ok_inj (hr.symm.trans hb))
      · have hKept := (hPts j hj8).2 (Nat.le_of_not_lt hltUsed)
        have hOld : s.neighbours.val[j]? = some row := by
          rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; exact hj8), ← hKept, hget]
        exact hne (hInv.nb_used_bound.2 j (Nat.le_of_not_lt hltUsed) hj8 row hOld).1
    · rw [hnow] at hge; omega

#print axioms static_rfc_excludes_direct_address4
#print axioms static_rfc_excludes_direct_request6_install
#print axioms static_config_excludes_broadcast_change
#print axioms static_stateInv_broadcast_clear_conflicts

end StackGlue.Poll
