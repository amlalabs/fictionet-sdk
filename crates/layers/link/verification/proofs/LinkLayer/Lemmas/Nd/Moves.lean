import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own

/-! # What a step of Link does to its link addresses and what IP is told of its routers

A step learns no link address but one that a message it takes brings. What it owes IP stays owed. IP is told of the router the host selects now, or the router it was told of last is listed as
before (`Moves`). The one step that this leaves out hands a notice up (`step_moves`). -/

open Machines
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host
open _root_.Link.Calls (NdState Up Ev Step StepOwn pushOwedUp parametersUntold slla tlla)

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- The link address of `a` in the Neighbor Cache. -/
def linkOf (n : NdState) (a : Ip6) : Option Mac := (n.cache a).bind (·.linkAddr)

/-- The parameters among the notices. -/
def parametersIn (ups : List Up) : List StackBoundary.LinkParameters :=
  ups.filterMap fun | .parameters p => some p | _ => none

/-- The event takes a message that gives the link address `mac` for `a`. -/
def Brings (a : Ip6) (mac : Mac) : Ev → Prop
  | .nd _ _ _ ip _ (.accept body os) .. =>
    match body with
    | .na _ _ _ target | .redirect target _ => a = target ∧ tlla os = some mac
    | _ => a = ip.src ∧ slla os = some mac
  | _ => False

variable {c : _root_.Link.Calls.Config} {n n₁ n₂ n₃ : NdState} {a : Ip6} {d : Option Ip6} {cap : Option Nat} {t : Nat} {e : Ev}

/-- From `n₁` to `n₂` no link address but what the event brings is new, and IP is told of no other router. -/
structure Brought (e : Ev) (n₁ n₂ : NdState) : Prop where
  linked : ∀ a mac, linkOf n₂ a = some mac → linkOf n₁ a = some mac ∨ Brings a mac e
  owed : ∃ more, n₂.owedUp = n₁.owedUp ++ more ∧ parametersIn more = []
  told : n₂.routerTold = n₁.routerTold

/-- What IP is told in a step from `n₁` to `n₂`: nothing, and the router it was told of is listed if it was; or, after other
notices, of a router listed now, or that the parameters wait for a place. -/
def Tells (cap : Option Nat) (n₁ n₂ : NdState) : Prop :=
  ∃ more, parametersIn more = [] ∧
    ((n₂.owedUp = n₁.owedUp ++ more ∧ n₂.routerTold = n₁.routerTold ∧
        ∀ r, n₂.routerTold = some r → (n₁.routers r).isSome = true → (n₂.routers r).isSome = true) ∨
      (n₂.owedUp = n₁.owedUp ++ more ∧ n₂.routerTold = some parametersUntold ∧ cap.any (· ≤ n₂.owedUp.length) = true) ∨
      ∃ p, n₂.owedUp = n₁.owedUp ++ more ++ [.parameters p] ∧ p.router = n₂.routerTold.map (·.toList) ∧
        ∀ r, n₂.routerTold = some r → (n₂.routers r).isSome = true)

/-- What a step with the event `e` does. -/
structure Moves (cap : Option Nat) (e : Ev) (n₁ n₂ : NdState) : Prop where
  linked : ∀ a mac, linkOf n₂ a = some mac → linkOf n₁ a = some mac ∨ Brings a mac e
  tells : Tells cap n₁ n₂

theorem Brought.refl (n : NdState) : Brought e n n := ⟨fun _ _ => .inl, ⟨[], by simp, rfl⟩, rfl⟩

theorem Brought.trans (first : Brought e n₁ n₂) (next : Brought e n₂ n₃) : Brought e n₁ n₃ where
  linked a mac is := (next.linked a mac is).elim (first.linked a mac) .inr
  owed := by
    obtain ⟨m₁, is₁, no₁⟩ := first.owed
    obtain ⟨m₂, is₂, no₂⟩ := next.owed
    exact ⟨m₁ ++ m₂, by rw [is₂, is₁, List.append_assoc], by simp_all [parametersIn]⟩
  told := next.told.trans first.told

/-- Every router stays listed. -/
private theorem Brought.still (by_ : Brought e n₁ n₂) (stay : ∀ a, (n₁.routers a).isSome = true → (n₂.routers a).isSome = true) :
    Moves cap e n₁ n₂ :=
  ⟨by_.linked, let ⟨more, is, no⟩ := by_.owed; ⟨more, no, .inl ⟨is, by_.told, fun r _ => stay r⟩⟩⟩

private theorem Brought.same (by_ : Brought e n₁ n₂) (routers : n₂.routers = n₁.routers := by rfl) : Moves cap e n₁ n₂ :=
  by_.still fun _ => routers ▸ id

private theorem Brought.tell (by_ : Brought e n₁ n₂) (default : n₂.DefaultRouter d) : Moves cap e n₁ (n₂.tell cap d) := by
  obtain ⟨more, is, no⟩ := by_.owed
  unfold NdState.tell
  split
  next full => exact ⟨by_.linked, more, no, .inr (.inl ⟨is, rfl, full⟩)⟩
  · exact ⟨by_.linked, more, no, .inr (.inr ⟨_, by rw [is], rfl, fun r (same : d = some r) => (same ▸ default).1⟩)⟩

/-- IP is told of the router that the host selects. -/
theorem tell_tells (default : n.DefaultRouter d) : Tells cap n (n.tell cap d) :=
  ((Brought.refl (e := .tick 0) n).tell default).tells

private theorem Brought.changed (by_ : Brought e n₁ n₂) (change : n₂.RoutersChanged cap d n₃) : Moves cap e n₁ n₃ := by
  obtain ⟨default, rfl⟩ := change
  split
  next told =>
    obtain ⟨more, is, no⟩ := by_.owed
    exact ⟨by_.linked, more, no, .inl ⟨is, by_.told, fun r named _ => (told.trans named ▸ default).1⟩⟩
  · exact by_.tell default

/-- A new entry for `a`, whose link address it had or the event brings. -/
private theorem entry_brought {en : Option Entry} {sure : Bool}
    (from_ : ∀ mac, en.bind (·.linkAddr) = some mac → linkOf n a = some mac ∨ Brings a mac e) :
    Brought e n (n.setEntry t a en sure) :=
  { Brought.refl (e := e) n with
    linked := fun x mac is => by
      unfold linkOf NdState.setEntry at is
      dsimp only at is
      split at is
      next same => exact same ▸ from_ mac is
      · exact .inl is }

private theorem observe_brought {en : Option Entry} {declined : Bool}
    (from_ : ∀ mac, en.bind (·.linkAddr) = some mac → linkOf n a = some mac ∨ Brings a mac e) :
    Brought e n (n.observe t a en declined) := by
  cases declined
  · exact { entry_brought (t := t) (sure := false) from_ with }
  · exact .refl n

private theorem gone_brought (n : NdState) (t : Nat) (a : Ip6) : Brought e n (n.setEntry t a none false) :=
  entry_brought fun _ is => by cases is

/-- An event of Neighbor Unreachability Detection brings no link address. -/
private theorem nud_link (e : Option Entry) (ev : Event) (mac : Mac) (is : (nudStep e ev).1.bind (·.linkAddr) = some mac) :
    e.bind (·.linkAddr) = some mac := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases ev <;> simp_all [nudStep] <;> split at is <;> simp_all

private theorem nud_removes (en : Option Entry) (ev : Event) : (nudStep en ev).2.contains .removeRouter = false := by
  rcases en with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases ev <;> simp [nudStep] <;> split <;> simp

private theorem pushed (n : NdState) {extra : List Up} (no : parametersIn extra = []) :
    ∃ more, pushOwedUp cap n.owedUp extra = n.owedUp ++ more ∧ parametersIn more = [] := by
  unfold pushOwedUp
  split
  · exact ⟨[], by simp, rfl⟩
  · exact ⟨extra, rfl, no⟩

private theorem reports_none (reports : List StackBoundary.AddressReport) : parametersIn (reports.map .report) = [] := by
  simp [parametersIn]

/-- One more notice that a neighbor does not answer. -/
private theorem failed_brought (n : NdState) (a : Ip6) (silent m : Bool) :
    Brought e n { n with owedUp := n.owedUp ++ [Up.unreachable a.toList silent], missedDeadline := m } :=
  { Brought.refl n with owed := ⟨_, rfl, rfl⟩ }

private theorem act_brought (n : NdState) (a : Ip6) (acts : List Action) (cap : Option Nat) : Brought e n (n.act a acts cap) :=
  { Brought.refl n with owed := pushed n (by split <;> rfl) }

private theorem act_routers {acts : List Action} (no : acts.contains .removeRouter = false) :
    (n.act a acts cap).routers = n.routers := by
  simp only [NdState.act, no, Bool.false_eq_true, ↓reduceIte]

private theorem ends_moves {v : DadVerdict} (ends : n₁.Ends c a v n₂) : Moves cap e n₁ n₂ := by
  obtain ⟨_, reports, -, rfl⟩ := ends
  refine Brought.same ⟨fun x mac is => .inl ?_, pushed n₁ (reports_none _), rfl⟩
  unfold linkOf at is
  dsimp only at is
  split at is
  · cases is
  · exact is

private theorem dropped_brought (n : NdState) (a : Ip6) (places : List (Option Ip6)) (dest : DestinationCache) (m : Bool) :
    Brought e n { n with
      routers := fun x => if x = a then none else n.routers x
      routerPlaces := places, dest := dest, missedDeadline := m } :=
  { Brought.refl n with }

private theorem applyNud_brought (n : NdState) (cap : Option Nat) (t : Nat) (a : Ip6) (ev : Event) :
    Brought e n (n.applyNud cap t a ev) ∧ (n.applyNud cap t a ev).routers = n.routers := by
  unfold NdState.applyNud
  dsimp only
  split
  · exact ⟨.refl n, rfl⟩
  · have acted := (entry_brought (e := e) (t := t) (sure := false) fun mac is => .inl (nud_link (n.cache a) ev mac is)).trans
      (act_brought _ a (nudStep (n.cache a) ev).2 cap)
    have same := act_routers (n := n.setEntry t a (nudStep (n.cache a) ev).1 false) (a := a) (cap := cap)
      (nud_removes (n.cache a) ev)
    split <;> split <;> exact ⟨{ acted with }, same⟩

private theorem nsLearn_link {source : Ip6} {option : Option Mac} {e : Option Entry} {mac : Mac}
    (is : (nsLearn source option e).bind (·.linkAddr) = some mac) : option = some mac ∨ e.bind (·.linkAddr) = some mac := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases option <;> simp_all [nsLearn] <;> grind

private theorem naUpdate_link {isRouter solicited override : Bool} {option : Option Mac} {e : Option Entry} {mac : Mac}
    (is : (naUpdate isRouter solicited override option e).1.bind (·.linkAddr) = some mac) :
    option = some mac ∨ e.bind (·.linkAddr) = some mac := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases option <;> simp_all [naUpdate] <;> grind

private theorem raLearn_link {option : Option Mac} {e : Option Entry} {mac : Mac}
    (is : (raLearn option e).bind (·.linkAddr) = some mac) : option = some mac ∨ e.bind (·.linkAddr) = some mac := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases option <;> simp_all [raLearn] <;> grind

private theorem redirectLearn_link {target destination : Ip6} {option : Option Mac} {e : Option Entry} {mac : Mac}
    (is : (redirectLearn target destination option e).bind (·.linkAddr) = some mac) :
    option = some mac ∨ e.bind (·.linkAddr) = some mac := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases option <;> simp_all [redirectLearn] <;> grind

private theorem accepts_moves {b : List UInt8} {f : _root_.Link.Eth.Frame} {ip : IpFields} {icmp : List UInt8} {body : Body}
    {os : List Option'} {off declined : Bool} {chosen : Option Ip6}
    (accepts : _root_.Link.Calls.Accepts c n₁ t ip icmp body os n₂ declined d) :
    Moves c.maxOwedUp (.nd b f t ip icmp (.accept body os) off declined chosen) n₁ n₂ := by
  cases body with
  | ns target =>
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at accepts
    split at accepts
    · split at accepts
      · exact accepts.elim
      · split at accepts
        · split at accepts
          · exact accepts ▸ (Brought.refl _).same
          · exact ends_moves accepts
        · split at accepts
          · exact accepts ▸ { (Brought.refl n₁).same with }
          · exact { ends_moves accepts with }
    · split at accepts
      · obtain ⟨-, accepts⟩ := accepts
        have learned := (observe_brought (n := n₁) (t := t) (declined := declined) (a := ip.src)
          (e := .nd b f t ip icmp (.accept (.ns target) os) off declined chosen) fun mac is =>
            (nsLearn_link (source := ip.src) (option := slla os) is).symm.imp_right fun new => ⟨rfl, new⟩).same
              (cap := c.maxOwedUp) (by cases declined <;> rfl)
        repeat' split at accepts
        all_goals exact accepts ▸ { learned with }
      · split at accepts
        · exact accepts.elim
        · exact accepts ▸ (Brought.refl _).same
  | na isRouter solicited override target =>
    simp only [_root_.Link.Calls.Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · split at accepts
      · exact ends_moves accepts
      · split at accepts
        · exact accepts ▸ (Brought.refl _).same
        · have updated (sure : Bool) := ({ entry_brought (n := n₁) (t := t) (sure := sure) (a := target)
              (e := .nd b f t ip icmp (.accept (.na isRouter solicited override target) os) off declined chosen) fun mac is =>
                (naUpdate_link (isRouter := isRouter) (solicited := solicited) (override := override) (option := tlla os)
                  is).symm.imp_right fun new => ⟨rfl, new⟩ with } :
              Brought _ n₁ (n₁.setObservedEntry t target _ sure)).trans
            (act_brought _ target (naUpdate isRouter solicited override (tlla os) (n₁.cache target)).2 none)
          split at accepts
          · exact (updated _).changed accepts
          next no => exact accepts ▸ (updated _).same (act_routers (Bool.eq_false_iff.mpr no))
  | ra hop managed other lifetime reachable retrans =>
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at accepts
    obtain ⟨_, _, -, -, -, accepts⟩ := accepts
    have learned := observe_brought (n := n₁) (t := t) (declined := declined) (a := ip.src)
      (e := .nd b f t ip icmp (.accept (.ra hop managed other lifetime reachable retrans) os) off declined chosen) fun mac is =>
        (raLearn_link (option := slla os) is).symm.imp_right fun new => ⟨rfl, new⟩
    obtain ⟨-, -, -, default, rfl⟩ | ⟨-, default, rfl⟩ := accepts
    · split
      · exact Brought.tell { learned with } default
      · exact Brought.same { learned with }
    · split
      · exact Brought.tell { learned with } default
      next quiet =>
        obtain ⟨more, is, no⟩ := learned.owed
        refine ⟨learned.linked, more, no, .inl ⟨is, learned.told, fun r named was => ?_⟩⟩
        replace named : n₁.routerTold = some r := learned.told ▸ named
        simp only [not_or, not_and, Decidable.not_not] at quiet
        dsimp only
        split
        next same =>
          subst same
          by_cases stays : (n₁.routers ip.src).isSome = (routerUpdate t lifetime (n₁.routers ip.src)).isSome
          · exact stays ▸ was
          · have := ((quiet.2 stays).trans named ▸ default).1
            simpa using this
        · exact was
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    exact { (observe_brought (n := n₁) (t := t) (declined := declined) (a := target)
      (e := .nd b f t ip icmp (.accept (.redirect target destination) os) off declined chosen) fun mac is =>
        (redirectLearn_link (target := target) (destination := destination) (option := tlla os) is).symm.imp_right
          fun new => ⟨rfl, new⟩).same (cap := c.maxOwedUp) (by cases declined <;> rfl) with }
  | rs =>
    simp only [_root_.Link.Calls.Accepts] at accepts
    split at accepts
    · exact accepts.elim
    · exact accepts ▸ (Brought.refl _).same

/-- **What a step does**, if it hands no notice up. -/
theorem step_moves {q q' : _root_.Link.Calls.State} {e : Ev} (step : Step c q e q') (keeps : ∀ u chosen, e ≠ .up u chosen) :
    Moves c.maxOwedUp e q.nd q'.nd := by
  have still : Moves c.maxOwedUp e q.nd q.nd := (Brought.refl _).same
  cases e with
  | nd _ _ t ip icmp out =>
    obtain ⟨-, -, -, -, -, m, -, outcome⟩ := step
    cases out with
    | discard =>
      dsimp only at outcome
      split at outcome
      · exact outcome.elim
      · obtain ⟨-, rfl⟩ := outcome; exact { still with }
    | accept body os =>
      obtain ⟨n', accepts, -, rfl⟩ := outcome
      exact { accepts_moves accepts with }
    | routerRedirect => exact outcome.elim
  | nud t a ev chosen =>
    obtain ⟨-, -, -, m, -, selects, rfl⟩ := step
    have ran := applyNud_brought (e := .nud t a ev chosen) q.nd c.resolutionOwedUp t a ev
    have passed : Brought (.nud t a ev chosen) q.nd (q.nd.passedNud c t a ev) ∧
        (q.nd.passedNud c t a ev).routers = q.nd.routers := by
      unfold NdState.passedNud
      dsimp only
      split
      · exact ⟨{ ran.1 with }, ran.2⟩
      · exact ran
    suffices Moves c.maxOwedUp (.nud t a ev chosen) q.nd (q.nd.afterNud c t a ev chosen) from { this with }
    unfold NdState.afterNud
    dsimp only
    split
    next passes => exact passed.1.tell (selects passes.1)
    · exact passed.1.same passed.2
  | collectRouter t a =>
    obtain ⟨-, -, m, -, _, changed, rfl⟩ := step
    exact (dropped_brought ..).changed changed
  | routerExpires t a =>
    obtain ⟨-, _, -, -, m, -, _, changed, rfl⟩ := step
    exact (dropped_brought ..).changed changed
  | up u chosen => exact absurd rfl (keeps u chosen)
  | station =>
    obtain ⟨_, _, step⟩ := LinkStep.station_iff.mp step
    obtain rfl := step.next
    exact { still with }
  | ipv6DisabledDrop => obtain rfl := (LinkStep.ipv6DisabledDrop_iff.mp step).next; exact { still with }
  | arpResolutionFailed =>
    obtain rfl := (LinkStep.arpResolutionFailed_iff.mp step).next
    exact Brought.same { Brought.refl q.nd with owed := ⟨_, rfl, rfl⟩ }
  | deferred => obtain ⟨-, _, -, _, -, rfl⟩ := step; exact { still with }
  | tick => obtain ⟨-, _, -, rfl⟩ := step; exact { still with }
  | na => obtain ⟨_, _, _, step⟩ := LinkStep.na_iff.mp step; obtain rfl := step.next; exact { still with }
  | dropUnresolvedNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.dropUnresolvedNa_iff.mp step; obtain rfl := step.next; exact { still with }
  | expireUnresolvedAnycastNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.expireUnresolvedAnycastNa_iff.mp step; obtain rfl := step.next; exact { still with }
  | retargetNa => obtain ⟨_, _, step⟩ := LinkStep.retargetNa_iff.mp step; obtain rfl := step.next; exact { still with }
  | ns => obtain ⟨_, step⟩ := LinkStep.ns_iff.mp step; obtain rfl := step.next; exact { still with }
  | nsUnsendable => obtain ⟨_, step⟩ := LinkStep.nsUnsendable_iff.mp step; obtain rfl := step.next; exact { still with }
  | nsEnds t a =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact ((gone_brought _ t a).trans (failed_brought ..)).same
    · exact { (gone_brought q.nd t a).same with }
  | dadNs => obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp step; obtain rfl := step.next; exact { still with }
  | dadEnd =>
    obtain ⟨_, _, _, step⟩ := LinkStep.dadEnd_iff.mp step
    have ends := step.ends
    obtain rfl := step.next
    exact { ends_moves ends with }
  | rs => obtain ⟨_, step⟩ := LinkStep.rs_iff.mp step; obtain rfl := step.next; exact { still with }
  | resolve t a =>
    obtain ⟨_, step⟩ := LinkStep.resolve_iff.mp step
    obtain rfl := step.next
    exact { ((entry_brought (n := q.nd) (t := t) (a := a) (sure := false) fun _ is => by cases is).trans
      (act_brought _ a _ none)).same (act_routers (nud_removes ..)) with }
  | send6 t f hop r w =>
    obtain ⟨_, step⟩ := LinkStep.send6_iff.mp step
    have next := step.next
    dsimp only at next
    split at next
    · subst next; split <;> exact { still with }
    · obtain ⟨en, _, there, -, -, -, rfl⟩ := next
      have acted (n : NdState) (same : n.cache = q.nd.cache) := ((entry_brought (n := n) (e := .send6 t f hop r w) (t := t)
        (sure := false) (en := (nudStep (some en) (.send en.isRouter)).1) fun mac is =>
          .inl (by rw [linkOf, same, there]; exact nud_link _ _ mac is)).trans
            (act_brought _ hop (nudStep (some en) (.send en.isRouter)).2 none)).same (cap := c.maxOwedUp)
            (act_routers (nud_removes ..))
      split
      all_goals exact { acted _ rfl with }
  | collect t a =>
    obtain ⟨_, _, step⟩ := LinkStep.collect_iff.mp step
    obtain rfl := step.next
    exact { (gone_brought q.nd t a).same with }
  | evict t claim a =>
    obtain ⟨_, step⟩ := LinkStep.evict_iff.mp step
    have next := step.body
    cases claim with
    | peer | send =>
      rcases next with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact { (gone_brought q.nd t a).same with }
      · exact { still with }
    | router =>
      rcases next with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ((gone_brought _ t a).trans (failed_brought (q.nd.setEntry _ _ none false) _ _ _)).same
      · exact { (gone_brought q.nd t a).same with }
      · exact { still with }
  | collectDest => subst step; exact { still with }
  | age =>
    obtain ⟨_, step⟩ := LinkStep.age_iff.mp step
    obtain rfl := step.next
    exact Brought.same { Brought.refl q.nd with owed := pushed q.nd (reports_none _) }
  | address4 rq =>
    cases rq with
    | install => subst step; split <;> exact { still with }
    | withdraw => subst step; exact { still with }
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact { still with }
    · exact Brought.same { Brought.refl q.nd with owed := pushed q.nd (reports_none _) }
  | confirm t cf =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · have learned (sure : Bool) : Brought (.confirm t cf) q.nd (q.nd.setObservedEntry t a _ sure) :=
        { entry_brought (t := t) (sure := sure) fun mac is => .inl (nud_link (q.nd.cache a) (Confirm.event cf) mac is) with }
      exact { ((learned _).trans (act_brought _ a _ none)).same (act_routers (nud_removes ..)) with }
    · exact { still with }
  | queryReport | queryParameters | sendRefused => obtain ⟨-, rfl⟩ := step; exact still
  | deviceRefusedSend => subst step; exact still
  | deviceRefusedOwn _ dropped =>
    change StepOwn c q dropped q' at step
    cases dropped with
    | dadNs => obtain ⟨_, _, step⟩ := LinkStepOwn.dadNs_iff.mp step; obtain rfl := step.next; exact { still with }
    | keep => subst step; exact still
    | _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ is => by cases is)] at step
      have moved := step_moves step (by simp)
      exact { moved with
        linked := fun a mac is => (moved.linked a mac is).imp_right (by simp [Brings]) }
  | bareIpIn | bareIpOut => obtain ⟨-, rfl, -⟩ := step; exact still
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

end LinkLayerNdRecv
