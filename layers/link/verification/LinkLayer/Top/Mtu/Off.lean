import RfcFormLinkCalls

/-! # What Link owes IP is never a packet, and IPv6 that is off stays off, in `rfc/link`'s runs

RFC 8200 section 5: "IPv6 requires that every link in the Internet have an
MTU of 1280 octets or greater." `Link.Calls.State.initial` starts a link of
device MTU below 1280 with IPv6 disabled (`ipv6Disabled`). Every event of
`Link.Calls.Step` keeps it disabled, and what an event adds to what is queued
for IP (`owedUp`) are notices: address reports, link parameters and
unreachable next hops, never an IP packet (`step_keeps`). So every state a run
of such a link reaches is `Off` (`runs_off`). -/

open Machines

set_option autoImplicit false

namespace LinkMtu

open _root_.Link.Calls

/-- An address report, link parameters or an unreachable next hop. -/
def Notice : Up → Prop
  | .report _ | .parameters _ | .unreachable _ => True
  | _ => False

/-- A notice is no packet. -/
theorem Notice.no_packet {u : Up} (notice : Notice u) : ∀ x, u ≠ .ip x := by
  rintro _ rfl
  exact notice

/-- IPv6 disabled, and nothing owed up an IP packet. -/
def Off (n : NdState) : Prop :=
  n.ipv6Disabled = true ∧ ∀ u ∈ n.owedUp, ∀ x, u ≠ .ip x

theorem unreachable_notice (hop : List UInt8) : ∀ u ∈ [Up.unreachable hop], Notice u :=
  fun _ mem => List.mem_singleton.mp mem ▸ trivial

theorem reports_notice (reports : List StackBoundary.AddressReport) : ∀ u ∈ reports.map Up.report, Notice u := by
  intro u mem
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp mem
  trivial

/-- From `n` to `n'`: IPv6 that is off stays off, and only notices are added to what is owed IP. -/
structure Keeps (n n' : NdState) : Prop where
  off : n.ipv6Disabled = true → n'.ipv6Disabled = true
  owed : ∀ u ∈ n'.owedUp, u ∈ n.owedUp ∨ Notice u

namespace Keeps

theorem same {n n' : NdState} (off : n'.ipv6Disabled = n.ipv6Disabled) (owed : n'.owedUp = n.owedUp) : Keeps n n' :=
  ⟨off.trans, fun _ mem => .inl (owed ▸ mem)⟩

theorem trans {a b c : NdState} (first : Keeps a b) (next : Keeps b c) : Keeps a c :=
  ⟨fun off => next.off (first.off off), fun u mem => (next.owed u mem).elim (first.owed u) .inr⟩

theorem append {n n' : NdState} (off : n'.ipv6Disabled = n.ipv6Disabled) {more : List Up}
    (owed : n'.owedUp = n.owedUp ++ more) (notices : ∀ u ∈ more, Notice u) : Keeps n n' :=
  ⟨off.trans, fun u mem => (List.mem_append.mp (owed ▸ mem)).imp_right (notices u)⟩

theorem push {n n' : NdState} (off : n.ipv6Disabled = true → n'.ipv6Disabled = true) {cap : Option Nat}
    {more : List Up} (owed : n'.owedUp = pushOwedUp cap n.owedUp more) (notices : ∀ u ∈ more, Notice u) :
    Keeps n n' := by
  refine ⟨off, fun u mem => ?_⟩
  rw [owed, pushOwedUp] at mem
  split at mem
  · exact .inl mem
  · exact (List.mem_append.mp mem).imp_right (notices u)

theorem act (n : NdState) (a : _root_.Link.Nd.Ip6) (acts : List _root_.Link.Nd.Host.Action) (cap : Option Nat) :
    Keeps n (n.act a acts cap) := by
  refine push id rfl fun u mem => ?_
  split at mem
  · exact unreachable_notice _ u mem
  · cases mem

theorem tell (n : NdState) (cap : Option Nat) (d : Option _root_.Link.Nd.Ip6) : Keeps n (n.tell cap d) := by
  unfold NdState.tell
  split
  · exact .same rfl rfl
  · exact .append rfl rfl fun _ mem => List.mem_singleton.mp mem ▸ trivial

theorem nud (n : NdState) (c : Config) (t : Nat) (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event)
    (router : Option _root_.Link.Nd.Ip6) : Keeps n (n.afterNud c t a ev router) := by
  have applied : Keeps n (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev) := by
    have acted := act (n.setEntry t a (_root_.Link.Nd.Host.nudStep (n.cache a) ev).1 false) a
      (_root_.Link.Nd.Host.nudStep (n.cache a) ev).2 c.resolutionOwedUp
    unfold NdState.applyNud
    cases ev <;> dsimp only <;> split_ifs <;> first | exact .same rfl rfl | exact ⟨acted.off, acted.owed⟩
  have passed : Keeps n (n.passedNud c t a ev) := by
    unfold NdState.passedNud
    split
    · exact ⟨applied.off, applied.owed⟩
    · exact applied
  unfold NdState.afterNud
  dsimp only
  split
  · exact passed.trans (tell ..)
  · exact passed

theorem changed {n n' : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6}
    (is : n.RoutersChanged cap d n') : Keeps n n' := by
  obtain ⟨-, rfl⟩ := is
  split
  · exact .same rfl rfl
  · exact tell ..

theorem ends {c : Config} {n n' : NdState} {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict}
    (is : n.Ends c a v n') : Keeps n n' := by
  obtain ⟨_, _, -, rfl⟩ := is
  exact push (fun off => by simp [off]) rfl (reports_notice _)

theorem accepts {c : Config} {n n' : NdState} {t : Nat} {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {body : _root_.Link.Nd.Body} {os : List _root_.Link.Nd.Option'} {declined : Bool}
    {selected : Option _root_.Link.Nd.Ip6} (is : Accepts c n t ip icmp body os n' declined selected) :
    Keeps n n' := by
  cases body with
  | ns target =>
    simp only [Accepts, NdState.WithObservation] at is
    repeat' split at is
    all_goals first
      | exact is.elim
      | (rw [is]; exact .same rfl rfl)
      | (have ended := ends is; exact ⟨ended.off, ended.owed⟩)
      | (obtain ⟨-, rfl⟩ := is; cases declined <;> exact .same rfl rfl)
  | na router solicited override target =>
    simp only [Accepts] at is
    repeat' split at is
    · exact is.elim
    · exact ends is
    · rw [is]; exact .same rfl rfl
    · refine .trans (.trans ?_ (act ..)) (changed is)
      exact .same rfl rfl
    · rw [is]
      refine .trans ?_ (act ..)
      exact .same rfl rfl
  | ra hop _ _ lifetime reachable retrans =>
    simp only [Accepts, NdState.WithObservation] at is
    obtain ⟨_, _, -, -, -, is⟩ := is
    obtain ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := is
    all_goals
      split
      · refine .trans ?_ (tell ..)
        cases declined <;> exact .same rfl rfl
      · cases declined <;> exact .same rfl rfl
  | redirect target destination =>
    simp only [Accepts, NdState.WithObservation] at is
    rw [is.2]
    cases declined <;> exact .same rfl rfl
  | rs =>
    simp only [Accepts] at is
    split at is
    · exact is.elim
    · rw [is]; exact .same rfl rfl

end Keeps

/-- What an event of `rfc/link` keeps of IPv6 being off and of what is owed IP. -/
theorem step_keeps {c : Config} {q q' : State} {e : Ev} (st : Step c q e q') : Keeps q.nd q'.nd := by
  cases e
  case arpResolutionFailed =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := st
    exact .append rfl rfl (unreachable_notice _)
  case nd out _ _ _ =>
    obtain ⟨-, -, -, -, -, _, -, is⟩ := st
    cases out with
    | discard =>
      simp only at is
      split at is
      · exact is.elim
      · obtain ⟨-, rfl⟩ := is
        exact .same rfl rfl
    | accept =>
      obtain ⟨_, took, -, rfl⟩ := is
      have kept := Keeps.accepts took
      exact ⟨kept.off, kept.owed⟩
    | routerRedirect => exact is.elim
  case dadEnd =>
    obtain ⟨-, _, -, -, _, _, ended, -, rfl⟩ := st
    have kept := Keeps.ends ended
    exact ⟨kept.off, kept.owed⟩
  case nud t a ev router =>
    obtain ⟨-, -, -, _, -, -, rfl⟩ := st
    have kept := Keeps.nud q.nd c t a ev router
    exact ⟨kept.off, kept.owed⟩
  case resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := st
    have kept := Keeps.act (q.nd.setEntry t a (_root_.Link.Nd.Host.nudStep none
      (.send (q.nd.routers a).isSome)).1 false)
      a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).2 none
    exact ⟨kept.off, kept.owed⟩
  case send6 =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, is⟩ := st
    dsimp only at is
    split at is
    · rw [is]; split <;> exact .same rfl rfl
    · obtain ⟨_, _, -, -, -, -, rfl⟩ := is
      refine Keeps.trans ?_ (.act ..)
      split <;> exact .same rfl rfl
  case evict claim _ =>
    obtain ⟨-, -, -, -, _, -, gone⟩ := st
    cases claim with
    | peer => obtain ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone <;> exact .same rfl rfl
    | send =>
      obtain ⟨_, -, -, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone
      · exact .same rfl rfl
      · exact .append rfl rfl (unreachable_notice _)
      · exact .same rfl rfl
    | router =>
      obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone
      · exact .append rfl rfl (unreachable_notice _)
      · exact .same rfl rfl
      · exact .same rfl rfl
  case nsEnds =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := st
    · exact .append rfl rfl (unreachable_notice _)
    · exact .same rfl rfl
  case collectRouter =>
    obtain ⟨-, -, _, -, _, is, rfl⟩ := st
    have kept := Keeps.changed is
    exact ⟨kept.off, kept.owed⟩
  case routerExpires =>
    obtain ⟨-, _, -, -, _, -, _, is, rfl⟩ := st
    have kept := Keeps.changed is
    exact ⟨kept.off, kept.owed⟩
  case age =>
    obtain ⟨-, -, _, -, rfl⟩ := st
    exact .push id rfl (reports_notice _)
  case address4 rq =>
    cases rq <;> subst st
    · split <;> exact .same rfl rfl
    · exact .same rfl rfl
  case request reports =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := st
    · exact .same rfl rfl
    · exact .push id (cap := c.maxOwedUp) rfl (reports_notice reports)
  case confirm t cf =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := st
    · have kept := Keeps.act (q.nd.setObservedEntry t a
        (_root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf)).1
        ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf)).1.any
          (·.reach == .reachable))) a (_root_.Link.Nd.Host.nudStep (q.nd.cache a)
            (_root_.Link.Nd.Host.Confirm.event cf)).2
        none
      exact ⟨kept.off, kept.owed⟩
    · exact .same rfl rfl
  case up =>
    obtain ⟨pre, post, was, is⟩ := st
    have popped : Keeps q.nd { q.nd with owedUp := pre ++ post } :=
      ⟨id, fun u mem => .inl (by rw [was]; simp at mem ⊢; tauto)⟩
    dsimp only at is
    split at is
    · obtain ⟨-, rfl⟩ := is
      split
      · exact popped
      · exact popped.trans (.tell ..)
    · rw [is]; exact popped
  case deviceRefusedOwn dropped =>
    cases dropped <;> simp only [Step, StepOwn] at st <;> refine .same ?_ ?_ <;> aesop
  all_goals
    simp only [Step] at st
    refine .same ?_ ?_ <;> aesop

/-- Every state a run of a link of device MTU below 1280 reaches is `Off`. -/
theorem step_off {c : Config} {q q' : State} {e : Ev} (st : Step c q e q') (h : Off q.nd) : Off q'.nd :=
  ⟨(step_keeps st).off h.1, fun u mem => ((step_keeps st).owed u mem).elim (h.2 u) Notice.no_packet⟩

/-- A link of device MTU below 1280 starts with IPv6 off. -/
theorem initial_off {c : Config} (hc : c.deviceMtu < 1280) : Off (State.initial c).nd :=
  ⟨by simp [State.initial, _root_.Link.Nd.minLinkMtu, hc], by simp [State.initial]⟩

/-- Every state a run of a link of device MTU below 1280 reaches is `Off`. -/
theorem runs_off {c : Config} (hc : c.deviceMtu < 1280) {l : List Ev} {q : State}
    (run : Rfc.Runs (fun q₀ => q₀ = State.initial c) (Step c) l q) : Off q.nd := by
  induction run with
  | nil h0 => subst h0; exact initial_off hc
  | snoc _ st ih => exact step_off st ih

end LinkMtu
