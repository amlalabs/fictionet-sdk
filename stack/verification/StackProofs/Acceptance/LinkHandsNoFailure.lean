import StackProofs.Acceptance.LinkRules
import RfcFormIpReading

/-! # No layer tells IP of a dead IPv4 router (#590)

`rfc/ip` lets a host leave a router for an alternate one on a failure of the link (`.linkFailure`) and on advice of the
layer above (`.advice`). Link's rules hand IP no such failure (`link_hands_no_failure`), and no call of the layer above is
advice (`ip_gets_no_advice`). So `.linkUnreachable`, which Link does hand up, is where the rules have to let it go. -/

open Aeneas Aeneas.Std Result fictionet_core
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

/-- The notice says of no IPv4 hop that nobody answered. -/
def NoFailure4 (u : Up) : Prop := ∀ f, u = .ip (.failure f) → False

/-- What is owed to IP in `new` was so in `old`, or is about no failed IPv4 hop. -/
structure AddsNoFailure4 (old new : List Up) : Prop where
  each : ∀ u ∈ new, u ∈ old ∨ NoFailure4 u

namespace AddsNoFailure4

theorem same (list : List Up) : AddsNoFailure4 list list := ⟨fun _ => .inl⟩

theorem trans {a b c : List Up} (first : AddsNoFailure4 a b) (next : AddsNoFailure4 b c) : AddsNoFailure4 a c :=
  ⟨fun u mem => (next.each u mem).elim (first.each u) .inr⟩

theorem append {list more : List Up} (no : ∀ u ∈ more, NoFailure4 u) : AddsNoFailure4 list (list ++ more) :=
  ⟨fun u mem => (List.mem_append.mp mem).imp_right (no u)⟩

theorem push {cap : Option Nat} {list more : List Up} (no : ∀ u ∈ more, NoFailure4 u) :
    AddsNoFailure4 list (pushOwedUp cap list more) := by
  unfold pushOwedUp
  split
  · exact same _
  · exact append no

theorem six (a : _root_.Link.Nd.Ip6) : NoFailure4 (.unreachable a.toList) := by
  rintro _ ⟨⟩

theorem reports (list : List StackBoundary.AddressReport) : ∀ u ∈ list.map Up.report, NoFailure4 u := by
  intro u mem hop is
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  cases is

theorem act (n : NdState) (a : _root_.Link.Nd.Ip6) (acts : List Action) (cap : Option Nat) :
    AddsNoFailure4 n.owedUp (n.act a acts cap).owedUp := by
  refine push fun u mem => ?_
  split at mem
  · rw [List.mem_singleton.mp mem]; exact six a
  · cases mem

theorem acted {list : List Up} {n : NdState} {a : _root_.Link.Nd.Ip6} {acts : List Action} {cap : Option Nat}
    (is : n.owedUp = list) : AddsNoFailure4 list (n.act a acts cap).owedUp := is ▸ act n a acts cap

theorem tell (n : NdState) (cap : Option Nat) (d : Option _root_.Link.Nd.Ip6) :
    AddsNoFailure4 n.owedUp (n.tell cap d).owedUp := by
  unfold NdState.tell
  split
  · exact same _
  · refine append fun u mem => ?_
    rw [List.mem_singleton.mp mem]
    rintro _ ⟨⟩

theorem told {list : List Up} {n : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6} (is : n.owedUp = list) :
    AddsNoFailure4 list (n.tell cap d).owedUp := is ▸ tell n cap d

theorem changed {n n' : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6} (is : n.RoutersChanged cap d n') :
    AddsNoFailure4 n.owedUp n'.owedUp := by
  obtain ⟨-, rfl⟩ := is
  split
  · exact same _
  · exact tell ..

theorem observe (n : NdState) (t : Nat) (a : _root_.Link.Nd.Ip6) (e : Option Entry) (declined : Bool) :
    (n.observe t a e declined).owedUp = n.owedUp := by cases declined <;> rfl

theorem ends {c : Config} {n n' : NdState} {a : _root_.Link.Nd.Ip6} {v : DadVerdict} (is : n.Ends c a v n') :
    AddsNoFailure4 n.owedUp n'.owedUp := by
  obtain ⟨_, _, -, rfl⟩ := is
  exact push (reports _)

theorem applied (n : NdState) (cap : Option Nat) (hold t : Nat) (a : _root_.Link.Nd.Ip6) (ev : Event) :
    AddsNoFailure4 n.owedUp (n.applyNud cap hold t a ev).owedUp := by
  simp only [NdState.applyNud]
  split
  · exact same _
  · have acted := act (n.setEntry t a (nudStep (n.cache a) ev).1 false) a (nudStep (n.cache a) ev).2 cap
    split <;> cases ev <;> exact acted

theorem nud (n : NdState) (c : Config) (t : Nat) (a : _root_.Link.Nd.Ip6) (ev : Event) (router : Option _root_.Link.Nd.Ip6) :
    AddsNoFailure4 n.owedUp (n.afterNud c t a ev router).owedUp := by
  have passed : AddsNoFailure4 n.owedUp (n.passedNud c t a ev).owedUp := by
    simp only [NdState.passedNud]
    split <;> exact applied ..
  simp only [NdState.afterNud]
  split
  · exact passed.trans (tell ..)
  · exact passed

theorem accepts {c : Config} {n n' : NdState} {t : Nat} {ip : IpFields} {icmp : _root_.Link.Bytes} {body : Body}
    {os : List Option'} {declined : Bool} {selected : Option _root_.Link.Nd.Ip6}
    (is : Accepts c n t ip icmp body os n' declined selected) : AddsNoFailure4 n.owedUp n'.owedUp := by
  cases body with
  | ns target =>
    simp only [Accepts, NdState.WithObservation] at is
    split at is
    · split at is
      · exact is.elim
      · split at is
        · split at is
          · rw [is]; exact same _
          · exact ends is
        · split at is
          · rw [is]; exact same _
          · have ended := ends is
            exact ended
    · split at is
      · obtain ⟨-, is⟩ := is
        repeat' split at is
        all_goals rw [is]; simp only [observe]; exact same _
      · split at is
        · exact is.elim
        · rw [is]; exact same _
  | na router solicited override target =>
    simp only [Accepts] at is
    split at is
    · exact is.elim
    · split at is
      · exact ends is
      · split at is
        · rw [is]; exact same _
        · split at is
          · have told := changed is
            exact .trans (acted rfl) told
          · rw [is]; exact acted rfl
  | ra hop _ _ lifetime reachable retrans =>
    simp only [Accepts, NdState.WithObservation] at is
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, is⟩ | ⟨-, -, is⟩⟩ := is
    all_goals
      rw [is]
      split
      · refine AddsNoFailure4.trans ?_ (tell ..)
        simp only [observe]; exact same _
      · simp only [observe]; exact same _
  | redirect target destination =>
    simp only [Accepts, NdState.WithObservation] at is
    rw [is.2]; simp only [observe]; exact same _
  | rs =>
    simp only [Accepts] at is
    split at is
    · exact is.elim
    · rw [is]; exact same _

end AddsNoFailure4

/-- No event of Link makes it owe IP word of a failed IPv4 hop. -/
theorem step_adds {c : Config} {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q') :
    AddsNoFailure4 q.nd.owedUp q'.nd.owedUp := by
  cases e
  case arpResolutionFailed hop =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := step
    refine .append fun u mem => ?_
    rw [List.mem_singleton.mp mem]
    rintro _ ⟨⟩
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, _, own, -, rfl, -, -⟩ := step
    exact .same _
  case nd b f t ip icmp out disableIpv6 declined router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, _, -, is⟩ := step
    cases out with
    | discard =>
      cases declined
      · obtain ⟨-, rfl⟩ := is; exact .same _
      · exact is.elim
    | accept body os =>
      obtain ⟨_, took, -, rfl⟩ := is
      have kept := AddsNoFailure4.accepts took
      exact ⟨kept.each⟩
    | routerRedirect => exact is.elim
  case dadEnd t a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, -, _, _, ended, -, rfl⟩ := step
    have kept := AddsNoFailure4.ends ended
    exact ⟨kept.each⟩
  case nud t a ev router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, _, -, -, rfl⟩ := step
    exact .nud ..
  case resolve t a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    dsimp only; exact .acted rfl
  case send6 t f hop r w =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, -, -, -, _, -, is⟩ := step
    split at is
    · rw [is]; split <;> exact .same _
    · obtain ⟨_, _, -, -, -, -, is⟩ := is
      rw [is]
      split <;> exact .acted rfl
  case evict t claim a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, _, -, gone⟩ := step
    have one : AddsNoFailure4 q.nd.owedUp (q.nd.owedUp ++ [.unreachable a.toList]) :=
      .append fun u mem => List.mem_singleton.mp mem ▸ AddsNoFailure4.six a
    have none_ := AddsNoFailure4.same q.nd.owedUp
    cases claim <;> simp only [EvictClaim.Removes] at gone <;> aesop
  case collectRouter t a router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, _, -, _, is, rfl⟩ := step
    have kept := AddsNoFailure4.changed is
    exact ⟨kept.each⟩
  case routerExpires t a router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, -, _, -, _, is, rfl⟩ := step
    have kept := AddsNoFailure4.changed is
    exact ⟨kept.each⟩
  case age t own reports =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, _, -, rfl⟩ := step
    exact .push (AddsNoFailure4.reports _)
  case address4 rq =>
    cases rq <;> simp only [_root_.Link.Calls.Step] at step <;> rw [step]
    · split <;> exact .same _
    · exact .same _
  case request t rq own reports =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact .same _
    · dsimp only
      show AddsNoFailure4 _ (if _ then _ else _)
      split
      · exact .same _
      · exact .append (AddsNoFailure4.reports _)
  case confirm t cf =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · dsimp only; exact .acted rfl
    · exact .same _
  case deviceRefusedOwn f dropped =>
    simp only [_root_.Link.Calls.Step] at step
    cases dropped <;> simp only [StepOwn] at step
    case keep => rw [step]; exact .same _
    case reply =>
      obtain ⟨_, _, own, -, rfl, -⟩ := step
      exact .same _
    case request =>
      obtain ⟨_, _, own, -, rfl, -⟩ := step
      exact .same _
    all_goals
      obtain ⟨after, step⟩ := step
      aesop (add safe apply AddsNoFailure4.same)
  case up u selected =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨pre, post, is, step⟩ := step
    have popped : AddsNoFailure4 q.nd.owedUp (pre ++ post) := ⟨fun x mem => .inl (by rw [is]; simp at mem ⊢; tauto)⟩
    split at step
    · obtain ⟨-, rfl⟩ := step
      show AddsNoFailure4 _ (NdState.owedUp (if _ then _ else _))
      split
      · exact popped
      · exact popped.trans (.told rfl)
    · rw [step]; exact popped
  case deferred t =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, _, -, rfl⟩ := step
    exact .same _
  case tick t =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, rfl⟩ := step
    exact .same _
  case retargetNa | collectDest | queryReport | queryParameters | sendRefused | deviceRefusedSend | bareIpIn | bareIpOut |
      ipv6DisabledDrop =>
    simp only [_root_.Link.Calls.Step] at step
    aesop (add safe apply AddsNoFailure4.same)
  all_goals
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, step⟩ := step
    aesop (add safe apply AddsNoFailure4.same)

theorem owes {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x) :
    ∀ u ∈ x.state.nd.owedUp, NoFailure4 u := by
  induction runs with
  | nil first => cases first; exact fun _ no => absurd no List.not_mem_nil
  | @snoc log q q' e _ step ih =>
    have adds : AddsNoFailure4 q.state.nd.owedUp q'.state.nd.owedUp := by
      cases e with
      | rule e => obtain ⟨-, _, step, rfl⟩ := step; exact step_adds step
      | address4 asked => obtain ⟨_, step, rfl⟩ := step; exact step_adds step
      | address6 t asked own reports => obtain ⟨_, step, rfl⟩ := step; exact step_adds step
      | broadcasts all => cases step; exact .same _
      | station new => cases step; exact .same _
      | neighbour address mac => cases step; exact .same _
      | dropped address => obtain ⟨-, rfl⟩ := step; exact .same _
    exact fun u mem => (adds.each u mem).elim (ih u) id

/-- Link's rules never hand IP a failed transmission. -/
theorem link_hands_no_failure {c : Config} {log : List LinkEvent} (allowed : (linkForm c).Allowed log)
    {e : LinkEvent} (mem : e ∈ log) (f : StackBoundary.LinkFailure) : .ip (.failure f) ∉ (linkForm c).up e := by
  intro tells
  obtain ⟨x, runs⟩ := allowed
  induction runs with
  | nil => cases mem
  | @snoc log q q' last before step ih =>
    rcases List.mem_append.mp mem with mem | mem
    · exact ih mem
    · obtain rfl := List.mem_singleton.mp mem
      clear mem
      cases e with
      | rule e =>
        obtain ⟨-, _, step, -⟩ := step
        cases e
        case up u selected =>
          obtain rfl := List.mem_singleton.mp tells
          obtain ⟨_, _, is, -⟩ := step
          exact owes before _ (by rw [is]; simp) f rfl
        case station e =>
          cases e
          case ip b f' out =>
            obtain ⟨x, some, is⟩ := List.mem_map.mp tells
            cases is
            simp only [_root_.Link.Calls.Step] at step
            obtain ⟨_, _, own, -⟩ := step
            simp only [_root_.Link.Station.Step] at own
            obtain ⟨-, -, hands, -⟩ := own
            unfold _root_.Link.Eth.HandsUp _root_.Link.Eth.HandsUpClient at hands
            aesop
          all_goals exact absurd tells List.not_mem_nil
        case bareIpIn b out =>
          obtain ⟨x, some, is⟩ := List.mem_map.mp tells
          cases is
          simp only [_root_.Link.Calls.Step] at step
          obtain ⟨-, -, out_is⟩ := step
          rw [out_is] at some
          repeat' split at some
          all_goals simp at some
        all_goals first
          | exact absurd tells List.not_mem_nil
          | cases List.mem_singleton.mp tells
      | _ => cases tells

/-- No call of the layer above is advice about a gateway. -/
theorem ip_gets_no_advice (t w) (s : FictionetSpec.Ip.Host.Advice) (k : FictionetSpec.Ip.Host.PathKey) :
    RfcFormIpReading.ipReading.above t w ≠ .advice s k := by
  simp only [RfcFormIpReading.ipReading]
  repeat' split
  all_goals simp

end StackAccept
