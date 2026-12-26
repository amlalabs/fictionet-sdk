import StackProofs.Acceptance.LinkRules

/-! # What Link tells IP of failures

"Nobody answered" for an IPv4 next hop needs three ARP questions, the last of them a second old, so Link's rules let it
be said at no clock before one second (`early_no_failure`). The other hops that Link may say it of are IPv6 ones, of 16
octets. Link's rules hand IP no failed transmission at any time (`link_hands_no_failure`). -/

open Aeneas Aeneas.Std Result fictionet_core
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

/-- What Link may tell IP at `clock`: of no failed transmission, and that nobody answered for an IPv4 hop only from one
second on. -/
structure MayTell (clock : Nat) (u : Up) : Prop where
  failure : ∀ f, u ≠ .ip (.failure f)
  unreachable : ∀ hop, u = .unreachable hop → hop.length = 4 → 1000 ≤ clock

/-- What is owed to IP in `new` was so in `old`, or Link may tell it at `clock`. -/
structure AddsTold (clock : Nat) (old new : List Up) : Prop where
  each : ∀ u ∈ new, u ∈ old ∨ MayTell clock u

namespace AddsTold

variable {clock : Nat}

theorem same (list : List Up) : AddsTold clock list list := ⟨fun _ => .inl⟩

theorem trans {a b c : List Up} (first : AddsTold clock a b) (next : AddsTold clock b c) : AddsTold clock a c :=
  ⟨fun u mem => (next.each u mem).elim (first.each u) .inr⟩

theorem append {list more : List Up} (no : ∀ u ∈ more, MayTell clock u) : AddsTold clock list (list ++ more) :=
  ⟨fun u mem => (List.mem_append.mp mem).imp_right (no u)⟩

theorem push {cap : Option Nat} {list more : List Up} (no : ∀ u ∈ more, MayTell clock u) :
    AddsTold clock list (pushOwedUp cap list more) := by
  unfold pushOwedUp
  split
  · exact same _
  · exact append no

theorem six (a : _root_.Link.Nd.Ip6) : MayTell clock (.unreachable a.toList) :=
  ⟨nofun, by rintro _ ⟨⟩ four; simp at four⟩

theorem reports (list : List StackBoundary.AddressReport) : ∀ u ∈ list.map Up.report, MayTell clock u := by
  intro u mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨nofun, nofun⟩

theorem act (n : NdState) (a : _root_.Link.Nd.Ip6) (acts : List Action) (cap : Option Nat) :
    AddsTold clock n.owedUp (n.act a acts cap).owedUp := by
  refine push fun u mem => ?_
  split at mem
  · rw [List.mem_singleton.mp mem]; exact six a
  · cases mem

theorem acted {list : List Up} {n : NdState} {a : _root_.Link.Nd.Ip6} {acts : List Action} {cap : Option Nat}
    (is : n.owedUp = list) : AddsTold clock list (n.act a acts cap).owedUp := is ▸ act n a acts cap

theorem tell (n : NdState) (cap : Option Nat) (d : Option _root_.Link.Nd.Ip6) :
    AddsTold clock n.owedUp (n.tell cap d).owedUp := by
  unfold NdState.tell
  split
  · exact same _
  · refine append fun u mem => ?_
    rw [List.mem_singleton.mp mem]
    exact ⟨nofun, nofun⟩

theorem told {list : List Up} {n : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6} (is : n.owedUp = list) :
    AddsTold clock list (n.tell cap d).owedUp := is ▸ tell n cap d

theorem changed {n n' : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6} (is : n.RoutersChanged cap d n') :
    AddsTold clock n.owedUp n'.owedUp := by
  obtain ⟨-, rfl⟩ := is
  split
  · exact same _
  · exact tell ..

theorem observe (n : NdState) (t : Nat) (a : _root_.Link.Nd.Ip6) (e : Option Entry) (declined : Bool) :
    (n.observe t a e declined).owedUp = n.owedUp := by cases declined <;> rfl

theorem ends {c : Config} {n n' : NdState} {a : _root_.Link.Nd.Ip6} {v : DadVerdict} (is : n.Ends c a v n') :
    AddsTold clock n.owedUp n'.owedUp := by
  obtain ⟨_, _, -, rfl⟩ := is
  exact push (reports _)

theorem applied (n : NdState) (cap : Option Nat) (hold t : Nat) (a : _root_.Link.Nd.Ip6) (ev : Event) :
    AddsTold clock n.owedUp (n.applyNud cap hold t a ev).owedUp := by
  simp only [NdState.applyNud]
  split
  · exact same _
  · have acted := act (clock := clock) (n.setEntry t a (nudStep (n.cache a) ev).1 false) a (nudStep (n.cache a) ev).2 cap
    split <;> cases ev <;> exact acted

theorem nud (n : NdState) (c : Config) (t : Nat) (a : _root_.Link.Nd.Ip6) (ev : Event) (router : Option _root_.Link.Nd.Ip6) :
    AddsTold clock n.owedUp (n.afterNud c t a ev router).owedUp := by
  have passed : AddsTold clock n.owedUp (n.passedNud c t a ev).owedUp := by
    simp only [NdState.passedNud]
    split <;> exact applied ..
  simp only [NdState.afterNud]
  split
  · exact passed.trans (tell ..)
  · exact passed

theorem accepts {c : Config} {n n' : NdState} {t : Nat} {ip : IpFields} {icmp : _root_.Link.Bytes} {body : Body}
    {os : List Option'} {declined : Bool} {selected : Option _root_.Link.Nd.Ip6}
    (is : Accepts c n t ip icmp body os n' declined selected) : AddsTold clock n.owedUp n'.owedUp := by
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
          · have ended := ends (clock := clock) is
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
          · have told := changed (clock := clock) is
            exact .trans (acted rfl) told
          · rw [is]; exact acted rfl
  | ra hop _ _ lifetime reachable retrans =>
    simp only [Accepts, NdState.WithObservation] at is
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, is⟩ | ⟨-, -, is⟩⟩ := is
    all_goals
      rw [is]
      split
      · refine AddsTold.trans ?_ (tell ..)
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

end AddsTold

/-- How one event moves Link's clock and what it owes to IP. -/
structure Moves (t : Option Nat) (q q' : State) : Prop where
  forward : q.arp.clock ≤ q'.arp.clock
  within : q'.arp.clock ≤ max q.arp.clock (t.getD 0)
  owes : AddsTold q'.arp.clock q.nd.owedUp q'.nd.owedUp

theorem Moves.still {t : Option Nat} {q q' : State} (clock : q'.arp.clock = q.arp.clock)
    (owes : AddsTold q'.arp.clock q.nd.owedUp q'.nd.owedUp) : Moves t q q' :=
  ⟨clock.ge, clock.le.trans (Nat.le_max_left ..), owes⟩

theorem Moves.timed {t : Nat} {q q' : State} (after : q.arp.clock ≤ t) (clock : q'.arp.clock = t)
    (owes : AddsTold q'.arp.clock q.nd.owedUp q'.nd.owedUp) : Moves (some t) q q' :=
  ⟨clock ▸ after, clock.le.trans (Nat.le_max_right ..), owes⟩

theorem station_moves {c : _root_.Link.Station.Config} {q q' : _root_.Link.Station.State} {e : _root_.Link.Station.Ev}
    (step : _root_.Link.Station.Step c q e q') : q.clock ≤ q'.clock ∧ q'.clock ≤ max q.clock (((match e with
      | .arp _ _ t _ _ | .request t _ _ _ _ | .flush t _ _ => some t
      | _ => none : Option Nat)).getD 0) := by
  cases e <;> simp only [_root_.Link.Station.Step] at step <;> aesop

theorem step_moves {c : Config} {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q') :
    Moves ((_root_.Link.Calls.rfc c).time e) q q' := by
  cases e
  case arpResolutionFailed hop =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, retries, -, -, rfl⟩ := step
    refine ⟨Nat.le_refl _, Nat.le_max_left .., .append fun u mem => ?_⟩
    rw [List.mem_singleton.mp mem]
    obtain ⟨-, _, -, old⟩ := retries
    exact ⟨nofun, fun _ _ _ => show 1000 ≤ q.arp.clock by omega⟩
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, _, own, -, rfl, -, -⟩ := step
    have moved := station_moves own
    refine ⟨moved.1, ?_, .same _⟩
    cases e <;> exact moved.2
  case nd b f t ip icmp out disableIpv6 declined router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, _, -, is⟩ := step
    cases out with
    | discard =>
      cases declined
      · obtain ⟨-, rfl⟩ := is; exact .timed after rfl (.same _)
      · exact is.elim
    | accept body os =>
      obtain ⟨_, took, -, rfl⟩ := is
      exact .timed after rfl ⟨(AddsTold.accepts took).each⟩
    | routerRedirect => exact is.elim
  case nsEnds t target =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := step
    · refine .timed after rfl (.append fun u mem => ?_)
      rw [List.mem_singleton.mp mem]
      exact AddsTold.six target
    · exact .timed after rfl (.same _)
  case dadEnd t a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, -, _, _, ended, -, rfl⟩ := step
    exact .timed after rfl ⟨(AddsTold.ends ended).each⟩
  case nud t a ev router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, _, -, -, rfl⟩ := step
    exact .timed after rfl (.nud ..)
  case resolve t a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    exact .timed after rfl (by dsimp only; exact .acted rfl)
  case send6 t f hop r w =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, -, -, -, -, _, -, is⟩ := step
    split at is
    · rw [is]; split <;> exact .timed after rfl (.same _)
    · obtain ⟨_, _, -, -, -, -, is⟩ := is
      rw [is]
      refine .timed after (by split <;> rfl) ?_
      split <;> exact .acted rfl
  case evict t claim a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, -, -, _, -, gone⟩ := step
    have one : AddsTold t q.nd.owedUp (q.nd.owedUp ++ [.unreachable a.toList]) :=
      .append fun u mem => List.mem_singleton.mp mem ▸ AddsTold.six a
    cases claim <;> simp only [EvictClaim.Removes] at gone
    · obtain ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone
      · exact .timed after rfl (.same _)
      · exact .timed after rfl (.same _)
    · obtain ⟨_, -, -, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone
      · exact .timed after rfl (.same _)
      · exact .timed after rfl one
      · exact .timed after rfl (.same _)
    · obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone
      · exact .timed after rfl one
      · exact .timed after rfl (.same _)
      · exact .timed after rfl (.same _)
  case collectRouter t a router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, _, -, _, is, rfl⟩ := step
    exact .timed after rfl ⟨(AddsTold.changed is).each⟩
  case routerExpires t a router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, -, _, -, _, is, rfl⟩ := step
    exact .timed after rfl ⟨(AddsTold.changed is).each⟩
  case age t own reports =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, -, _, -, rfl⟩ := step
    exact .timed after rfl (.push (AddsTold.reports _))
  case address4 rq =>
    cases rq <;> simp only [_root_.Link.Calls.Step] at step <;> rw [step]
    · split <;> exact .still rfl (.same _)
    · exact .still rfl (.same _)
  case request t rq own reports =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact .timed after rfl (.same _)
    · refine .timed after rfl ?_
      show AddsTold t _ (if _ then _ else _)
      split
      · exact .same _
      · exact .append (AddsTold.reports _)
  case confirm t cf =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact .timed after rfl (by dsimp only; exact .acted rfl)
    · exact .timed after rfl (.same _)
  case deviceRefusedOwn f dropped =>
    simp only [_root_.Link.Calls.Step] at step
    cases dropped <;> simp only [StepOwn] at step
    case keep => rw [step]; exact .still rfl (.same _)
    case reply =>
      obtain ⟨_, _, own, -, rfl, -⟩ := step
      have moved := station_moves own
      exact ⟨moved.1, moved.2.trans (by simp), .same _⟩
    case request =>
      obtain ⟨_, _, own, -, rfl, -⟩ := step
      have moved := station_moves own
      exact ⟨moved.1, moved.2, .same _⟩
    all_goals
      obtain ⟨after, step⟩ := step
      refine .timed after ?_ ?_ <;> aesop (add safe apply AddsTold.same)
  case up u selected =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨pre, post, is, step⟩ := step
    have popped : AddsTold q.arp.clock q.nd.owedUp (pre ++ post) := ⟨fun x mem => .inl (by rw [is]; simp at mem ⊢; tauto)⟩
    split at step
    · obtain ⟨-, rfl⟩ := step
      refine .still rfl ?_
      show AddsTold _ _ (NdState.owedUp (if _ then _ else _))
      split
      · exact popped
      · exact popped.trans (.told rfl)
    · rw [step]; exact .still rfl popped
  case deferred t =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, _, -, rfl⟩ := step
    exact .timed after rfl (.same _)
  case tick t =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, _, -, rfl⟩ := step
    exact .timed after rfl (.same _)
  case retargetNa | collectDest | queryReport | queryParameters | sendRefused | deviceRefusedSend | bareIpIn | bareIpOut |
      ipv6DisabledDrop =>
    simp only [_root_.Link.Calls.Step] at step
    refine .still ?_ ?_ <;> aesop (add safe apply AddsTold.same)
  all_goals
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨after, step⟩ := step
    refine .timed after ?_ ?_ <;> aesop (add safe apply AddsTold.same)

/-- What Link owes IP it may tell at its clock, and its clock is no later than its record. -/
theorem link_owes {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x) :
    x.state.arp.clock ≤ (linkForm c).latest log ∧ ∀ u ∈ x.state.nd.owedUp, MayTell x.state.arp.clock u := by
  induction runs with
  | nil first => cases first; exact ⟨Nat.le_refl _, fun _ no => absurd no List.not_mem_nil⟩
  | @snoc log q q' e _ step ih =>
    have moves : Moves ((linkForm c).time e) q.state q'.state := by
      cases e with
      | rule e => obtain ⟨-, _, step, rfl⟩ := step; exact step_moves step
      | address4 asked => obtain ⟨_, step, rfl⟩ := step; exact step_moves step
      | address6 t asked own reports => obtain ⟨_, step, rfl⟩ := step; exact step_moves step
      | broadcasts all => cases step; exact .still rfl (.same _)
      | station new => cases step; exact .still rfl (.same _)
      | neighbour address mac => cases step; exact .still rfl (.same _)
      | dropped address => obtain ⟨-, rfl⟩ := step; exact .still rfl (.same _)
    refine ⟨moves.within.trans ?_, fun u mem => ?_⟩
    · rw [Machines.Calls.latest_append]
      exact max_le_max ih.1 (Nat.le_max_left ..)
    · refine (moves.owes.each u mem).elim (fun old => ?_) id
      obtain ⟨failure, unreachable⟩ := ih.2 u old
      exact ⟨failure, fun hop is four => (unreachable hop is four).trans moves.forward⟩

/-- A record of Link in which no event is a second old says of no IPv4 hop that nobody answered. -/
theorem early_no_failure {c : Config} {log : List LinkEvent} (allowed : (linkForm c).Allowed log)
    (early : (linkForm c).latest log < 1000) {e : LinkEvent} (mem : e ∈ log) {hop : List UInt8}
    (tells : .unreachable hop ∈ (linkForm c).up e) : hop.length ≠ 4 := by
  obtain ⟨x, runs⟩ := allowed
  induction runs with
  | nil => cases mem
  | @snoc log q q' last before step ih =>
    rw [Machines.Calls.latest_append] at early
    rcases List.mem_append.mp mem with mem | mem
    · exact ih (by omega) mem
    · obtain rfl := List.mem_singleton.mp mem
      clear mem
      cases e with
      | rule e =>
        obtain ⟨-, _, step, -⟩ := step
        cases e
        case up u selected =>
          obtain rfl := List.mem_singleton.mp tells
          obtain ⟨_, _, is, -⟩ := step
          obtain ⟨clock, owes⟩ := link_owes before
          intro four
          have := (owes _ (by rw [is]; simp)).unreachable hop rfl four
          omega
        case station e =>
          cases e
          case ip => obtain ⟨_, -, no⟩ := List.mem_map.mp tells; cases no
          all_goals exact absurd tells List.not_mem_nil
        case bareIpIn => obtain ⟨_, -, no⟩ := List.mem_map.mp tells; cases no
        all_goals first
          | exact absurd tells List.not_mem_nil
          | cases List.mem_singleton.mp tells
      | _ => cases tells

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
          exact ((link_owes before).2 _ (by rw [is]; simp)).failure f rfl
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

end StackAccept
