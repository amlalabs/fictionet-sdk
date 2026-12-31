import LinkLayer.Top.Mtu.Ipv6Up
import StackProofs.Acceptance.NextHop6
import StackProofs.Acceptance.NotAlone
import StackProofs.Acceptance.NotAsked
import StackProofs.Lemmas.TookMem

/-! # A listed router told its lifetime on the wire

`Listed` of `NextHop6.lean` reads the Default Router List off Link's record. By Link's rules a router comes on that list only with
a Router Advertisement, till the end of the lifetime in it. So a listed router sent one in a frame that came, and that lifetime is
not over (`Listed.advertised`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-! ## By Link's rules -/

/-- A router that is listed in `new` was so in `old`, till the same time. -/
def ListsNoMore (old new : NdState) : Prop := ∀ a till, new.routers a = some till → old.routers a = some till

/-- The event `e` is a Router Advertisement from `a`, and its lifetime ends at `till`. -/
def Lists (e : Ev) (a : _root_.Link.Nd.Ip6) (till : Nat) : Prop :=
  ∃ b f t ip icmp hop managed other life reach retrans os disable declined router,
    e = .nd b f t ip icmp (.accept (.ra hop managed other life reach retrans) os) disable declined router ∧
      ip.src = a ∧ till = t + 1000 * life

namespace ListsNoMore

theorem same {old new : NdState} (is : new.routers = old.routers) : ListsNoMore old new := fun _ _ listed => is ▸ listed

theorem without {old new : NdState} {gone : _root_.Link.Nd.Ip6}
    (is : new.routers = fun x => if x = gone then none else old.routers x) : ListsNoMore old new := by
  intro a till listed
  rw [is] at listed
  grind

theorem trans {a b c : NdState} (first : ListsNoMore a b) (next : ListsNoMore b c) : ListsNoMore a c :=
  fun x till listed => first x till (next x till listed)

theorem act (n : NdState) (a : _root_.Link.Nd.Ip6) (acts : List Action) (cap : Option Nat) : ListsNoMore n (n.act a acts cap) := by
  intro x till listed
  simp only [NdState.act] at listed
  split at listed
  · dsimp only at listed; split at listed
    · cases listed
    · exact listed
  · exact listed

theorem changed {n n' : NdState} {cap : Option Nat} {d : Option _root_.Link.Nd.Ip6} (is : n.RoutersChanged cap d n') :
    ListsNoMore n n' := by
  obtain ⟨-, rfl⟩ := is
  exact same (by split <;> simp)

theorem ends {c : Config} {n n' : NdState} {a : _root_.Link.Nd.Ip6} {v : DadVerdict} (is : n.Ends c a v n') : ListsNoMore n n' := by
  obtain ⟨_, _, -, rfl⟩ := is
  exact same rfl

end ListsNoMore

theorem observe_routers (n : NdState) (t : Nat) (a : _root_.Link.Nd.Ip6) (e : Option Entry) (declined : Bool) :
    (n.observe t a e declined).routers = n.routers := by cases declined <;> rfl

/-- An accepted message lists no router, or it is a Router Advertisement of the one it lists. -/
theorem accepts_lists {c : Config} {n n' : NdState} {t : Nat} {ip : IpFields} {icmp : _root_.Link.Bytes} {body : Body}
    {os : List Option'} {declined : Bool} {selected : Option _root_.Link.Nd.Ip6}
    (is : _root_.Link.Calls.Accepts c n t ip icmp body os n' declined selected) :
    ListsNoMore n n' ∨ ∃ hop managed other life reach retrans, body = .ra hop managed other life reach retrans ∧
      ∀ a till, n'.routers a = some till → n.routers a = some till ∨ ip.src = a ∧ till = t + 1000 * life := by
  cases body with
  | ns target =>
    left
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at is
    split at is
    · split at is
      · exact is.elim
      · split at is <;> split at is
        · exact .same (by rw [is])
        · exact fun _ _ listed => (ListsNoMore.ends is _ _ listed :)
        · exact .same (by rw [is]; rfl)
        · exact fun _ _ listed => (ListsNoMore.ends is _ _ listed :)
    · split at is
      · obtain ⟨-, is⟩ := is
        repeat' split at is
        all_goals exact .same (by rw [is]; simp only [observe_routers])
      · split at is
        · exact is.elim
        · exact .same (by rw [is])
  | na router solicited override target =>
    left
    simp only [_root_.Link.Calls.Accepts] at is
    split at is
    · exact is.elim
    · split at is
      · exact fun _ _ listed => (ListsNoMore.ends is _ _ listed :)
      · split at is
        · exact .same (by rw [is])
        · split at is
          · exact fun _ _ listed => (ListsNoMore.act _ _ _ none _ _ (ListsNoMore.changed is _ _ listed) :)
          · rw [is]; exact fun _ _ listed => (ListsNoMore.act _ _ _ none _ _ listed :)
  | ra hop managed other life reach retrans =>
    refine .inr ⟨_, _, _, _, _, _, rfl, fun a till listed => ?_⟩
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at is
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, is⟩ | ⟨-, -, is⟩⟩ := is
    · left; rw [is] at listed; split at listed <;> simpa using listed
    · have listed : (if a = ip.src then routerUpdate t life (n.routers ip.src) else n.routers a) = some till := by
        rw [is] at listed; split at listed <;> simpa using listed
      split at listed
      · right
        refine ⟨by simp [*], ?_⟩
        unfold routerUpdate at listed
        grind
      · exact .inl listed
  | redirect target destination =>
    left
    simp only [_root_.Link.Calls.Accepts, NdState.WithObservation] at is
    exact .same (by rw [is.2]; simp only [observe_routers])
  | rs =>
    left
    simp only [_root_.Link.Calls.Accepts] at is
    split at is
    · exact is.elim
    · exact .same (by rw [is])

theorem nud_routers (n : NdState) (c : Config) (t : Nat) (a : _root_.Link.Nd.Ip6) (ev : Event) (router : Option _root_.Link.Nd.Ip6) :
    (n.afterNud c t a ev router).routers = n.routers := by
  simp only [NdState.afterNud]
  split <;> simp [(n.passedNud_routers c t a ev).1]

/-- Only a Router Advertisement puts a router on the list. -/
theorem step_lists {c : Config} {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q') {a : _root_.Link.Nd.Ip6} {till : Nat}
    (listed : q'.nd.routers a = some till) : q.nd.routers a = some till ∨ Lists e a till := by
  have kept (is : ListsNoMore q.nd q'.nd) : q.nd.routers a = some till ∨ Lists e a till := .inl (is a till listed)
  cases e
  case nd b f t ip icmp out disableIpv6 declined router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, _, -, is⟩ := step
    cases out with
    | discard =>
      cases declined
      · obtain ⟨-, rfl⟩ := is; exact .inl listed
      · exact is.elim
    | accept body os =>
      obtain ⟨n', took, -, rfl⟩ := is
      rcases accepts_lists took with less | ⟨_, _, _, _, _, _, rfl, each⟩
      · exact .inl (less a till listed)
      · exact (each a till listed).imp_right fun ⟨from_, is⟩ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, from_, is⟩
    | routerRedirect => exact is.elim
  case nud t x ev router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, _, -, -, rfl⟩ := step
    exact kept (.same (nud_routers ..))
  case dadEnd t x =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, -, _, _, ended, -, rfl⟩ := step
    exact .inl (ListsNoMore.ends ended _ _ listed)
  case resolve t x =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    generalize nudStep none _ = made at listed
    exact .inl (ListsNoMore.act (q.nd.setEntry t x made.1 false) x made.2 none a till listed)
  case confirm t cf =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact .inl (ListsNoMore.act _ _ _ none _ _ listed :)
    · exact kept (.same rfl)
  case send6 t f hop r w =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, -, -, -, _, -, is⟩ := step
    split at is
    · rw [is] at kept; exact kept (.same (by split <;> rfl))
    · obtain ⟨_, _, -, -, -, -, is⟩ := is
      rw [is] at listed
      have before := fun acts => ListsNoMore.act q.nd hop acts none a till
      split at listed <;> exact .inl (before _ listed)
  case evict t claim x =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, _, -, gone⟩ := step
    refine kept (.same ?_)
    cases claim <;> simp only [EvictClaim.Removes] at gone
    case router => obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone <;> rfl
    all_goals obtain ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := gone <;> rfl
  case collectRouter t x router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, _, -, _, is, rfl⟩ := step
    exact .inl (ListsNoMore.without rfl _ _ (ListsNoMore.changed is _ _ listed))
  case routerExpires t x router =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, -, _, -, _, is, rfl⟩ := step
    exact .inl (ListsNoMore.without rfl _ _ (ListsNoMore.changed is _ _ listed))
  case up u selected =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨_, _, step⟩ := step
    refine kept (.same ?_)
    split at step
    · obtain ⟨-, rfl⟩ := step
      dsimp only
      split <;> simp
    · rw [step]
  case deviceRefusedOwn f dropped =>
    refine kept (.same ?_)
    simp only [_root_.Link.Calls.Step] at step
    cases dropped <;> simp only [StepOwn] at step <;> aesop
  case request t rq own reports =>
    refine kept ?_
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step <;> exact .same rfl
  all_goals
    refine kept (.same ?_)
    simp only [_root_.Link.Calls.Step] at step
    aesop

/-- A listed router is on record with a Router Advertisement whose lifetime ends when its time on the list does. -/
theorem runs_lists {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x) {a : _root_.Link.Nd.Ip6} {till : Nat}
    (listed : x.state.nd.routers a = some till) : ∃ e, .rule e ∈ log ∧ Lists e a till := by
  induction runs with
  | nil first => cases first; cases listed
  | @snoc log q q' e _ step ih =>
    have before (listed : q.state.nd.routers a = some till) : ∃ e', .rule e' ∈ log ++ [e] ∧ Lists e' a till :=
      (ih listed).imp fun _ => .imp_left (List.mem_append_left _)
    have asked {e'} (no : e'.asks = true) {state} (step : _root_.Link.Calls.Step (q.settings c) q.state e' state)
        (listed : state.nd.routers a = some till) : q.state.nd.routers a = some till :=
      (step_lists step listed).resolve_right (by rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩; cases no)
    cases e with
    | rule e =>
      obtain ⟨-, _, step, rfl⟩ := step
      exact (step_lists step listed).elim before fun lists => ⟨e, by simp, lists⟩
    | address4 | address6 => obtain ⟨_, step, rfl⟩ := step; exact before (asked rfl step listed)
    | broadcasts | station | neighbour => cases step; exact before listed
    | dropped => obtain ⟨-, rfl⟩ := step; exact before listed

/-! ## On the wire -/

/-- A message of Neighbor Discovery on Link's record came in a frame of the program's calls, no later than it stands on record. -/
def Heard (log : List LinkEvent) (got : List (Int × List U8)) : Prop :=
  ∀ b f t ip icmp out disable declined router, .rule (.nd b f t ip icmp out disable declined router) ∈ log →
    ∃ came ∈ got, b = came.2.map _root_.Link.ofWire ∧ t ≤ msOf came.1

variable {o : Offsets} {s : Settings} {steps : List Step} {g told : Program} {r more : Records} {step : Step} {tcpNow : Nat}

/-- What Link took from below is in the frames that passed. -/
theorem Replay.linkTook (replay : Replay o s steps g r) :
    r.linkLog.flatMap (linkRules s).below = tookBelow _root_.Link.Calls.linkReading [] r.linkEvents := by
  cases replay with
  | nil => rfl
  | next _ _ _ _ _ hold => exact hold.crossed.lower.lower.below

private theorem heard_in_call (before : Replay o s steps g r) (hold : RecordsHold o s (r.and more))
    (shown : CallShows o s g told r more step tcpNow) : Heard more.linkLog (step.read.map (step.now, ·)) := by
  intro b f t ip icmp out disable declined router mem
  have took := hold.crossed.lower.lower.below
  rw [show (r.and more).linkLog = r.linkLog ++ more.linkLog from rfl, show (r.and more).linkEvents = r.linkEvents ++ more.linkEvents from rfl,
    List.flatMap_append, tookBelow_append, before.linkTook, List.append_cancel_left_eq] at took
  have there : Below.frame b ∈ more.linkLog.flatMap (linkRules s).below := List.mem_flatMap_of_mem mem (List.mem_singleton.mpr rfl)
  rw [took] at there
  have time := latest_le_at shown.link.1.at
  have until_ := link_until before
  have now := msOf_mono shown.clock.after
  have t_ := shown.link.1.at _ mem t rfl
  obtain ⟨_, came_, _, is⟩ | ⟨_, no | no | no⟩ := mem_tookBelow there
  · obtain ⟨e, inside, same⟩ := List.mem_filterMap.mp came_
    have frame {w : List U8} (passed : .came w ∈ framesPassed more.linkEvents) (is : b = w.map _root_.Link.ofWire) :
        ∃ came ∈ step.read.map (step.now, ·), b = came.2.map _root_.Link.ofWire ∧ t ≤ msOf came.1 := by
      rw [shown.frames] at passed
      refine ⟨_, List.mem_map.mpr ⟨w, ?_, rfl⟩, is, show t ≤ msOf step.now by omega⟩
      simp at passed; exact passed.1
    cases e <;> cases same <;> cases is <;> exact frame (List.mem_filterMap.mpr ⟨_, inside, rfl⟩) rfl
  all_goals cases no

theorem Replay.heard (replay : Replay o s steps g r) : Heard r.linkLog g.got := by
  induction replay with
  | nil => exact fun _ _ _ _ _ _ _ _ _ no => nomatch no
  | next before step more told _ hold shown tells _ ih =>
    intro b f t ip icmp out disable declined router mem
    show ∃ came ∈ told.got ++ step.read.map (step.now, ·), _
    rw [tells.1.got]
    rcases List.mem_append.mp mem with mem | mem
    · exact (ih _ _ _ _ _ _ _ _ _ mem).imp fun _ => .imp_left (List.mem_append_left _)
    · exact (heard_in_call before hold shown _ _ _ _ _ _ _ _ _ mem).imp fun _ => .imp_left (List.mem_append_right _)

/-- An event of Link's rules with an accepted message has the frame that brought it. -/
theorem accepted_brings {c : Config} {q q' : State} {frame : List U8} {f t ip icmp body os disable declined router}
    (step : _root_.Link.Calls.Step c q (.nd (frame.map _root_.Link.ofWire) f t ip icmp (.accept body os) disable declined router) q') :
    ∃ m, BringsNd frame ip m ∧ m.body = body := by
  simp only [_root_.Link.Calls.Step] at step
  obtain ⟨-, -, carries, -, received, -⟩ := step
  split at received
  · have valid : ∃ m receiver, Valid receiver ip icmp m ∧ m.body = body := by
      split at received
      all_goals
        obtain ⟨-, received⟩ := received
        split at received
        · rcases received with no | ⟨-, no⟩ <;> cases no
        · obtain ⟨-, no⟩ | ⟨m, valid, ⟨_, -, is⟩ | ⟨-, no⟩⟩ := received
          · cases no
          · cases is; exact ⟨m, _, valid, rfl⟩
          · cases no
    obtain ⟨m, receiver, valid, is⟩ := valid
    exact ⟨m, ⟨receiver, f, icmp, carries, valid⟩, is⟩
  · cases received

/-- **A listed router sent a Router Advertisement in a frame that came, and its lifetime is not over.** -/
theorem Listed.advertised (before : Replay o s steps g r) (hold : RecordsHold o s (r.and more))
    (shown : CallShows o s g told r more step tcpNow) {clock : Int} {hop : Nat} (listed : Listed s r more clock hop) :
    ∃ came ∈ g.got ++ step.read.map (step.now, ·), ∃ ip m limit managed other life reach retrans, BringsNd came.2 ip m ∧
      m.body = .ra limit managed other life reach retrans ∧ numberOf ip.src = hop ∧ msOf clock < msOf came.1 + 1000 * life := by
  obtain ⟨part, ⟨rest, is⟩, x, runs, a, till, rfl, listed, now⟩ := listed
  obtain ⟨_, mem, b, f, t, ip, icmp, limit, managed, other, life, reach, retrans, os, disable, declined, router, rfl, rfl, rfl⟩ :=
    runs_lists runs listed
  obtain ⟨_, _, _, _, -, _, step_, -⟩ := LinkMtu.runs_mem runs mem
  have heard : ∃ came ∈ g.got ++ step.read.map (step.now, ·), b = came.2.map _root_.Link.ofWire ∧ t ≤ msOf came.1 := by
    rcases List.mem_append.mp mem with mem | mem
    · exact (before.heard _ _ _ _ _ _ _ _ _ mem).imp fun _ => .imp_left (List.mem_append_left _)
    · exact (heard_in_call before hold shown _ _ _ _ _ _ _ _ _ (is ▸ List.mem_append_left _ mem)).imp fun _ =>
        .imp_left (List.mem_append_right _)
  obtain ⟨came, there, rfl, until_⟩ := heard
  obtain ⟨m, brings, body⟩ := accepted_brings step_
  exact ⟨came, there, ip, m, _, _, _, _, _, _, brings, body, rfl, by omega⟩

end StackAccept

#print axioms StackAccept.Listed.advertised
