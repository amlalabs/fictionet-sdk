import IpHostPaths
import IpPmtu
import IpReassemble4

/-!
# Routing, Path MTU and SEND at a host: satisfiable, never stuck, live

The rules of `IpHostPaths` relate a host's routing state before an event to
its state after it. This file proves them by themselves.

* The events. `Event` lists what reaches the routing state: a SEND from a
  transport, a Redirect, advice from a transport (ADVISE_DELIVPROB), a link
  failure, a Destination Unreachable (code 4 is the Datagram Too Big of RFC
  1191), an ICMPv6 Packet Too Big, and the host's own choices to raise or
  forget a Path MTU estimate. `Step` is the rule of `IpHostPaths` for each,
  and `Reachable` the states a host reaches from `HostPaths.Initial` by them.
* Satisfiable. `answer` is one host: it picks the first hop as RFC 1122
  3.3.1 says (`firstHop?`, complete for `FirstHop`: `firstHop?_complete`),
  records it in the route cache, updates the cache on every Redirect, marks
  gateways failed and working on advice and link failures, and lowers its
  estimates on every Too Big message. It meets every rule from every reachable
  state (`answer_meets`). It does real work: the run in the last section
  sends a datagram through a default gateway, lowers the path's estimate on a
  Datagram Too Big, moves to the other default gateway after negative advice
  and follows a Redirect (`run_*`).
* The do-nothing host breaks the rules that require acting: refusing a SEND
  that can be sent (`refuse_breaks`), ignoring an acceptable Redirect
  (`ignoreRedirect_breaks`), ignoring a Datagram Too Big (`ignoreTooBig4_breaks`)
  or a Packet Too Big (`ignoreTooBig6_breaks`), and ignoring negative advice
  (`ignoreAdvice_breaks`).
* SEND. The witness picks the first hop by computation; the datagram it sends
  is one `Ipv4Built` allows, taken by choice when one fits EMTU_S
  (`send4`), and the run shows such a datagram concretely (`d0_built`).
* Never stuck. Every arrival has a step from every reachable state
  (`never_stuck`).
* Liveness. Path MTU Discovery converges for IPv4 (`pmtu4_converges`, RFC 1191
  3) and IPv6 (`pmtu6_converges`, RFC 8201 4); a host told a gateway is dead
  moves its routes to another default gateway (`dead_gateway_replaced`, RFC
  1122 3.3.1.5); an estimate may be raised again once the timers of RFC 1191 3
  and RFC 8201 4 have run (`increase_eventually_allowed`). Each liveness
  premise is shown to hold in a run.
-/

namespace FictionetSpec.Ip.Host
namespace Witness

open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation)

/-! ## Updating the route cache and the path records -/

/-- Route cache with `e` the entry of its path; other entries of that path go. -/
def putRoute (st : HostPaths) (e : RouteEntry) : HostPaths :=
  { st with routes := e :: st.routes.filter (fun x => x.key != e.key) }

/-- Path records with `e` the record of its path. -/
def putPath (st : HostPaths) (e : PathEntry) : HostPaths :=
  { st with paths := e :: st.paths.filter (fun x => x.key != e.key) }

/-- Path records without path `k`. -/
def dropPath (st : HostPaths) (k : PathKey) : HostPaths :=
  { st with paths := st.paths.filter (fun x => x.key != k) }

theorem find?_filter_ne {α β : Type} [DecidableEq β] (key : α → β) (l : List α) {k k0 : β}
    (ne : k ≠ k0) :
    (l.filter (fun x => key x != k0)).find? (fun e => decide (key e = k)) =
      l.find? (fun e => decide (key e = k)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.find?_cons]
    by_cases h : key x = k0
    · have hk : ¬ key x = k := fun h' => ne (h'.symm.trans h)
      simp [h, Ne.symm ne, ih]
    · by_cases h2 : key x = k
      · simp [h2, ne]
      · simp [h, h2, ih]

theorem find?_filter_eq_none {α β : Type} [DecidableEq β] (key : α → β) (l : List α) (k : β) :
    (l.filter (fun x => key x != k)).find? (fun e => decide (key e = k)) = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases h : key x = k
    · simp [h, ih]
    · simp [h, ih]

theorem route_putRoute (st : HostPaths) (e : RouteEntry) : (putRoute st e).route e.key = some e := by
  simp [putRoute, HostPaths.route]

theorem pathOf_putPath (st : HostPaths) (e : PathEntry) : (putPath st e).pathOf e.key = some e := by
  simp [putPath, HostPaths.pathOf]

theorem pathOf_putPath_ne (st : HostPaths) (e : PathEntry) {k : PathKey} (ne : k ≠ e.key) :
    (putPath st e).pathOf k = st.pathOf k := by
  unfold putPath HostPaths.pathOf
  have hk : ¬ e.key = k := fun h => ne h.symm
  simp only [List.find?_cons, hk, decide_false]
  exact find?_filter_ne PathEntry.key st.paths ne

theorem pathOf_dropPath (st : HostPaths) (k : PathKey) : (dropPath st k).pathOf k = none :=
  find?_filter_eq_none PathEntry.key st.paths k

theorem pathOf_dropPath_ne (st : HostPaths) {k k' : PathKey} (ne : k' ≠ k) :
    (dropPath st k).pathOf k' = st.pathOf k' :=
  find?_filter_ne PathEntry.key st.paths ne

theorem putPath_updated (st : HostPaths) (e : PathEntry) : PathUpdated st e (putPath st e) :=
  ⟨pathOf_putPath st e, fun _ ne => pathOf_putPath_ne st e ne, rfl, rfl, rfl⟩

theorem mem_putRoute {st : HostPaths} {e x : RouteEntry} (h : x ∈ (putRoute st e).routes) :
    x ∈ st.routes ∨ x = e := by
  simp only [putRoute, List.mem_cons, List.mem_filter] at h
  rcases h with h | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-! ## The first hop (RFC 1122 3.3.1) -/

instance (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) (g : List UInt8) :
    Decidable (Replaceable cfg st ipv6 g) := by
  unfold Replaceable; infer_instance

/-- A usable default gateway: the first in preference order that the host
need not stop using. -/
def defaultHop? (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) : Option (List UInt8) :=
  (defaultGateways cfg ipv6).find? (fun g => !decide (Replaceable cfg st ipv6 g))

/-- The witness's first hop: the destination when it is on a connected network,
else the route cache's gateway unless it has failed while a working default is
known, else a usable default gateway (RFC 1122 3.3.1.1, 3.3.1.2, 3.3.1.5). -/
def firstHop? (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Option (List UInt8) :=
  if direct cfg k.ipv6 k.source k.destination then some k.destination
  else match st.route k with
    | some e => if Replaceable cfg st k.ipv6 e.gateway then defaultHop? cfg st k.ipv6
      else some e.gateway
    | none => defaultHop? cfg st k.ipv6

theorem defaultHop?_sound {cfg : HostConfig} {st : HostPaths} {ipv6 : Bool} {g : List UInt8}
    (h : defaultHop? cfg st ipv6 = some g) :
    g ∈ defaultGateways cfg ipv6 ∧ ¬ Replaceable cfg st ipv6 g := by
  unfold defaultHop? at h
  have := List.find?_some h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨List.mem_of_find?_eq_some h, this⟩

theorem defaultHop?_complete {cfg : HostConfig} {st : HostPaths} {ipv6 : Bool} {g : List UInt8}
    (listed : g ∈ defaultGateways cfg ipv6) (usable : ¬ Replaceable cfg st ipv6 g) :
    (defaultHop? cfg st ipv6).isSome := by
  unfold defaultHop?
  rw [List.find?_isSome]
  exact ⟨g, listed, by simp [usable]⟩

/-- Every first hop the witness picks is one `FirstHop` allows. -/
theorem firstHop?_sound {cfg : HostConfig} {st : HostPaths} {k : PathKey} {h : List UInt8}
    (picked : firstHop? cfg st k = some h) : FirstHop cfg st k h := by
  unfold firstHop? at picked
  by_cases d : direct cfg k.ipv6 k.source k.destination = true
  · rw [ite_eq_left d] at picked
    cases picked
    exact .onLink d
  · rw [ite_eq_right d] at picked
    have remote : direct cfg k.ipv6 k.source k.destination = false := by simpa using d
    cases hr : st.route k with
    | none =>
      rw [hr] at picked
      dsimp only at picked
      obtain ⟨listed, usable⟩ := defaultHop?_sound picked
      exact .byDefault h remote (fun e he => by rw [hr] at he; cases he) listed usable
    | some e =>
      rw [hr] at picked
      dsimp only at picked
      by_cases rep : Replaceable cfg st k.ipv6 e.gateway
      · rw [ite_eq_left rep] at picked
        obtain ⟨listed, usable⟩ := defaultHop?_sound picked
        refine .byDefault h remote (fun e' he' => ?_) listed usable
        rw [hr] at he'
        cases he'
        exact rep
      · rw [ite_eq_right rep] at picked
        cases picked
        exact .cached e remote hr rep

/-- The witness finds a first hop whenever one exists. -/
theorem firstHop?_complete {cfg : HostConfig} {st : HostPaths} {k : PathKey} {h : List UInt8}
    (hop : FirstHop cfg st k h) : (firstHop? cfg st k).isSome := by
  unfold firstHop?
  cases hop with
  | onLink here => simp [here]
  | cached e remote found usable =>
    simp only [remote, Bool.false_eq_true, ↓reduceIte, found, usable]
    rfl
  | byDefault g remote noEntry listed usable =>
    simp only [remote, Bool.false_eq_true, ↓reduceIte]
    cases hr : st.route k with
    | none => exact defaultHop?_complete listed usable
    | some e =>
      simp only [noEntry e hr, ↓reduceIte]
      exact defaultHop?_complete listed usable

/-! ## The witness host -/

/-- The route cache after a datagram on path `k` went to `hop`. -/
def cacheSend (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) : HostPaths :=
  if direct cfg k.ipv6 k.source k.destination then st else putRoute st ⟨k, hop⟩

theorem cacheSend_ok (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) :
    CacheAfterSend cfg st k hop (cacheSend cfg st k hop) := by
  unfold cacheSend CacheAfterSend
  by_cases d : direct cfg k.ipv6 k.source k.destination = true
  · simp only [d, ↓reduceIte, Bool.true_eq_false, false_implies, and_true, true_and]
    exact fun e he => Or.inl he
  · simp only [d, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, fun _ he => mem_putRoute he,
      fun _ => route_putRoute st ⟨k, hop⟩⟩

/-- A datagram the host may send whole for `req`, to a first hop it may use. -/
def SendsWhole (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send)
    (d : Ipv4Datagram) : Prop :=
  Ipv4Built cfg clockMs req d ∧
    (cfg.discover4 = true → d.header.totalLength.toNat ≤ req.receiverLimit.getD 576) ∧
    d.header.totalLength.toNat ≤ st.sendLimit cfg (sendKey req)

open Classical in
/-- The witness's answer to SEND: when the request has a first hop and a
datagram for it fits EMTU_S, that datagram goes whole to the first hop
`firstHop?` picks, and the route cache records the hop; otherwise SEND is
refused. -/
noncomputable def send4 (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send) :
    Ipv4SendResult × HostPaths :=
  match firstHop? cfg st (sendKey req) with
  | some hop =>
    if h : ∃ d, SendsWhole cfg st clockMs req d then
      (.sent hop [Classical.choose h], cacheSend cfg st (sendKey req) hop)
    else (.refused, st)
  | none => (.refused, st)

theorem send4_ok (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) :
    Ipv4Send cfg st now clockMs req (send4 cfg st clockMs req).1 (send4 cfg st clockMs req).2 := by
  have refuse : (¬ ∃ hop d st'', Ipv4Sendable cfg st clockMs req hop d st'' ∧
      d.header.totalLength.toNat ≤ st.sendLimit cfg (sendKey req)) →
      Ipv4Send cfg st now clockMs req .refused st := fun no => ⟨rfl, no⟩
  unfold send4
  cases hh : firstHop? cfg st (sendKey req) with
  | none =>
    refine refuse ?_
    rintro ⟨hop, d, st'', ⟨-, first, -, -⟩, -⟩
    have := firstHop?_complete first
    rw [hh] at this
    cases this
  | some hop =>
    dsimp only
    by_cases h : ∃ d, SendsWhole cfg st clockMs req d
    · rw [dite_eq_left h]
      obtain ⟨built, limit, fits⟩ := Classical.choose_spec h
      exact ⟨_, ⟨built, firstHop?_sound hh, cacheSend_ok _ _ _ _, limit⟩, Or.inl ⟨fits, rfl⟩⟩
    · rw [dite_eq_right h]
      refine refuse ?_
      rintro ⟨hop', d, st'', ⟨built, -, -, limit⟩, fits⟩
      exact h ⟨d, built, limit, fits⟩

/-- Advice taken: negative marks `g` failed, positive marks it working. -/
def advise (st : HostPaths) : Advice → List UInt8 → HostPaths
  | .negative, g => { st with failed := g :: st.failed, positive := st.positive.filter (· != g) }
  | .positive, g => { st with failed := st.failed.filter (· != g), positive := g :: st.positive }

theorem advise_ok (st : HostPaths) (sense : Advice) (g : List UInt8) :
    GatewayAdvice st sense g (advise st sense g) := by
  cases sense <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- ADVISE_DELIVPROB on path `k`: about the gateway of the path's entry. -/
def adviceStep (cfg : HostConfig) (st : HostPaths) (sense : Advice) (k : PathKey) : HostPaths :=
  match k.ipv6, direct cfg false k.source k.destination, st.route k with
  | false, false, some e => advise st sense e.gateway
  | _, _, _ => st

theorem adviceStep_ok (cfg : HostConfig) (st : HostPaths) (sense : Advice) (k : PathKey) :
    AdviceReceived cfg st sense k (adviceStep cfg st sense k) := by
  unfold AdviceReceived adviceStep
  cases k.ipv6 <;> cases direct cfg false k.source k.destination <;> cases st.route k <;>
    first | rfl | exact advise_ok _ _ _

/-- A failed transmission through a gateway is negative advice about it. -/
def linkFailureStep (st : HostPaths) (f : StackBoundary.LinkFailure) : HostPaths :=
  if f.ipv6 = false ∧ f.nextHop ≠ f.destination then advise st .negative f.nextHop else st

theorem linkFailureStep_ok (st : HostPaths) (f : StackBoundary.LinkFailure) :
    LinkFailureReceived st f (linkFailureStep st f) := by
  unfold linkFailureStep LinkFailureReceived
  by_cases h : f.ipv6 = false ∧ f.nextHop ≠ f.destination
  · rw [ite_eq_left h]
    exact Or.inr ⟨h.1, h.2, advise_ok _ _ _⟩
  · rw [ite_eq_right h]
    exact Or.inl rfl

/-- The estimate after a Datagram Too Big: the search `oldMtu` when the router
reports no MTU, else the reported MTU (never below 68, never raised). -/
def after4 (cfg : HostConfig) (before reported total header : Nat) : Nat :=
  if reported = 0 then cfg.oldMtu before total header else min before (max 68 reported)

theorem after4_ok {cfg : HostConfig} (valid : cfg.Valid) {before : Nat} (floor : 68 ≤ before)
    (reported total header : Nat) :
    Ipv4PmtuAfterTooBig before reported (after4 cfg before reported total header) := by
  unfold after4 Ipv4PmtuAfterTooBig
  by_cases r : reported = 0
  · simp only [r, ↓reduceIte, ne_eq, not_true_eq_false, false_implies, and_true]
    have := valid.oldMtu before total header floor
    exact ⟨this.2, fun _ => this.1⟩
  · simp only [r, ↓reduceIte, ne_eq, not_false_eq_true, forall_const]
    refine ⟨Nat.min_le_left _ _, fun h => ?_, Nat.min_le_right _ _⟩
    exact Nat.le_min.mpr ⟨h, Nat.le_max_left _ _⟩

/-- A Destination Unreachable with `code`; code 4 is a Datagram Too Big. -/
def tooBig4Step (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported total header : Nat) : HostPaths :=
  if k.ipv6 = false ∧ cfg.discover4 = true then
    putPath st ⟨k, after4 cfg (st.estimate cfg k) reported total header, some now,
      (st.pathOf k).bind PathEntry.increasedAt⟩
  else st

theorem tooBig4Step_ok {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths} {k : PathKey}
    (floor : k.ipv6 = false → 68 ≤ st.estimate cfg k) (now reported total header : Nat) :
    TooBigReceived4 cfg st now k reported total header
      (tooBig4Step cfg st now k reported total header) := by
  unfold TooBigReceived4 tooBig4Step
  by_cases c : k.ipv6 = false ∧ cfg.discover4 = true
  · rw [ite_eq_left c, ite_eq_left c]
    refine ⟨_, after4_ok valid (floor c.1) reported total header, fun r => ?_,
      putPath_updated _ _⟩
    simp [after4, r]
  · rw [ite_eq_right c, ite_eq_right c]

/-- A Packet Too Big: the estimate becomes at most the reported MTU. -/
def tooBig6Step (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) (reported : Nat) :
    HostPaths :=
  if k.ipv6 = true ∧ cfg.discover6 = true ∧ 1280 ≤ reported then
    putPath st ⟨pmtuKey cfg k, min (st.estimate cfg k) reported, some now,
      (st.pmtuOf cfg k).bind PathEntry.increasedAt⟩
  else st

theorem tooBig6Step_ok (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported : Nat) (sent : Bool) :
    TooBigReceived6 cfg st now k reported sent (tooBig6Step cfg st now k reported) := by
  unfold TooBigReceived6 tooBig6Step
  by_cases c : k.ipv6 = true ∧ cfg.discover6 = true ∧ 1280 ≤ reported
  · rw [ite_eq_left c, ite_eq_left c]
    refine Or.inr ⟨_, ?_, putPath_updated _ _⟩
    unfold Ipv6PmtuAfterTooBig
    rw [ite_eq_right (Nat.not_lt.mpr c.2.2)]
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _,
      fun h => Nat.le_min.mpr ⟨h, c.2.2⟩⟩
  · rw [ite_eq_right c, ite_eq_right c]


/-! ## Events, steps and reachable states -/

/-- What reaches a host's routing state: a SEND (RFC 1122 3.4), a Redirect
(3.2.2.2), ADVISE_DELIVPROB (3.4), a link failure (3.3.1.4), a Destination
Unreachable (3.2.2.1; code 4 is RFC 1191's Datagram Too Big), an ICMPv6 Packet
Too Big (RFC 8201 4), and the host's own choices to raise an estimate or
forget a path (RFC 1191 6.3; RFC 8201 5.3). -/
inductive Event where
  | send4 (now clockMs : Nat) (req : Send)
  | redirect4 (sender : List UInt8) (k : PathKey) (g : List UInt8)
  | advice (sense : Advice) (k : PathKey)
  | linkFailure (f : StackBoundary.LinkFailure)
  | unreachable4 (code now : Nat) (k : PathKey) (reported total header : Nat)
  | tooBig6 (now : Nat) (k : PathKey) (reported : Nat) (sentByThisNode : Bool)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)

/-- The events that come to the host from outside; the others are its own. -/
def Event.Arrival : Event → Prop
  | .raise .. => False
  | .forget .. => False
  | _ => True

/-- The rule of `IpHostPaths` for each event. -/
def Step (cfg : HostConfig) (st : HostPaths) : Event → HostPaths → Prop
  | .send4 now clockMs req, st' => ∃ r, Ipv4Send cfg st now clockMs req r st'
  | .redirect4 sender k g, st' => RedirectReceived4 cfg st sender k g st'
  | .advice sense k, st' => AdviceReceived cfg st sense k st'
  | .linkFailure f, st' => LinkFailureReceived st f st'
  | .unreachable4 code now k reported total header, st' =>
    UnreachableReceived4 code st st' ∧
      (code = 4 → TooBigReceived4 cfg st now k reported total header st')
  | .tooBig6 now k reported sent, st' => TooBigReceived6 cfg st now k reported sent st'
  | .raise now k pmtu, st' => PmtuRaised cfg st now k pmtu st'
  | .forget now k, st' => PathForgotten cfg st now k st'

/-- The states a host reaches from `HostPaths.Initial` by the rules. -/
inductive Reachable (cfg : HostConfig) : HostPaths → Prop
  | initial {st : HostPaths} : st.Initial → Reachable cfg st
  | step {st st' : HostPaths} (ev : Event) : Reachable cfg st → Step cfg st ev st' →
      Reachable cfg st'

/-- Every IPv4 estimate the host has learned is at least 68 (RFC 1191 3). -/
def Floor (st : HostPaths) : Prop :=
  ∀ k e, k.ipv6 = false → st.pathOf k = some e → 68 ≤ e.pmtu

theorem estimate_floor {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths} (floor : Floor st)
    {k : PathKey} (v4 : k.ipv6 = false) : 68 ≤ st.estimate cfg k := by
  unfold HostPaths.estimate HostPaths.pmtuOf
  rw [pmtuKey_v4 v4]
  cases h : st.pathOf k with
  | none => simp [firstHopMtu, v4, valid.mtu4]
  | some e => exact floor k e v4 h

theorem floor_of_paths {st st' : HostPaths} (same : st'.paths = st.paths) (floor : Floor st) :
    Floor st' := by
  intro k e v4 h
  exact floor k e v4 (by simpa [HostPaths.pathOf, same] using h)

theorem floor_of_updated {st st' : HostPaths} {e : PathEntry} (up : PathUpdated st e st')
    (floor : Floor st) (atLeast : e.key.ipv6 = false → 68 ≤ e.pmtu) : Floor st' := by
  intro k e' v4 h
  by_cases same : k = e.key
  · subst same
    rw [up.1] at h
    cases h
    exact atLeast v4
  · rw [up.2.1 k same] at h
    exact floor k e' v4 h

theorem floor_gatewayAdvice {st st' : HostPaths} {sense : Advice} {g : List UInt8}
    (h : GatewayAdvice st sense g st') (floor : Floor st) : Floor st' :=
  floor_of_paths h.2.1 floor

theorem floor_redirect {cfg : HostConfig} {st st' : HostPaths} {sender g : List UInt8}
    {k : PathKey} (h : RedirectReceived4 cfg st sender k g st') (floor : Floor st) : Floor st' := by
  by_cases acc : RedirectAcceptable4 cfg st sender k g
  · exact floor_of_paths (h.1 acc).2.2.2.1 floor
  · rcases h.2 acc with same | red
    · rw [same]; exact floor
    · exact floor_of_paths red.2.2.2.1 floor

theorem floor_advice {cfg : HostConfig} {st st' : HostPaths} {sense : Advice} {k : PathKey}
    (h : AdviceReceived cfg st sense k st') (floor : Floor st) : Floor st' := by
  unfold AdviceReceived at h
  split at h
  · exact floor_gatewayAdvice h floor
  · rw [h]; exact floor

theorem floor_linkFailure {st st' : HostPaths} {f : StackBoundary.LinkFailure}
    (h : LinkFailureReceived st f st') (floor : Floor st) : Floor st' := by
  rcases h with same | ⟨-, -, adv⟩
  · rw [same]; exact floor
  · exact floor_gatewayAdvice adv floor

theorem floor_tooBig4 {cfg : HostConfig} (valid : cfg.Valid) {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported total header : Nat}
    (h : TooBigReceived4 cfg st now k reported total header st') (floor : Floor st) :
    Floor st' := by
  unfold TooBigReceived4 at h
  split at h
  · rename_i c
    obtain ⟨after, rule, -, up⟩ := h
    exact floor_of_updated up floor (fun _ => rule.2.1 (estimate_floor valid floor c.1))
  · rw [h]; exact floor

/-- An IPv6 path's PMTU record is kept under an IPv6 key (`HostConfig.Valid.pmtuPath6`). -/
theorem pmtuKey_v6 {cfg : HostConfig} (valid : cfg.Valid) {k : PathKey} (v6 : k.ipv6 = true) :
    (pmtuKey cfg k).ipv6 = true := by
  simp only [pmtuKey, v6, ↓reduceIte]
  exact valid.pmtuPath6 k v6

/-- A path whose PMTU record is kept under an IPv4 key is that IPv4 path. -/
theorem pmtuKey_of_v4 {cfg : HostConfig} (valid : cfg.Valid) {k : PathKey}
    (v4 : (pmtuKey cfg k).ipv6 = false) : k.ipv6 = false ∧ pmtuKey cfg k = k := by
  cases h : k.ipv6
  · exact ⟨rfl, pmtuKey_v4 h⟩
  · rw [pmtuKey_v6 valid h] at v4; cases v4

theorem floor_tooBig6 {cfg : HostConfig} (valid : cfg.Valid) {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported : Nat} {sent : Bool}
    (h : TooBigReceived6 cfg st now k reported sent st') (floor : Floor st) : Floor st' := by
  unfold TooBigReceived6 at h
  split at h
  · rename_i c
    rcases h with ⟨-, same⟩ | ⟨after, -, up⟩
    · rw [same]; exact floor
    · exact floor_of_updated up floor (fun v4 => by
        have : (pmtuKey cfg k).ipv6 = false := v4
        rw [pmtuKey_v6 valid c.1] at this; cases this)
  · rw [h]; exact floor

theorem floor_step {cfg : HostConfig} (valid : cfg.Valid) {st st' : HostPaths} {ev : Event}
    (h : Step cfg st ev st') (floor : Floor st) : Floor st' := by
  cases ev with
  | send4 now clockMs req =>
    obtain ⟨r, sent⟩ := h
    cases r with
    | sent hop wire =>
      obtain ⟨d, ⟨-, -, cache, -⟩, -⟩ := sent
      exact floor_of_paths cache.2.2.1 floor
    | refused => rw [sent.1]; exact floor
    | localError => rw [sent]; exact floor
  | redirect4 => exact floor_redirect h floor
  | advice => exact floor_advice h floor
  | linkFailure => exact floor_linkFailure h floor
  | unreachable4 code now k reported total header =>
    by_cases four : code = 4
    · exact floor_tooBig4 valid (h.2 four) floor
    · rw [h.1 four]; exact floor
  | tooBig6 => exact floor_tooBig6 valid h floor
  | raise now k pmtu =>
    obtain ⟨-, -, lt, -, up⟩ := h
    exact floor_of_updated up floor (fun v4 => by
      obtain ⟨v4k, -⟩ := pmtuKey_of_v4 valid v4
      exact Nat.le_trans (estimate_floor valid floor v4k) lt.le)
  | forget now k =>
    obtain ⟨-, none, others, -, -, -⟩ := h
    intro k' e v4 h'
    by_cases same : k' = pmtuKey cfg k
    · subst same; rw [HostPaths.pmtuOf] at none; rw [none] at h'; cases h'
    · rw [others k' same] at h'; exact floor k' e v4 h'

theorem floor_initial {st : HostPaths} (init : st.Initial) : Floor st := by
  intro k e _ h
  simp [HostPaths.pathOf, init.2.2.2] at h

/-- Every reachable state keeps every IPv4 estimate at 68 or more. -/
theorem Reachable.floor {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) : Floor st := by
  induction reach with
  | initial init => exact floor_initial init
  | step ev _ step ih => exact floor_step valid step ih

/-! ## Satisfiable: one host meets every rule -/

/-- The witness host's state after each arrival. -/
noncomputable def answer (cfg : HostConfig) (st : HostPaths) : Event → HostPaths
  | .send4 _ clockMs req => (send4 cfg st clockMs req).2
  | .redirect4 _ k g => putRoute st ⟨k, g⟩
  | .advice sense k => adviceStep cfg st sense k
  | .linkFailure f => linkFailureStep st f
  | .unreachable4 code now k reported total header =>
    if code = 4 then tooBig4Step cfg st now k reported total header else st
  | .tooBig6 now k reported _ => tooBig6Step cfg st now k reported
  | .raise .. => st
  | .forget .. => st

theorem putRoute_redirected (st : HostPaths) (sender : List UInt8) (k : PathKey) (g : List UInt8) :
    Redirected st sender k g (putRoute st ⟨k, g⟩) :=
  ⟨route_putRoute st ⟨k, g⟩, fun _ he => mem_putRoute he, rfl, rfl, Or.inl rfl⟩

/-- Satisfiable: from every reachable state, the witness's answer to every
arrival is one the rules allow. -/
theorem answer_meets {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) (ev : Event) (arrival : ev.Arrival) :
    Step cfg st ev (answer cfg st ev) := by
  have floor := reach.floor valid
  cases ev with
  | send4 now clockMs req => exact ⟨_, send4_ok cfg st now clockMs req⟩
  | redirect4 sender k g =>
    exact ⟨fun _ => putRoute_redirected st sender k g,
      fun _ => Or.inr (putRoute_redirected st sender k g)⟩
  | advice sense k => exact adviceStep_ok cfg st sense k
  | linkFailure f => exact linkFailureStep_ok st f
  | unreachable4 code now k reported total header =>
    by_cases four : code = 4
    · subst four
      refine ⟨fun ne => absurd rfl ne, fun _ => ?_⟩
      exact tooBig4Step_ok valid (fun v4 => estimate_floor valid floor v4) now reported total header
    · refine ⟨fun _ => ?_, fun h => absurd h four⟩
      simp [answer, four]
  | tooBig6 now k reported sent => exact tooBig6Step_ok cfg st now k reported sent
  | raise => exact absurd arrival id
  | forget => exact absurd arrival id

/-- The witness's states stay reachable. -/
theorem answer_reachable {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) (ev : Event) (arrival : ev.Arrival) :
    Reachable cfg (answer cfg st ev) :=
  .step ev reach (answer_meets valid reach ev arrival)

/-! ## Never stuck -/

/-- In every state the rules allow reaching, every arrival has a step. -/
theorem never_stuck {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) (ev : Event) (arrival : ev.Arrival) :
    ∃ st', Step cfg st ev st' :=
  ⟨_, answer_meets valid reach ev arrival⟩

/-- SEND in particular always has an outcome, and the host refuses only what
it cannot send whole. -/
theorem send_never_stuck (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) :
    ∃ r st', Ipv4Send cfg st now clockMs req r st' :=
  ⟨_, _, send4_ok cfg st now clockMs req⟩

/-! ## Liveness: Path MTU Discovery converges (RFC 1191 3; RFC 8201 4) -/

/-- After a Datagram Too Big on an IPv4 path with discovery, the path's
estimate is the one the rule chose. -/
theorem tooBig4_estimate {cfg : HostConfig} {st st' : HostPaths} {now : Nat} {k : PathKey}
    {reported total header : Nat} (v4 : k.ipv6 = false) (disc : cfg.discover4 = true)
    (h : TooBigReceived4 cfg st now k reported total header st') :
    Ipv4PmtuAfterTooBig (st.estimate cfg k) reported (st'.estimate cfg k) ∧
      (reported = 0 → st'.estimate cfg k = cfg.oldMtu (st.estimate cfg k) total header) := by
  unfold TooBigReceived4 at h
  rw [ite_eq_left ⟨v4, disc⟩] at h
  obtain ⟨after, rule, old, up⟩ := h
  have : st'.estimate cfg k = after := by simp [HostPaths.estimate, HostPaths.pmtuOf, pmtuKey_v4 v4, up.1]
  rw [this]
  exact ⟨rule, old⟩

/-- One Datagram Too Big from a router (RFC 1191 4: it reports the MTU of the
next hop, which the datagram did not fit, or zero if it is an unmodified
router) lowers an estimate above 68, and never takes it below 68. -/
theorem tooBig4_descends {cfg : HostConfig} (valid : cfg.Valid) {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported total header : Nat} (v4 : k.ipv6 = false)
    (disc : cfg.discover4 = true) (floor : 68 ≤ st.estimate cfg k)
    (router : reported = 0 ∨ reported < st.estimate cfg k)
    (h : TooBigReceived4 cfg st now k reported total header st') :
    68 ≤ st'.estimate cfg k ∧
      (68 < st.estimate cfg k → st'.estimate cfg k < st.estimate cfg k) := by
  obtain ⟨⟨_, keep, below⟩, old⟩ := tooBig4_estimate v4 disc h
  refine ⟨keep floor, fun above => ?_⟩
  by_cases r : reported = 0
  · rw [old r]
    exact valid.oldMtuDescends _ total header above
  · have := below r
    rcases router with r0 | lt
    · exact absurd r0 r
    · have : max 68 reported < st.estimate cfg k := Nat.max_lt.mpr ⟨above, lt⟩
      omega

/-- Liveness, RFC 1191 3: "the host MUST force the PMTU Discovery process to
converge". Take an unbroken run of Datagram Too Big messages for one IPv4
path, from a reachable state: the `n`-th message turns state `s n` into
`s (n + 1)` by `TooBigReceived4`, and reports zero (an unmodified router) or
less than the current estimate (RFC 1191 4: the MTU of a hop the datagram did
not fit). Sending at its estimate with Don't Fragment set, the host meets
`Ipv4PmtuConverges`: whatever the path MTU (at least 68), after finitely many
messages its datagrams fit it. -/
theorem pmtu4_converges {cfg : HostConfig} (valid : cfg.Valid) {k : PathKey}
    (v4 : k.ipv6 = false) (disc : cfg.discover4 = true) (s : Nat → HostPaths)
    (reach : Reachable cfg (s 0))
    (run : ∀ n, ∃ now reported total header,
      (reported = 0 ∨ reported < (s n).estimate cfg k) ∧
        TooBigReceived4 cfg (s n) now k reported total header (s (n + 1))) :
    Ipv4PmtuConverges (fun n => ((s n).estimate cfg k, true)) := by
  have floor : ∀ n, 68 ≤ (s n).estimate cfg k := by
    intro n
    induction n with
    | zero => exact estimate_floor valid (reach.floor valid) v4
    | succ n ih =>
      obtain ⟨_, _, _, _, router, h⟩ := run n
      exact (tooBig4_descends valid v4 disc ih router h).1
  have descends : ∀ n, (s n).estimate cfg k = 68 ∨ (s n).estimate cfg k + n ≤ (s 0).estimate cfg k := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp)
    | succ n ih =>
      obtain ⟨_, _, _, _, router, h⟩ := run n
      have step := tooBig4_descends valid v4 disc (floor n) router h
      have le := (tooBig4_estimate v4 disc h).1.1
      rcases ih with eq | le'
      · left; have := step.1; omega
      · by_cases above : 68 < (s n).estimate cfg k
        · right; have := step.2 above; omega
        · left; have := step.1; omega
  intro pmtu atLeast
  refine ⟨(s 0).estimate cfg k, Or.inr ?_⟩
  have := floor ((s 0).estimate cfg k)
  rcases descends ((s 0).estimate cfg k) with eq | le
  · show (s _).estimate cfg k ≤ pmtu; omega
  · show (s _).estimate cfg k ≤ pmtu; omega

/-- After a validated Packet Too Big reporting at least 1280 octets on an IPv6
path with discovery, the estimate is at most the reported MTU. -/
theorem tooBig6_estimate {cfg : HostConfig} {st st' : HostPaths} {now : Nat} {k : PathKey}
    {reported : Nat} (v6 : k.ipv6 = true) (disc : cfg.discover6 = true) (atLeast : 1280 ≤ reported)
    (h : TooBigReceived6 cfg st now k reported true st') :
    st'.estimate cfg k ≤ reported ∧ st'.estimate cfg k ≤ st.estimate cfg k := by
  unfold TooBigReceived6 at h
  rw [ite_eq_left ⟨v6, disc, atLeast⟩] at h
  rcases h with ⟨no, -⟩ | ⟨after, rule, up⟩
  · cases no
  · have : st'.estimate cfg k = after := by simp [HostPaths.estimate, HostPaths.pmtuOf, up.1]
    rw [this]
    unfold Ipv6PmtuAfterTooBig at rule
    rw [ite_eq_right (Nat.not_lt.mpr atLeast)] at rule
    exact ⟨rule.2.1, rule.1⟩

/-- Liveness, RFC 8201 4 ("When a node receives a Packet Too Big message, it
must reduce its estimate of the PMTU for the relevant path, based on the value
of the MTU field in the message"). On an IPv6 path whose MTU is `pmtu`, a
node sends at its estimate. While the estimate is above `pmtu` a hop the
packet did not fit returns a Packet Too Big reporting its own MTU: at least
`pmtu` and less than the estimate; the node checked it against what it sent.
Once the estimate fits, no more messages come and the state is left alone.
Then after finitely many steps the node's packets fit the path. -/
theorem pmtu6_converges {cfg : HostConfig} {k : PathKey} (v6 : k.ipv6 = true)
    (disc : cfg.discover6 = true) {pmtu : Nat} (minimum : 1280 ≤ pmtu) (s : Nat → HostPaths)
    (run : ∀ n, pmtu < (s n).estimate cfg k → ∃ now reported,
      pmtu ≤ reported ∧ reported < (s n).estimate cfg k ∧
        TooBigReceived6 cfg (s n) now k reported true (s (n + 1))) :
    ∃ n, (s n).estimate cfg k ≤ pmtu := by
  by_cases found : ∃ n, (s n).estimate cfg k ≤ pmtu
  · exact found
  · have above : ∀ n, pmtu < (s n).estimate cfg k :=
      fun n => Nat.lt_of_not_le (fun le => found ⟨n, le⟩)
    have descends : ∀ n, (s n).estimate cfg k + n ≤ (s 0).estimate cfg k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨now, reported, low, lt, h⟩ := run n (above n)
        have := (tooBig6_estimate v6 disc (Nat.le_trans minimum low) h).1
        omega
    have := descends ((s 0).estimate cfg k + 1)
    omega

/-! ## Liveness: a dead gateway is replaced (RFC 1122 3.3.1.4, 3.3.1.5) -/

/-- RFC 1122 3.3.1.5: "If it is the current default that failed, the IP layer
MUST select a different default gateway (assuming more than one default is
known) for the failed route and for establishing new routes." Path `k` is
off the connected networks and routed through gateway `e.gateway`; another
default gateway `d` has not failed. After negative advice about the path
(ADVISE_DELIVPROB, RFC 1122 3.4), the path has a first hop, and none of its
first hops is the dead gateway. -/
theorem dead_gateway_replaced {cfg : HostConfig} {st st' : HostPaths} {k : PathKey}
    {e : RouteEntry} {d : List UInt8} (v4 : k.ipv6 = false)
    (remote : direct cfg false k.source k.destination = false) (entry : st.route k = some e)
    (listed : d ∈ cfg.gateways4) (alive : d ∉ st.failed) (other : d ≠ e.gateway)
    (adv : AdviceReceived cfg st .negative k st') :
    (∃ h, FirstHop cfg st' k h) ∧ ∀ h, FirstHop cfg st' k h → h ≠ e.gateway := by
  unfold AdviceReceived at adv
  rw [v4, remote, entry] at adv
  obtain ⟨routes, -, failed, -⟩ := adv
  have route' : st'.route k = some e := by simp only [HostPaths.route, routes]; exact entry
  have alive' : d ∉ st'.failed := by
    rw [failed]
    simp only [List.mem_cons, not_or]
    exact ⟨other, alive⟩
  have dead : Replaceable cfg st' k.ipv6 e.gateway :=
    ⟨v4, by rw [failed]; exact List.mem_cons_self .., d, listed, alive'⟩
  have remote' : direct cfg k.ipv6 k.source k.destination = false := by rw [v4]; exact remote
  refine ⟨⟨d, .byDefault d remote' (fun e' h => ?_) (by simp [defaultGateways, v4, listed])
    (fun ⟨_, f, _⟩ => alive' f)⟩, fun h hop same => ?_⟩
  · rw [route'] at h; cases h; exact dead
  · cases hop with
    | onLink here => rw [here] at remote'; cases remote'
    | cached e' _ found usable =>
      rw [route'] at found; cases found; exact usable dead
    | byDefault g _ _ _ usable => exact usable (same ▸ dead)

/-- The next datagram the host sends on that path goes out, and the route
cache then names a gateway other than the dead one. -/
theorem dead_gateway_route_moves {cfg : HostConfig} {st st' st'' : HostPaths} {k : PathKey}
    {e : RouteEntry} {d : List UInt8} {now clockMs : Nat} {req : Send} {hop : List UInt8}
    {wire : List Ipv4Datagram} (key : sendKey req = k) (v4 : k.ipv6 = false)
    (remote : direct cfg false k.source k.destination = false) (entry : st.route k = some e)
    (listed : d ∈ cfg.gateways4) (alive : d ∉ st.failed) (other : d ≠ e.gateway)
    (adv : AdviceReceived cfg st .negative k st')
    (sent : Ipv4Send cfg st' now clockMs req (.sent hop wire) st'') :
    ∃ e', st''.route k = some e' ∧ e'.gateway ≠ e.gateway := by
  obtain ⟨_, ⟨_, first, cache, _⟩, _⟩ := sent
  rw [key] at first cache
  have := (dead_gateway_replaced v4 remote entry listed alive other adv).2 hop first
  refine ⟨⟨k, hop⟩, cache.2.2.2.2 (by rw [v4]; exact remote), this⟩

/-! ## Liveness: the increase timers run out (RFC 1191 3, 6.3; RFC 8201 4, 5.3) -/

theorem le_sum_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- A time after every time the host has recorded. -/
def recorded (st : HostPaths) : Nat :=
  (st.paths.map (fun e => e.tooBigAt.getD 0 + e.increasedAt.getD 0)).sum

theorem pathOf_mem {st : HostPaths} {k : PathKey} {e : PathEntry} (h : st.pathOf k = some e) :
    e ∈ st.paths :=
  List.mem_of_find?_eq_some h

theorem tooBigAt_le {st : HostPaths} {e : PathEntry} {t : Nat} (mem : e ∈ st.paths)
    (h : e.tooBigAt = some t) : t ≤ recorded st := by
  have := le_sum_of_mem (fun e => e.tooBigAt.getD 0 + e.increasedAt.getD 0) mem
  simp only [h, Option.getD_some] at this
  unfold recorded; omega

theorem increasedAt_le {st : HostPaths} {e : PathEntry} {t : Nat} (mem : e ∈ st.paths)
    (h : e.increasedAt = some t) : t ≤ recorded st := by
  have := le_sum_of_mem (fun e => e.tooBigAt.getD 0 + e.increasedAt.getD 0) mem
  simp only [h, Option.getD_some] at this
  unfold recorded; omega

theorem lastTooBig4_le {st : HostPaths} {destination : List UInt8} {t : Nat}
    (h : st.lastTooBig4 destination = some t) : t ≤ recorded st := by
  unfold HostPaths.lastTooBig4 at h
  have mem := List.max?_mem h
  rw [List.mem_filterMap] at mem
  obtain ⟨e, mem, he⟩ := mem
  split at he
  · exact tooBigAt_le mem he
  · cases he

/-- Liveness of the increase timers: whatever the state, from some time on an
attempt to raise any path's estimate is allowed (five minutes after the last
Too Big, one minute after the last increase). -/
theorem increase_eventually_allowed (cfg : HostConfig) (st : HostPaths) (k : PathKey) :
    ∀ now, recorded st + 300000 ≤ now → IncreaseAllowed cfg st now k := by
  intro now late
  unfold IncreaseAllowed
  split
  · intro t h
    obtain ⟨e, he, ht⟩ := Option.bind_eq_some_iff.mp h
    have := tooBigAt_le (pathOf_mem he) ht
    omega
  · refine ⟨fun t h => ?_, fun t h => ?_⟩
    · have := lastTooBig4_le h; omega
    · obtain ⟨e, he, ht⟩ := Option.bind_eq_some_iff.mp h
      have := increasedAt_le (pathOf_mem he) ht
      omega

/-- With discovery, an estimate below the first-hop MTU goes back up to it
once the timers have run (RFC 1191 6.3; RFC 8201 5.3): `PmtuRaised` then has a
step. -/
theorem raise_eventually {cfg : HostConfig} (st : HostPaths) (k : PathKey)
    (disc : discovers cfg k.ipv6 = true) (low : st.estimate cfg k < firstHopMtu cfg k.ipv6)
    (now : Nat) (late : recorded st + 300000 ≤ now) :
    PmtuRaised cfg st now k (firstHopMtu cfg k.ipv6)
      (putPath st ⟨pmtuKey cfg k, firstHopMtu cfg k.ipv6, (st.pmtuOf cfg k).bind PathEntry.tooBigAt,
        some now⟩) :=
  ⟨disc, increase_eventually_allowed cfg st k now late, low, Nat.le_refl _, putPath_updated _ _⟩

/-- GET_MAXSIZES always has an answer for an IPv4 path at a host that does not
fragment locally: MMS_R = EMTU_R - 20 and MMS_S = EMTU_S - 20 (RFC 1122 3.3.2,
3.3.3), since EMTU_S is never below 68 in a reachable state. -/
theorem maxSizes_answered {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) {k : PathKey} (v4 : k.ipv6 = false) :
    MaxSizes4 cfg st k false (cfg.emtu4 - 20) (st.sendLimit cfg k - 20) := by
  have floor := estimate_floor valid (reach.floor valid) v4
  have limit : 68 ≤ st.sendLimit cfg k := by
    unfold HostPaths.sendLimit
    split
    · exact floor
    · simp only [v4, Bool.false_eq_true, ↓reduceIte]; exact valid.mtu4
  refine ⟨v4, by have := valid.emtu4.1; omega, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- Setting the default TTL (RFC 1122 3.2.1.7) always has an outcome, and a
valid configuration stays valid. -/
theorem defaultTtlSet_valid {cfg : HostConfig} (valid : cfg.Valid) (ttl : Nat) :
    ∃ cfg', DefaultTtlSet cfg ttl cfg' ∧ cfg'.Valid := by
  unfold DefaultTtlSet
  by_cases ok : 0 < ttl ∧ ttl ≤ 255
  · refine ⟨{ cfg with defaultTtl := ttl }, by rw [ite_eq_left ok], ?_⟩
    exact { valid with ttl := ok }
  · exact ⟨cfg, by rw [ite_eq_right ok], valid⟩

/-! ## A run: the host sends, learns, moves and follows

A host at 192.0.2.2/24 with default gateways 192.0.2.1 and 192.0.2.254 and
Path MTU Discovery on sends to 198.51.100.7, off its network. -/

def me4 : List UInt8 := [192, 0, 2, 2]
def gw1 : List UInt8 := [192, 0, 2, 1]
def gw2 : List UInt8 := [192, 0, 2, 254]
def gw3 : List UInt8 := [192, 0, 2, 3]
def far : List UInt8 := [198, 51, 100, 7]
def me6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

def cfg0 : HostConfig :=
  { local4 := fun a => a == me4
    broadcast4 := fun a => a == [192, 0, 2, 255]
    groups4 := fun _ => false
    own6 := fun a => a == me6
    anycast6 := fun _ => false
    groups6 := fun _ => true
    upper4 := fun n => n == 17
    upper6 := fun n => n == 17
    upperHeader := fun n => if n = 6 then 20 else if n = 58 then 4 else 8
    knownOption6 := fun _ => false
    mask4 := fun _ => 0xffffff00
    onLink6 := fun _ => false
    gateways4 := [gw1, gw2]
    gateways6 := []
    mtu4 := 1500, mtu6 := 1500, emtu4 := 1500, emtu6 := 1500
    timeout4 := 60000, mdl := 120000
    defaultTtl := 64, defaultHopLimit := 64
    unreachable6 := true, discover4 := true, discover6 := true }

theorem cfg0_valid : cfg0.Valid := by
  refine
    { mtu4 := by decide, mtu6 := by decide, pmtuPath6 := fun _ h => h
      emtu4 := by decide, emtu6 := by decide
      timeout4 := by decide, mdl := by decide
      gateways := ⟨by decide, by decide⟩
      ttl := by decide, hopLimit := by decide
      icmpHeader := by decide, udpHeader := by decide, tcpHeader := by decide
      local4 := ?_, own6 := ?_, source6 := ⟨me6, by decide⟩
      oldMtu := fun current total header floor => legacyMtu_valid current total header floor
      oldMtuDescends := fun current total header above => legacyMtu_lt current total header above
      allNodes6 := ⟨rfl, rfl⟩, solicitedNodes6 := fun _ _ _ => rfl }
  · intro a h
    have eq : a = me4 := by simpa [cfg0] using h
    subst eq
    decide
  · intro a h
    have eq : a = me6 := by simpa [cfg0] using h
    subst eq
    decide

/-- The datagram a sender means by octets `b`. -/
def sentAs (b : FictionetSpec.Ip.Bytes) : Ipv4Datagram :=
  match FictionetSpec.Ip.ipv4Meaning b true with
  | some d => d
  | none => FictionetSpec.Ip.Witness.meaningOf []

theorem sentAs_meaning {b : FictionetSpec.Ip.Bytes}
    (h : (FictionetSpec.Ip.ipv4Meaning b true).isSome = true) :
    FictionetSpec.Ip.ipv4Meaning b true = some (sentAs b) := by
  unfold sentAs
  cases hm : FictionetSpec.Ip.ipv4Meaning b true with
  | none => rw [hm] at h; cases h
  | some d => rfl

theorem sentAs_encodes {b : FictionetSpec.Ip.Bytes} (plain : FictionetSpec.Ip.Witness.plainValid b = true)
    (whole : b.length = FictionetSpec.Ip.v4TotalLength b)
    (sum : b.take (FictionetSpec.Ip.v4HeaderLen b) =
      FictionetSpec.Ip.withChecksum (b.take (FictionetSpec.Ip.v4HeaderLen b)) 10)
    (defined : (FictionetSpec.Ip.ipv4Meaning b true).isSome = true)
    (noOptions : (sentAs b).header.options = []) : Ipv4Encodes (sentAs b) b := by
  refine ⟨FictionetSpec.Ip.Witness.plainValid_valid plain true, whole, sum, ?_, sentAs_meaning defined⟩
  rw [noOptions]
  intro o ho; cases ho

/-- A UDP datagram of `n` data octets from port 12345 to port 53. -/
def udp (n : Nat) : List UInt8 :=
  [0x30, 0x39, 0, 53, UInt8.ofNat ((n + 8) / 256), UInt8.ofNat ((n + 8) % 256), 0, 0] ++
    List.replicate n 0x61

/-- SEND of `n` UDP data octets to 198.51.100.7 with Don't Fragment set. -/
def req (n : Nat) : Send :=
  { ipv6 := false, source := me4, destination := far, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := true, options := [], payload := udp n }

def k0 : PathKey := sendKey (req 0)

theorem sendKey_req (n : Nat) : sendKey (req n) = k0 := rfl

/-- The octets for `req n` with Identification `ident`. -/
def wire (n ident : Nat) : FictionetSpec.Ip.Bytes :=
  FictionetSpec.Ip.withChecksum
    [0x45, 0, UInt8.ofNat ((n + 28) / 256), UInt8.ofNat ((n + 28) % 256), 0,
      UInt8.ofNat ident, 0x40, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 7] 10 ++ udp n

/-- 76 octets, Identification 1. -/
def d0 : Ipv4Datagram := sentAs (wire 48 1)
/-- 68 octets, Identification 2. -/
def d1 : Ipv4Datagram := sentAs (wire 40 2)

theorem d0_built (clockMs : Nat) : Ipv4Built cfg0 clockMs (req 48) d0 := by
  have opts : d0.header.options = [] := by unfold d0 sentAs; decide +kernel
  refine ⟨rfl, rfl, rfl, by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, ⟨[], none, by decide +kernel, ?_⟩,
    ⟨wire 48 1, sentAs_encodes (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) opts⟩, ?_⟩
  · rw [opts]
    unfold FictionetSpec.Ip.Ipv4OriginatedOptions
    refine ⟨fun _ h => ?_, rfl, fun i _ _ h => ?_⟩
    · cases h
    · simp at h
  · have src : d0.header.src = 0xC0000202 := by unfold d0 sentAs; decide +kernel
    have dst : d0.header.dst = 0xC6336407 := by unfold d0 sentAs; decide +kernel
    have ttl : d0.header.ttl = 64 := by unfold d0 sentAs; decide +kernel
    unfold FictionetSpec.Ip.Ipv4HostMaySend
    simp only [src, dst, ttl, hostAddresses, req, Send.initializing,
      FictionetSpec.Ip.v4IsThisNetwork, FictionetSpec.Ip.v4IsLimitedBroadcast,
      FictionetSpec.Ip.v4IsMulticast, FictionetSpec.Ip.v4IsLoopback]
    decide +kernel

theorem d1_built (clockMs : Nat) : Ipv4Built cfg0 clockMs (req 40) d1 := by
  have opts : d1.header.options = [] := by unfold d1 sentAs; decide +kernel
  refine ⟨rfl, rfl, rfl, by unfold d1 sentAs; decide +kernel, by unfold d1 sentAs; decide +kernel,
    by unfold d1 sentAs; decide +kernel, by unfold d1 sentAs; decide +kernel,
    by unfold d1 sentAs; decide +kernel, by unfold d1 sentAs; decide +kernel,
    by unfold d1 sentAs; decide +kernel, by unfold d1 sentAs; decide +kernel,
    by unfold d1 sentAs; decide +kernel, ⟨[], none, by decide +kernel, ?_⟩,
    ⟨wire 40 2, sentAs_encodes (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) opts⟩, ?_⟩
  · rw [opts]
    unfold FictionetSpec.Ip.Ipv4OriginatedOptions
    refine ⟨fun _ h => ?_, rfl, fun i _ _ h => ?_⟩
    · cases h
    · simp at h
  · have src : d1.header.src = 0xC0000202 := by unfold d1 sentAs; decide +kernel
    have dst : d1.header.dst = 0xC6336407 := by unfold d1 sentAs; decide +kernel
    have ttl : d1.header.ttl = 64 := by unfold d1 sentAs; decide +kernel
    unfold FictionetSpec.Ip.Ipv4HostMaySend
    simp only [src, dst, ttl, hostAddresses, req, Send.initializing,
      FictionetSpec.Ip.v4IsThisNetwork, FictionetSpec.Ip.v4IsLimitedBroadcast,
      FictionetSpec.Ip.v4IsMulticast, FictionetSpec.Ip.v4IsLoopback]
    decide +kernel

def st0 : HostPaths := ⟨[], [], [], []⟩

theorem st0_initial : st0.Initial := ⟨rfl, rfl, rfl, rfl⟩

theorem far_remote : direct cfg0 false me4 far = false := by decide +kernel

/-- 1. SEND: the 76-octet datagram goes to the first default gateway, and the
route cache records it. -/
def st1 : HostPaths := putRoute st0 ⟨k0, gw1⟩

theorem run_sendable : Ipv4Sendable cfg0 st0 0 (req 48) gw1 d0 st1 := by
  refine ⟨d0_built 0, ?_, ?_, fun _ => by unfold d0 sentAs; decide +kernel⟩
  · exact .byDefault gw1 far_remote (fun e h => by simp [st0, HostPaths.route] at h)
      (by decide) (fun ⟨_, f, _⟩ => by simp [st0] at f)
  · rw [sendKey_req]
    have remote : direct cfg0 k0.ipv6 k0.source k0.destination = false := far_remote
    have := cacheSend_ok cfg0 st0 k0 gw1
    simp only [cacheSend, remote, Bool.false_eq_true, ↓reduceIte] at this
    exact this

theorem d0_fits : d0.header.totalLength.toNat ≤ st0.sendLimit cfg0 (sendKey (req 48)) := by
  unfold d0 sentAs; decide +kernel

theorem run_send : Ipv4Send cfg0 st0 0 0 (req 48) (.sent gw1 [d0]) st1 :=
  ⟨d0, run_sendable, Or.inl ⟨d0_fits, rfl⟩⟩

/-- The host that refuses breaks SEND: the datagram could have been sent. -/
theorem refuse_breaks : ¬ Ipv4Send cfg0 st0 0 0 (req 48) .refused st0 :=
  fun ⟨_, no⟩ => no ⟨gw1, d0, st1, run_sendable, d0_fits⟩

/-- The witness host sends here too: it finds the first hop and a datagram. -/
theorem answer_sends : ∃ wire, (send4 cfg0 st0 0 (req 48)).1 = .sent gw1 wire := by
  have hop : firstHop? cfg0 st0 (sendKey (req 48)) = some gw1 := by decide +kernel
  have fits : ∃ d, SendsWhole cfg0 st0 0 (req 48) d :=
    ⟨d0, d0_built 0, fun _ => by unfold d0 sentAs; decide +kernel,
      by unfold d0 sentAs; decide +kernel⟩
  unfold send4
  rw [hop]
  dsimp only
  rw [dite_eq_left fits]
  exact ⟨_, rfl⟩

/-- 2. A Datagram Too Big from a router reporting a next-hop MTU of 68
lowers the path's estimate from 1500 to 68. -/
def st2 : HostPaths := tooBig4Step cfg0 st1 1000 k0 68 76 20

theorem run_tooBig : TooBigReceived4 cfg0 st1 1000 k0 68 76 20 st2 :=
  tooBig4Step_ok cfg0_valid (fun _ => by decide +kernel) 1000 68 76 20

theorem run_tooBig_estimate : st1.estimate cfg0 k0 = 1500 ∧ st2.estimate cfg0 k0 = 68 := by
  decide +kernel

/-- The host that ignores the message breaks the rule. -/
theorem ignoreTooBig4_breaks : ¬ TooBigReceived4 cfg0 st1 1000 k0 68 76 20 st1 := by
  intro h
  have := (tooBig4_estimate rfl rfl h).1.2.2 (by decide)
  revert this
  decide +kernel

/-- 3. Negative advice about the path (ADVISE_DELIVPROB): its gateway is dead. -/
def st3 : HostPaths := adviceStep cfg0 st2 .negative k0

theorem run_advice : AdviceReceived cfg0 st2 .negative k0 st3 := adviceStep_ok _ _ _ _

theorem run_dead : (∃ h, FirstHop cfg0 st3 k0 h) ∧ ∀ h, FirstHop cfg0 st3 k0 h → h ≠ gw1 :=
  dead_gateway_replaced (e := ⟨k0, gw1⟩) (d := gw2) rfl far_remote (by decide +kernel)
    (by decide) (by decide) (by decide) run_advice

/-- The host that ignores the advice breaks the rule. -/
theorem ignoreAdvice_breaks : ¬ AdviceReceived cfg0 st2 .negative k0 st2 := by
  intro h
  unfold AdviceReceived at h
  have route : st2.route k0 = some ⟨k0, gw1⟩ := by decide +kernel
  rw [show k0.ipv6 = false from rfl, show direct cfg0 false k0.source k0.destination = false from
    far_remote, route] at h
  have := h.2.2.1
  revert this
  decide +kernel

/-- 4. SEND of a 68-octet datagram, which fits the new estimate, goes to the
other default gateway. -/
def st4 : HostPaths := putRoute st3 ⟨k0, gw2⟩

theorem run_send2 : Ipv4Send cfg0 st3 2000 2000 (req 40) (.sent gw2 [d1]) st4 := by
  refine ⟨d1, ⟨?_, ?_, ?_, fun _ => by unfold d1 sentAs; decide +kernel⟩,
    Or.inl ⟨by unfold d1 sentAs; decide +kernel, rfl⟩⟩
  · exact d1_built 2000
  · refine .byDefault gw2 far_remote (fun e h => ?_) (by decide) ?_
    · have route : st3.route k0 = some ⟨k0, gw1⟩ := by decide +kernel
      rw [sendKey_req, route] at h
      cases h
      exact ⟨rfl, by decide +kernel, gw2, by decide, by decide +kernel⟩
    · rintro ⟨_, f, _⟩
      revert f
      decide +kernel
  · rw [sendKey_req]
    have remote : direct cfg0 k0.ipv6 k0.source k0.destination = false := far_remote
    have := cacheSend_ok cfg0 st3 k0 gw2
    simp only [cacheSend, remote, Bool.false_eq_true, ↓reduceIte] at this
    exact this

/-- 5. A Redirect from the current first hop, 192.0.2.254, naming 192.0.2.3 on
the host's network, is acceptable and changes the route. -/
def st5 : HostPaths := putRoute st4 ⟨k0, gw3⟩

theorem run_acceptable : RedirectAcceptable4 cfg0 st4 gw2 k0 gw3 := by
  refine ⟨rfl, ⟨me4, by decide, by decide +kernel⟩, far_remote, ?_⟩
  have route : st4.route k0 = some ⟨k0, gw2⟩ := by decide +kernel
  exact .cached ⟨k0, gw2⟩ far_remote route (fun ⟨_, f, _⟩ => by revert f; decide +kernel)

theorem run_redirect : RedirectReceived4 cfg0 st4 gw2 k0 gw3 st5 :=
  ⟨fun _ => putRoute_redirected st4 gw2 k0 gw3, fun _ => Or.inr (putRoute_redirected st4 gw2 k0 gw3)⟩

/-- The host that ignores an acceptable Redirect breaks the rule. -/
theorem ignoreRedirect_breaks : ¬ RedirectReceived4 cfg0 st4 gw2 k0 gw3 st4 := by
  intro h
  have := (h.1 run_acceptable).1
  revert this
  decide +kernel

/-- The run's states are reachable. -/
theorem run_reachable : Reachable cfg0 st5 :=
  .step (.redirect4 gw2 k0 gw3)
    (.step (.send4 2000 2000 (req 40))
      (.step (.advice .negative k0)
        (.step (.unreachable4 4 1000 k0 68 76 20)
          (.step (.send4 0 0 (req 48)) (.initial st0_initial) ⟨_, run_send⟩)
          ⟨fun h => absurd rfl h, fun _ => run_tooBig⟩)
        run_advice)
      ⟨_, run_send2⟩)
    run_redirect

/-! ### The liveness premises hold -/

/-- Unmodified routers answer every datagram with a Too Big without a next-hop
MTU, each quoting a 1500-octet datagram; the witness host answers each with the
plateau search. -/
def oldRouterRun : Nat → HostPaths
  | 0 => st0
  | n + 1 => tooBig4Step cfg0 (oldRouterRun n) 0 k0 0 1500 20

theorem oldRouterRun_step (n : Nat) :
    Reachable cfg0 (oldRouterRun n) ∧
      TooBigReceived4 cfg0 (oldRouterRun n) 0 k0 0 1500 20 (oldRouterRun (n + 1)) := by
  induction n with
  | zero =>
    exact ⟨.initial st0_initial, tooBig4Step_ok cfg0_valid
      (fun v4 => estimate_floor cfg0_valid (floor_initial st0_initial) v4) 0 0 1500 20⟩
  | succ n ih =>
    have reach : Reachable cfg0 (oldRouterRun (n + 1)) :=
      .step (.unreachable4 4 0 k0 0 1500 20) ih.1 ⟨fun h => absurd rfl h, fun _ => ih.2⟩
    exact ⟨reach, tooBig4Step_ok cfg0_valid
      (fun v4 => estimate_floor cfg0_valid (reach.floor cfg0_valid) v4) 0 0 1500 20⟩

/-- The premise of `pmtu4_converges` holds for this run, so it converges. -/
theorem oldRouterRun_converges :
    Ipv4PmtuConverges (fun n => ((oldRouterRun n).estimate cfg0 k0, true)) :=
  pmtu4_converges cfg0_valid rfl rfl oldRouterRun (oldRouterRun_step 0).1
    (fun n => ⟨0, 0, 1500, 20, Or.inl rfl, (oldRouterRun_step n).2⟩)

/-- On it the estimates go 1500, 1006, 508, 296, 68. -/
theorem oldRouterRun_values :
    (List.range 5).map (fun n => (oldRouterRun n).estimate cfg0 k0) = [1500, 1006, 508, 296, 68] := by
  decide +kernel

/-- An IPv6 path of MTU 1400 from an interface of MTU 1500: one Packet Too Big
reporting 1400 brings the estimate down to it. -/
def k6 : PathKey := ⟨true, me6, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9], 0⟩

def v6Run : Nat → HostPaths
  | 0 => st0
  | _ + 1 => tooBig6Step cfg0 st0 0 k6 1400

theorem v6Run_converges : ∃ n, (v6Run n).estimate cfg0 k6 ≤ 1400 := by
  refine pmtu6_converges rfl rfl (by decide) v6Run (fun n more => ?_)
  cases n with
  | zero => exact ⟨0, 1400, Nat.le_refl _, by decide +kernel, tooBig6Step_ok cfg0 st0 0 k6 1400 true⟩
  | succ n =>
    exact absurd more (show ¬ 1400 < (tooBig6Step cfg0 st0 0 k6 1400).estimate cfg0 k6 by
      decide +kernel)

/-- The node that ignores a Packet Too Big it checked against what it sent
breaks RFC 8201 4 ("it must reduce its estimate of the PMTU"). -/
theorem ignoreTooBig6_breaks : ¬ TooBigReceived6 cfg0 st0 0 k6 1400 true st0 := by
  intro h
  have := (tooBig6_estimate rfl rfl (by decide) h).1
  revert this
  decide +kernel

/-- RFC 1191 3 ("it MUST reduce its estimate", "MUST force the PMTU Discovery
process to converge"): a host whose search for routers that report no MTU
keeps the estimate is not a valid host. Before `HostConfig.Valid.oldMtuDescends`
it was (`identity_valid_not_converges`). -/
theorem keepingSearch_invalid : ¬ ({ cfg0 with oldMtu := fun current _ _ => current }).Valid :=
  fun valid => Nat.lt_irrefl 1500 (valid.oldMtuDescends 1500 0 0 (by decide))

end Witness
end FictionetSpec.Ip.Host
