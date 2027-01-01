import Ip.Facts.HostPaths
import Ip.Facts.Pmtu
import Ip.Facts.Reassemble4
import Ip.Spec.Paths

section

namespace FictionetSpec.Ip.Host
namespace Witness
open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation)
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

theorem defaultHop?_sound {cfg : HostConfig} {st : HostPaths} {k : PathKey} {g : List UInt8}
    (h : defaultHop? cfg st k = some g) :
    g ∈ defaultGateways cfg k.ipv6 ∧ ¬ Replaceable cfg st k.ipv6 g ∧ LinkBroadcastLegal cfg k g := by
  unfold defaultHop? at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2⟩

theorem defaultHop?_complete {cfg : HostConfig} {st : HostPaths} {k : PathKey} {g : List UInt8}
    (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
    (legal : LinkBroadcastLegal cfg k g) :
    (defaultHop? cfg st k).isSome := by
  unfold defaultHop?
  rw [List.find?_isSome]
  refine ⟨g, listed, ?_⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨usable, legal⟩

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
    cases hr : (st.route k).filter (decide <| ·.Stands cfg) with
    | none =>
      rw [hr] at picked
      dsimp only at picked
      obtain ⟨listed, usable, legal⟩ := defaultHop?_sound picked
      exact .byDefault h remote (fun e he stands => by simp [he, stands] at hr) listed usable legal
    | some e =>
      rw [hr] at picked
      dsimp only at picked
      obtain ⟨found, stands⟩ := Option.filter_eq_some_iff.mp hr
      by_cases rep : Replaceable cfg st k.ipv6 e.gateway
      · rw [ite_eq_left rep] at picked
        obtain ⟨listed, usable, legal⟩ := defaultHop?_sound picked
        refine .byDefault h remote (fun e' he' _ => ?_) listed usable legal
        rw [found] at he'
        cases he'
        exact rep
      · rw [ite_eq_right rep] at picked
        by_cases legal : linkBroadcastLegal cfg k e.gateway = true
        · simp only [legal, ↓reduceIte] at picked
          cases picked
          exact .cached e remote found (of_decide_eq_true stands) rep legal
        · have illegal : linkBroadcastLegal cfg k e.gateway = false := by simpa using legal
          simp [illegal] at picked

/-- The witness finds a first hop whenever one exists. -/
theorem firstHop?_complete {cfg : HostConfig} {st : HostPaths} {k : PathKey} {h : List UInt8}
    (hop : FirstHop cfg st k h) : (firstHop? cfg st k).isSome := by
  unfold firstHop?
  cases hop with
  | onLink here => simp [here]
  | cached e remote found stands usable legal =>
    simp only [remote, Bool.false_eq_true, ↓reduceIte, found, Option.filter_some, stands, decide_true, usable,
      show linkBroadcastLegal cfg k e.gateway = true from legal]
    rfl
  | byDefault g remote noEntry listed usable legal =>
    simp only [remote, Bool.false_eq_true, ↓reduceIte]
    cases hr : (st.route k).filter (decide <| ·.Stands cfg) with
    | none => exact defaultHop?_complete listed usable legal
    | some e =>
      obtain ⟨found, stands⟩ := Option.filter_eq_some_iff.mp hr
      simp only [noEntry e found (of_decide_eq_true stands), ↓reduceIte]
      exact defaultHop?_complete listed usable legal

/-- The entry a path has after a send names the hop. -/
theorem sent_entry_gateway (o : Option RouteEntry) (k : PathKey) (hop : List UInt8) :
    ((o.filter (decide <| ·.gateway = hop)).getD ⟨k, hop, none⟩).gateway = hop := by
  cases held : o.filter (decide <| ·.gateway = hop) with
  | none => rfl
  | some e => exact of_decide_eq_true (Option.filter_eq_some_iff.mp held).2

theorem cacheSend_ok (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) :
    CacheAfterSend cfg st k hop (cacheSend cfg st k hop) := by
  unfold cacheSend CacheAfterSend
  by_cases d : direct cfg k.ipv6 k.source k.destination = true
  · simp only [d, ↓reduceIte, Bool.true_eq_false, false_implies, and_true, true_and]
    exact fun e he => Or.inl he
  · simp only [d, Bool.false_eq_true, ↓reduceIte]
    cases held : (st.route k).filter (decide <| ·.gateway = hop) with
    | none => exact ⟨rfl, rfl, rfl, fun _ he => mem_putRoute he, fun _ => route_putRoute st ⟨k, hop, none⟩⟩
    | some e =>
      have found := (Option.filter_eq_some_iff.mp held).1
      obtain rfl : e.key = k := by simpa using List.find?_some found
      exact ⟨rfl, rfl, rfl, fun _ he => .inl ((mem_putRoute he).elim id fun same => same ▸ List.mem_of_find?_eq_some found),
        fun _ => route_putRoute st e⟩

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

theorem advise_ok (st : HostPaths) (sense : Advice) (g : List UInt8) :
    GatewayAdvice st sense g (advise st sense g) := by
  cases sense <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem adviceStep_ok (cfg : HostConfig) (st : HostPaths) (sense : Advice) (k : PathKey) :
    AdviceReceived cfg st sense k (adviceStep cfg st sense k) := by
  unfold AdviceReceived adviceStep
  cases k.ipv6 <;> cases direct cfg false k.source k.destination <;> cases st.route k <;>
    first | rfl | exact advise_ok _ _ _

theorem linkFailureStep_ok (st : HostPaths) (f : StackBoundary.LinkFailure) :
    LinkFailureReceived st f (linkFailureStep st f) := by
  unfold linkFailureStep LinkFailureReceived
  by_cases h : f.ipv6 = false ∧ f.nextHop ≠ f.destination
  · rw [ite_eq_left h]
    exact Or.inr ⟨h.1, h.2, advise_ok _ _ _⟩
  · rw [ite_eq_right h]
    exact Or.inl rfl

theorem after4_ok (cfg : HostConfig) (before reported total header : Nat) (held : Bool) :
    Ipv4PmtuAfterTooBig before (ipv4MtuHint cfg before reported total header)
      (after4 cfg before reported total header) held
      (held || decide (ipv4MtuHint cfg before reported total header < 552)) :=
  floor_step_allowed _ _ held

theorem tooBig4Step_ok {cfg : HostConfig} (_valid : cfg.Valid) {st : HostPaths} {k : PathKey}
    (_floor : k.ipv6 = false → 68 ≤ st.estimate cfg k) (now reported total header : Nat) :
    TooBigReceived4 cfg st now k reported total header
      (tooBig4Step cfg st now k reported total header) := by
  unfold TooBigReceived4 tooBig4Step
  by_cases c : k.ipv6 = false ∧ cfg.discover4 = true
  · rw [ite_eq_left c, ite_eq_left c]
    refine ⟨_, _, after4_ok cfg _ reported total header _, fun r => ?_, putPath_updated _ _⟩
    simp only [after4, ipv4MtuHint, r, ↓reduceIte]
  · rw [ite_eq_right c, ite_eq_right c]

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
  · exact floor_of_paths (h.1 acc).2.2.1 floor
  · rw [h.2 acc]; exact floor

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
    obtain ⟨after, _, rule, -, up⟩ := h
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

theorem ownGateway_marked (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey) :
    MarkedFor cfg st sender k (ownGateway cfg st sender k) := by
  unfold ownGateway MarkedFor
  cases found : st.route k with
  | none => simp
  | some e =>
    by_cases goes : e.Stands cfg ∧ e.gateway = sender
    · cases is : e.insteadOf <;> simp [goes, is, Option.filter]
    · simp only [Option.filter_some, goes, decide_false]
      exact .inr ⟨fun ⟨_, _, same, stands, gateway, _⟩ => goes (Option.some.inj same ▸ ⟨stands, gateway⟩), rfl⟩

theorem putRoute_redirected {cfg : HostConfig} {st : HostPaths} {sender : List UInt8} {k : PathKey} {own : List UInt8}
    (marked : MarkedFor cfg st sender k own) (g : List UInt8) :
    Redirected cfg st sender k g (putRoute st ⟨k, g, some own⟩) :=
  ⟨⟨own, marked, route_putRoute st ⟨k, g, some own⟩, fun _ he => mem_putRoute he⟩, rfl, rfl, Or.inl rfl⟩

/-- Satisfiable: from every reachable state, the witness's answer to every
arrival is one the rules allow. -/
theorem answer_meets {cfg : HostConfig} (valid : cfg.Valid) {st : HostPaths}
    (reach : Reachable cfg st) (ev : Event) (arrival : ev.Arrival) :
    Step cfg st ev (answer cfg st ev) := by
  have floor := reach.floor valid
  cases ev with
  | send4 now clockMs req => exact ⟨_, send4_ok cfg st now clockMs req⟩
  | redirect4 sender k g =>
    by_cases acc : RedirectAcceptable4 cfg st sender k g
    · simp only [answer, acc, ↓reduceIte]
      exact ⟨fun _ => putRoute_redirected (ownGateway_marked cfg st sender k) g, fun refuses => (refuses acc).elim⟩
    · simp only [answer, acc, ↓reduceIte]
      exact ⟨fun accept => (acc accept).elim, fun _ => rfl⟩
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
    Ipv4PmtuAfterTooBig (st.estimate cfg k)
      (ipv4MtuHint cfg (st.estimate cfg k) reported total header)
      (st'.estimate cfg k) (st.floorHeld k) (st'.floorHeld k) ∧
      (reported = 0 → st'.estimate cfg k = min (st.estimate cfg k)
        (max 552 (cfg.oldMtu (st.estimate cfg k) total header))) := by
  unfold TooBigReceived4 at h
  rw [ite_eq_left ⟨v4, disc⟩] at h
  obtain ⟨after, held, rule, old, up⟩ := h
  have est : st'.estimate cfg k = after := by
    simp [HostPaths.estimate, HostPaths.pmtuOf, pmtuKey_v4 v4, up.1]
  have lock : st'.floorHeld k = held := by simp [HostPaths.floorHeld, up.1]
  rw [est, lock]
  exact ⟨rule, old⟩

/-- A smaller report or the old-router search lowers the estimate above
68 or the host clears DF for discovery. -/
theorem tooBig4_descends {cfg : HostConfig} (valid : cfg.Valid) {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported total header : Nat} (v4 : k.ipv6 = false)
    (disc : cfg.discover4 = true) (floor : 68 ≤ st.estimate cfg k)
    (router : reported = 0 ∨ reported < st.estimate cfg k)
    (h : TooBigReceived4 cfg st now k reported total header st') :
    68 ≤ st'.estimate cfg k ∧
      (68 < st.estimate cfg k → st'.floorHeld k = true ∨ st'.estimate cfg k < st.estimate cfg k) := by
  obtain ⟨⟨_, keep, _, below, lock⟩, _⟩ := tooBig4_estimate v4 disc h
  refine ⟨keep floor, fun above => ?_⟩
  have lt : ipv4MtuHint cfg (st.estimate cfg k) reported total header < st.estimate cfg k := by
    unfold ipv4MtuHint
    split
    · exact valid.oldMtuDescends _ total header above
    · omega
  by_cases small : ipv4MtuHint cfg (st.estimate cfg k) reported total header < 552
  · left
    simp [lock, small]
  · exact Or.inr (Nat.lt_of_le_of_lt (below (Nat.le_of_not_lt small)) lt)

/-- RFC 1191 section 3. In an unbroken run of reports about a single path,
discovery eventually sends without DF or the datagrams fit the path. -/
theorem pmtu4_converges {cfg : HostConfig} (valid : cfg.Valid) {k : PathKey}
    (v4 : k.ipv6 = false) (disc : cfg.discover4 = true) (s : Nat → HostPaths)
    (reach : Reachable cfg (s 0))
    (run : ∀ n, ∃ now reported total header,
      (reported = 0 ∨ reported < (s n).estimate cfg k) ∧
        TooBigReceived4 cfg (s n) now k reported total header (s (n + 1))) :
    Ipv4PmtuConverges (fun n => ((s n).estimate cfg k, !(s n).floorHeld k)) := by
  intro pmtu atLeast
  by_contra never
  have active (n : Nat) : (s n).floorHeld k ≠ true ∧ pmtu < (s n).estimate cfg k := by
    constructor
    · intro held
      exact never ⟨n, Or.inl (by simp [held])⟩
    · exact Nat.lt_of_not_ge (fun fits => never ⟨n, Or.inr fits⟩)
  have bound (n : Nat) : 68 ≤ (s n).estimate cfg k ∧
      (s n).estimate cfg k + n ≤ (s 0).estimate cfg k := by
    induction n with
    | zero => exact ⟨estimate_floor valid (reach.floor valid) v4, by simp⟩
    | succ n ih =>
      obtain ⟨_, _, _, _, router, h⟩ := run n
      have step := tooBig4_descends valid v4 disc ih.1 router h
      have lt := (step.2 (Nat.lt_of_le_of_lt atLeast (active n).2)).resolve_left (active (n + 1)).1
      exact ⟨step.1, by omega⟩
  have := bound ((s 0).estimate cfg k)
  omega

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

/-- After negative advice about path `k` (ADVISE_DELIVPROB, RFC 1122 3.4),
routed through gateway `e.gateway`, while another default gateway `d` has not
failed, none of the path's first hops is the dead gateway (RFC 1122 3.3.1.5). -/
theorem dead_gateway_not_first {cfg : HostConfig} {st st' : HostPaths} {k : PathKey}
    {e : RouteEntry} {d : List UInt8} (v4 : k.ipv6 = false)
    (remote : direct cfg false k.source k.destination = false) (entry : st.route k = some e)
    (listed : d ∈ cfg.gateways4) (alive : d ∉ st.failed) (other : d ≠ e.gateway)
    (adv : AdviceReceived cfg st .negative k st') :
    ∀ h, FirstHop cfg st' k h → h ≠ e.gateway := by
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
  intro h hop same
  cases hop with
  | onLink here => rw [here] at remote'; cases remote'
  | cached e' _ found _ usable =>
    rw [route'] at found; cases found; exact usable dead
  | byDefault g _ _ _ usable => exact usable (same ▸ dead)

/-- RFC 1122 3.3.1.5: "If it is the current default that failed, the IP layer
MUST select a different default gateway (assuming more than one default is
known) for the failed route and for establishing new routes." Path `k` is
off the connected networks and routed through gateway `e.gateway`; another
default gateway `d` has not failed, and RFC 1122 3.3.6 lets the path's
datagrams go to it (`LinkBroadcastLegal`). After negative advice about the
path (ADVISE_DELIVPROB, RFC 1122 3.4), the path has a first hop, and none of
its first hops is the dead gateway. -/
theorem dead_gateway_replaced {cfg : HostConfig} {st st' : HostPaths} {k : PathKey}
    {e : RouteEntry} {d : List UInt8} (v4 : k.ipv6 = false)
    (remote : direct cfg false k.source k.destination = false) (entry : st.route k = some e)
    (listed : d ∈ cfg.gateways4) (alive : d ∉ st.failed) (other : d ≠ e.gateway)
    (legal : LinkBroadcastLegal cfg k d)
    (adv : AdviceReceived cfg st .negative k st') :
    (∃ h, FirstHop cfg st' k h) ∧ ∀ h, FirstHop cfg st' k h → h ≠ e.gateway := by
  refine ⟨?_, dead_gateway_not_first v4 remote entry listed alive other adv⟩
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
  exact ⟨d, .byDefault d remote' (fun e' h _ => by rw [route'] at h; cases h; exact dead)
    (by simp [defaultGateways, v4, listed]) (fun ⟨_, f, _⟩ => alive' f) legal⟩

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
  have := dead_gateway_not_first v4 remote entry listed alive other adv hop first
  exact ⟨_, cache.2.2.2.2 (by rw [v4]; exact remote), by rwa [sent_entry_gateway]⟩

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
        some now, false⟩) :=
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

theorem sendKey_req (n : Nat) : sendKey (req n) = k0 := rfl

theorem d0_built (clockMs : Nat) : Ipv4Built cfg0 clockMs (req 48) d0 := by
  have opts : d0.header.options = [] := by unfold d0 sentAs; decide +kernel
  refine ⟨rfl, rfl, rfl, by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, by unfold d0 sentAs; decide +kernel,
    by unfold d0 sentAs; decide +kernel, ⟨[], none, by decide +kernel, ?_⟩, by unfold d0 sentAs; decide +kernel,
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
    by unfold d1 sentAs; decide +kernel, ⟨[], none, by decide +kernel, ?_⟩, by unfold d1 sentAs; decide +kernel,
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

theorem st0_initial : st0.Initial := ⟨rfl, rfl, rfl, rfl⟩

theorem far_remote : direct cfg0 false me4 far = false := by decide +kernel

theorem run_sendable : Ipv4Sendable cfg0 st0 0 (req 48) gw1 d0 st1 := by
  refine ⟨d0_built 0, ?_, ?_, fun _ => by unfold d0 sentAs; decide +kernel⟩
  · exact .byDefault gw1 far_remote (fun e h _ => by simp [st0, HostPaths.route] at h)
      (by decide) (fun ⟨_, f, _⟩ => by simp [st0] at f) (by decide +kernel)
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

theorem run_tooBig : TooBigReceived4 cfg0 st1 1000 k0 68 76 20 st2 :=
  tooBig4Step_ok cfg0_valid (fun _ => by decide +kernel) 1000 68 76 20

theorem run_tooBig_estimate : st1.estimate cfg0 k0 = 1500 ∧ st2.estimate cfg0 k0 = 552 ∧ st2.floorHeld k0 = true := by
  decide +kernel

/-- The same MTU can be held or unheld. A smaller report changes discovery
immediately, and an equal report cannot undo it. -/
theorem run_floor_lock :
    let exactFloor := tooBig4Step cfg0 st1 1000 k0 552 600 20
    let held := tooBig4Step cfg0 exactFloor 1001 k0 551 552 20
    let equalReport := tooBig4Step cfg0 held 1002 k0 552 600 20
    let want : Send := { req 40 with dfMode := .Want }
    exactFloor.estimate cfg0 k0 = 552 ∧ want.df4 (exactFloor.floorHeld k0) = true ∧
    held.estimate cfg0 k0 = 552 ∧ want.df4 (held.floorHeld k0) = false ∧
    want.df4 (equalReport.floorHeld k0) = false ∧
    (req 40).df4 (held.floorHeld k0) = true ∧
    Send.df4 { want with dfMode := .Dont } (exactFloor.floorHeld k0) = false := by
  decide +kernel

/-- The host that ignores the message breaks the rule. -/
theorem ignoreTooBig4_breaks : ¬ TooBigReceived4 cfg0 st1 1000 k0 68 76 20 st1 := by
  intro h
  have := (tooBig4_estimate rfl rfl h).1.2.2.1 (by decide)
  revert this
  decide +kernel

theorem run_advice : AdviceReceived cfg0 st2 .negative k0 st3 := adviceStep_ok _ _ _ _

theorem run_dead : (∃ h, FirstHop cfg0 st3 k0 h) ∧ ∀ h, FirstHop cfg0 st3 k0 h → h ≠ gw1 :=
  dead_gateway_replaced (e := ⟨k0, gw1, none⟩) (d := gw2) rfl far_remote (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide +kernel) run_advice

/-- The host that ignores the advice breaks the rule. -/
theorem ignoreAdvice_breaks : ¬ AdviceReceived cfg0 st2 .negative k0 st2 := by
  intro h
  unfold AdviceReceived at h
  have route : st2.route k0 = some ⟨k0, gw1, none⟩ := by decide +kernel
  rw [show k0.ipv6 = false from rfl, show direct cfg0 false k0.source k0.destination = false from
    far_remote, route] at h
  have := h.2.2.1
  revert this
  decide +kernel

theorem run_send2 : Ipv4Send cfg0 st3 2000 2000 (req 40) (.sent gw2 [d1]) st4 := by
  refine ⟨d1, ⟨?_, ?_, ?_, fun _ => by unfold d1 sentAs; decide +kernel⟩,
    Or.inl ⟨by unfold d1 sentAs; decide +kernel, rfl⟩⟩
  · exact d1_built 2000
  · refine .byDefault gw2 far_remote (fun e h _ => ?_) (by decide) ?_ (by decide +kernel)
    · have route : st3.route k0 = some ⟨k0, gw1, none⟩ := by decide +kernel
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

theorem run_acceptable : RedirectAcceptable4 cfg0 st4 gw2 k0 gw3 := by
  refine ⟨rfl, by decide +kernel, far_remote, ?_, by decide +kernel, by decide, by decide,
    by decide, by decide, by decide⟩
  have route : st4.route k0 = some ⟨k0, gw2, none⟩ := by decide +kernel
  exact .cached ⟨k0, gw2, none⟩ far_remote route (fun _ is => nomatch is) (fun ⟨_, f, _⟩ => by revert f; decide +kernel)
    (by decide +kernel)

theorem run_redirect : RedirectReceived4 cfg0 st4 gw2 k0 gw3 st5 :=
  ⟨fun _ => putRoute_redirected (ownGateway_marked cfg0 st4 gw2 k0) gw3, fun refuses => (refuses run_acceptable).elim⟩

/-- The host that ignores an acceptable Redirect breaks the rule. -/
theorem ignoreRedirect_breaks : ¬ RedirectReceived4 cfg0 st4 gw2 k0 gw3 st4 := by
  intro h
  obtain ⟨⟨_, _, route, _⟩, _⟩ := h.1 run_acceptable
  have := congrArg (Option.map (·.gateway)) route
  revert this
  change (st4.route k0).map (·.gateway) = some gw3 → False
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
    Ipv4PmtuConverges (fun n => ((oldRouterRun n).estimate cfg0 k0, !(oldRouterRun n).floorHeld k0)) :=
  pmtu4_converges cfg0_valid rfl rfl oldRouterRun (oldRouterRun_step 0).1
    (fun n => ⟨0, 0, 1500, 20, Or.inl rfl, (oldRouterRun_step n).2⟩)

/-- The search reaches the floor on the second report. -/
theorem oldRouterRun_values :
    (List.range 5).map (fun n => (oldRouterRun n).estimate cfg0 k0) = [1500, 1006, 552, 552, 552] := by
  decide +kernel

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

end
