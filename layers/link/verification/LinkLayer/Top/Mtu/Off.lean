import RfcFormLinkCalls

/-! # A link of device MTU below 1280 keeps IPv6 off, in `rfc/link`'s runs

RFC 8200 section 5: "IPv6 requires that every link in the Internet have an
MTU of 1280 octets or greater." `Link.Calls.State.initial` starts a link of
device MTU below 1280 with IPv6 disabled (`ipv6Disabled`). Every event of
`Link.Calls.Step` keeps it disabled, and nothing it queues for IP
(`owedUp`) is an IP packet (`Off`): what it queues are address reports, link
parameters and unreachable next hops. So every state a run of such a link
reaches is `Off` (`runs_off`). -/

open Machines

set_option autoImplicit false

namespace LinkMtu

open _root_.Link.Calls

/-- IPv6 disabled, and nothing owed up an IP packet. -/
def Off (n : NdState) : Prop :=
  n.ipv6Disabled = true ∧ ∀ u ∈ n.owedUp, ∀ x, u ≠ Up.ip x

/-- `Off` reads only `ipv6Disabled` and `owedUp`. -/
theorem Off.of_eq {n n' : NdState} (h : Off n) (hd : n'.ipv6Disabled = n.ipv6Disabled)
    (hu : n'.owedUp = n.owedUp) : Off n' :=
  ⟨hd.trans h.1, hu ▸ h.2⟩

/-- `Off` with more owed up that is no IP packet. -/
theorem Off.of_append {n n' : NdState} (h : Off n) (hd : n'.ipv6Disabled = n.ipv6Disabled)
    {extra : List Up} (hu : n'.owedUp = n.owedUp ++ extra) (he : ∀ u ∈ extra, ∀ x, u ≠ Up.ip x) :
    Off n' := by
  refine ⟨hd.trans h.1, ?_⟩
  rw [hu]
  intro u mem x
  rcases List.mem_append.mp mem with m | m
  · exact h.2 u m x
  · exact he u m x

theorem push_noIp {cap : Option Nat} {owed extra : List Up}
    (ho : ∀ u ∈ owed, ∀ x, u ≠ Up.ip x) (he : ∀ u ∈ extra, ∀ x, u ≠ Up.ip x) :
    ∀ u ∈ pushOwedUp cap owed extra, ∀ x, u ≠ Up.ip x := by
  unfold pushOwedUp
  split
  · exact ho
  · intro u mem x
    rcases List.mem_append.mp mem with m | m
    · exact ho u m x
    · exact he u m x

theorem reports_noIp (reports : List StackBoundary.AddressReport) :
    ∀ u ∈ reports.map Up.report, ∀ x, u ≠ Up.ip x := by
  intro u mem x
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp mem
  exact fun e => Up.noConfusion e

theorem Off.setEntry {n : NdState} (h : Off n) (t : Nat) (a : _root_.Link.Nd.Ip6)
    (e : Option _root_.Link.Nd.Host.Entry) (cf : Bool) : Off (n.setEntry t a e cf) :=
  h.of_eq rfl rfl

theorem Off.setObservedEntry {n : NdState} (h : Off n) (t : Nat) (a : _root_.Link.Nd.Ip6)
    (e : Option _root_.Link.Nd.Host.Entry) (cf : Bool) : Off (n.setObservedEntry t a e cf) :=
  h.of_eq rfl rfl

theorem Off.act {n : NdState} (h : Off n) (a : _root_.Link.Nd.Ip6)
    (acts : List _root_.Link.Nd.Host.Action) (cap : Option Nat) : Off (n.act a acts cap) := by
  refine ⟨h.1, push_noIp h.2 ?_⟩
  intro u mem x
  split at mem
  · rw [List.mem_singleton] at mem
    subst mem
    exact fun e => Up.noConfusion e
  · cases mem

theorem Off.tell {n : NdState} (h : Off n) (cap : Option Nat) (d : Option _root_.Link.Nd.Ip6) :
    Off (n.tell cap d) := by
  unfold NdState.tell
  split
  · exact h
  · exact h.of_append rfl rfl (by
      intro u mem x
      rw [List.mem_singleton] at mem
      subst mem
      exact fun e => Up.noConfusion e)

theorem Off.applyNud {n : NdState} (h : Off n) (cap : Option Nat) (hold t : Nat)
    (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event) : Off (n.applyNud cap hold t a ev) := by
  have hu := (h.setEntry t a (_root_.Link.Nd.Host.nudStep (n.cache a) ev).1 false).act a
    (_root_.Link.Nd.Host.nudStep (n.cache a) ev).2 cap
  unfold NdState.applyNud
  cases ev <;> dsimp only <;> split_ifs <;> first | exact h | exact hu.of_eq rfl rfl

theorem Off.passedNud {n : NdState} (h : Off n) (c : Config) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event) : Off (n.passedNud c t a ev) := by
  have hu := h.applyNud c.resolutionOwedUp c.unreachableMs t a ev
  unfold NdState.passedNud
  split
  · exact hu.of_eq rfl rfl
  · exact hu

theorem Off.afterNud {n : NdState} (h : Off n) (c : Config) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (ev : _root_.Link.Nd.Host.Event) (router : Option _root_.Link.Nd.Ip6) :
    Off (n.afterNud c t a ev router) := by
  have hu := h.passedNud c t a ev
  unfold NdState.afterNud
  dsimp only
  split
  · exact hu.tell _ _
  · exact hu

theorem Off.routersChanged {n n' : NdState} (h : Off n) {cap : Option Nat}
    {d : Option _root_.Link.Nd.Ip6} (hr : n.RoutersChanged cap d n') : Off n' := by
  obtain ⟨-, rfl⟩ := hr
  split
  · exact h
  · exact h.tell _ _

theorem Off.ends {n n' : NdState} (h : Off n) {c : Config} {a : _root_.Link.Nd.Ip6}
    {v : _root_.Link.Nd.Host.DadVerdict} (he : n.Ends c a v n') : Off n' := by
  obtain ⟨own', reports, -, hn⟩ := he
  simp only at hn
  subst hn
  exact ⟨by simp [h.1], push_noIp h.2 (reports_noIp _)⟩

/-- Every event of `rfc/link` keeps `Off`. -/
theorem step_off {c : Config} {q q' : State} {e : Ev} (st : Step c q e q') (h : Off q.nd) :
    Off q'.nd := by
  have hd := h.1
  cases e with
  | station se =>
    obtain ⟨arp', m, -, -, rfl, -, -⟩ := st
    exact h.of_eq rfl rfl
  | ipv6DisabledDrop b f =>
    obtain ⟨-, -, -, -, rfl⟩ := st
    exact h
  | tick t =>
    obtain ⟨-, m, -, rfl⟩ := st
    exact h.of_eq rfl rfl
  | arpResolutionFailed nh =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := st
    exact h.of_append rfl rfl (by
      intro u mem x
      rw [List.mem_singleton] at mem
      subst mem
      exact fun e => Up.noConfusion e)
  | nd b f t ip icmp out dis declined router =>
    obtain ⟨-, -, -, -, hif, m, -, hm⟩ := st
    simp only [hd, Bool.true_eq_false, false_and, ↓reduceIte] at hif
    subst hif
    simp only at hm
    split at hm
    · exact hm.elim
    · obtain ⟨-, rfl⟩ := hm
      exact h.of_eq rfl rfl
  | na t s reply opts ip icmp r w =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | dropUnresolvedNa t s =>
    obtain ⟨-, h6, -⟩ := st
    simp [hd] at h6
  | expireUnresolvedAnycastNa t s =>
    obtain ⟨-, h6, -⟩ := st
    simp [hd] at h6
  | retargetNa s mac =>
    obtain ⟨-, h6, -⟩ := st
    simp [hd] at h6
  | ns t target act opts ip icmp r w =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | nsUnsendable t target act =>
    obtain ⟨-, h6, -⟩ := st
    simp [hd] at h6
  | dadNs t a opts ip icmp r w =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | dadEnd t a =>
    obtain ⟨-, d, -, -, n', m, he, -, rfl⟩ := st
    exact (h.ends he).of_eq rfl rfl
  | rs t opts ip icmp r w =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | nud t a ev router =>
    obtain ⟨-, -, -, m, -, -, rfl⟩ := st
    exact (h.afterNud c t a ev router).of_eq rfl rfl
  | resolve t a =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | send6 t f hop r w =>
    obtain ⟨-, -, h6, -⟩ := st
    simp [hd] at h6
  | collect t a =>
    obtain ⟨-, -, en, m, -, -, -, rfl⟩ := st
    exact (h.setEntry t a none false).of_eq rfl rfl
  | evict t claim a =>
    obtain ⟨-, -, -, -, m, -, hr⟩ := st
    cases claim with
    | peer _ =>
      rcases hr with ⟨en, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact (h.setEntry t a none false).of_eq rfl rfl
      · exact h.of_eq rfl rfl
    | send _ =>
      rcases hr with ⟨en, -, -, -, -, rfl⟩ | ⟨en, -, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact (h.setEntry t a none false).of_eq rfl rfl
      · exact (h.setEntry t a none false).of_append rfl rfl (by
          intro u mem x
          rw [List.mem_singleton] at mem
          subst mem
          exact fun e => Up.noConfusion e)
      · exact h.of_eq rfl rfl
    | router _ =>
      rcases hr with ⟨en, -, -, -, rfl⟩ | ⟨en, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact (h.setEntry t a none false).of_append rfl rfl (by
          intro u mem x
          rw [List.mem_singleton] at mem
          subst mem
          exact fun e => Up.noConfusion e)
      · exact (h.setEntry t a none false).of_eq rfl rfl
      · exact h.of_eq rfl rfl
  | collectDest d =>
    subst st
    exact h.of_eq rfl rfl
  | collectRouter t a router =>
    obtain ⟨-, -, m, -, n', hr, rfl⟩ := st
    refine Off.routersChanged ?_ hr
    exact h.of_eq rfl rfl
  | routerExpires t a router =>
    obtain ⟨-, d, -, -, m, -, n', hr, rfl⟩ := st
    refine Off.routersChanged ?_ hr
    exact h.of_eq rfl rfl
  | age t own' reports =>
    obtain ⟨-, -, m, -, rfl⟩ := st
    exact ⟨h.1, push_noIp h.2 (reports_noIp _)⟩
  | address4 rq =>
    cases rq with
    | install a =>
      subst st
      split
      · exact h.of_eq rfl rfl
      · exact h
    | withdraw a =>
      subst st
      exact h.of_eq rfl rfl
  | request t rq own' reports =>
    obtain ⟨-, m, -, hr⟩ := st
    rcases hr with ⟨-, -, -, rfl⟩ | ⟨-, -, nonce, -, -, rfl⟩
    · exact h.of_eq rfl rfl
    · exact ⟨h.1, push_noIp (cap := c.maxOwedUp) h.2 (reports_noIp reports)⟩
  | confirm t cf =>
    obtain ⟨-, m, -, hr⟩ := st
    rcases hr with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
    · have hr := (h.setObservedEntry t a
        (_root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf)).1
        ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf)).1.any
          (fun x => x.reach == _root_.Link.Nd.Host.Reach.reachable))).act a
        (_root_.Link.Nd.Host.nudStep (q.nd.cache a) (_root_.Link.Nd.Host.Confirm.event cf)).2 none
      exact hr.of_eq rfl rfl
    · exact h.of_eq rfl rfl
  | queryReport a rep =>
    obtain ⟨-, rfl⟩ := st
    exact h
  | queryParameters p =>
    obtain ⟨-, rfl⟩ := st
    exact h
  | sendRefused nh bytes f =>
    obtain ⟨-, rfl⟩ := st
    exact h
  | deviceRefusedSend nh bytes f =>
    subst st
    exact h
  | deviceRefusedOwn f dropped =>
    cases dropped with
    | keep =>
      subst st
      exact h
    | reply r w =>
      obtain ⟨arp', m, -, -, rfl, -⟩ := st
      exact h.of_eq rfl rfl
    | request t target req r w =>
      obtain ⟨arp', m, -, -, rfl, -⟩ := st
      exact h.of_eq rfl rfl
    | na t s reply opts ip icmp r w =>
      obtain ⟨-, -, h6, -⟩ := st
      simp [hd] at h6
    | ns t target act opts ip icmp r w =>
      obtain ⟨-, -, h6, -⟩ := st
      simp [hd] at h6
    | dadNs t a =>
      obtain ⟨-, -, h6, -⟩ := st
      simp [hd] at h6
    | rs t opts ip icmp r w =>
      obtain ⟨-, -, h6, -⟩ := st
      simp [hd] at h6
  | deferred t =>
    obtain ⟨-, m, -, src, -, rfl⟩ := st
    exact h.of_eq rfl rfl
  | up u selected =>
    obtain ⟨pre, post, hq, hs⟩ := st
    have hp : Off { q.nd with owedUp := pre ++ post } := by
      refine ⟨h.1, ?_⟩
      intro v mem x
      apply h.2 v _ x
      rw [hq]
      rcases List.mem_append.mp mem with m | m
      · exact List.mem_append_left _ m
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
    simp only at hs
    split at hs
    · obtain ⟨-, rfl⟩ := hs
      split
      · exact hp
      · exact hp.tell _ _
    · subst hs
      exact hp
  | bareIpIn b out =>
    obtain ⟨-, rfl, -⟩ := st
    exact h
  | bareIpOut f =>
    obtain ⟨-, rfl, -⟩ := st
    exact h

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
