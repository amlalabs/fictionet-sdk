import StackProofs.Top.Glue.PollEntryIpRedirectRoutes
import StackProofs.Top.Glue.PollNativeRoute4OperativeHeader
import StackProofs.Top.Glue.PollEntryIpNativeCacheClock

/-! IPv6 persistent route-cache cleanliness across evolved traces, unconditional
discharge of IPv4 `TooLarge` under `IpNativeStaticRoutes4Clean` (retaining the
active Redirect witness and the native refusal and no-send facts), and the
exact `Last6Fresh` clock boundary (including its first failing transition). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeStaticRoutes6Clean

variable {R MB : Usize}

/-- When live IPv6 static routes are installed, the persistent path cache holds
no IPv6 route entries (only IPv4 entries, such as an active IPv4 Redirect). -/
def IpNativeStaticRoutes6Clean (r6 : List routes.Route6) (paths : HostPaths) : Prop :=
  r6 ≠ [] → ∀ entry ∈ paths.routes, entry.key.ipv6 = false

theorem IpNativeStaticRoutes6Clean.of_empty (paths : HostPaths) :
    IpNativeStaticRoutes6Clean [] paths :=
  fun empty => (empty rfl).elim

theorem IpNativeStaticRoutes6Clean.of_routes_nil (r6 : List routes.Route6) (paths : HostPaths)
    (empty : paths.routes = []) :
    IpNativeStaticRoutes6Clean r6 paths := fun _ _ member => by
  rw [empty] at member
  exact (List.not_mem_nil member).elim

theorem IpNativeStaticRoutes6Clean.of_same_routes {r6 : List routes.Route6}
    {before after : HostPaths} (clean : IpNativeStaticRoutes6Clean r6 before)
    (same : after.routes = before.routes) :
    IpNativeStaticRoutes6Clean r6 after := fun nonempty entry member => by
  rw [same] at member
  exact clean nonempty entry member

theorem IpNativeStaticRoutes6Clean.of_subset_routes {r6 : List routes.Route6}
    {before after : HostPaths} (clean : IpNativeStaticRoutes6Clean r6 before)
    (sub : ∀ entry ∈ after.routes, entry ∈ before.routes ∨ entry.key.ipv6 = false) :
    IpNativeStaticRoutes6Clean r6 after := fun nonempty entry member => by
  rcases sub entry member with old | is4
  · exact clean nonempty entry old
  · exact is4

theorem IpNativeStaticRoutes6Clean.route_v6_none {r6 : List routes.Route6} {paths : HostPaths}
    (clean : IpNativeStaticRoutes6Clean r6 paths) (nonempty : r6 ≠ [])
    {k : PathKey} (is6 : k.ipv6 = true) :
    paths.route k = none := by
  rw [HostPaths.route, List.find?_eq_none]
  intro entry member matched
  have keyEq : entry.key = k := of_decide_eq_true matched
  have is4 := clean nonempty entry member
  rw [keyEq, is6] at is4
  cases is4

theorem IpNativeStaticRoutes6Clean.pathView_eq {r6 : List routes.Route6} {paths : HostPaths}
    (clean : IpNativeStaticRoutes6Clean r6 paths) (nonempty : r6 ≠ []) :
    routedWrap6PathView paths = paths := by
  cases paths with
  | mk routes failed positive pmtu =>
    simp only [routedWrap6PathView, HostPaths.mk.injEq, and_true]
    exact List.filter_eq_self.mpr fun entry member =>
      decide_eq_true (clean nonempty entry member)

theorem routedWrap6PathView_eq_staticRoutePathView
    (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32)) :
    routedWrap6PathView st = staticRoutePathView st redir true := by
  cases st with
  | mk routes failed positive pmtu =>
    simp only [routedWrap6PathView, staticRoutePathView, HostPaths.mk.injEq, and_true]
    apply List.filter_congr
    intro entry _
    by_cases is4 : entry.key.ipv6 = false
    · simp [is4]
    · have is6 : entry.key.ipv6 = true := by cases h : entry.key.ipv6 <;> simp_all
      have notRedir : activeRedirect redir ≠ some entry := by
        intro found
        cases redir with
        | none => simp [activeRedirect] at found
        | some fields =>
          obtain ⟨rs, rd, rt, rg⟩ := fields
          simp only [activeRedirect, Option.map_some, Option.some.injEq] at found
          have key4 : entry.key.ipv6 = false := by rw [← found]; rfl
          rw [is6] at key4
          cases key4
      simp [is6, notRedir]

theorem IpNativeStaticRoutes6Clean.staticRoutePathView_eq {r6 : List routes.Route6}
    {paths : HostPaths} (redir : Option (U32 × U32 × U8 × U32))
    (clean : IpNativeStaticRoutes6Clean r6 paths) (nonempty : r6 ≠ []) :
    staticRoutePathView paths redir true = paths := by
  rw [← routedWrap6PathView_eq_staticRoutePathView]
  exact clean.pathView_eq nonempty

/-! ### Trace-level preservation of `IpNativeStaticRoutes6Clean` -/

/-- Step condition excluding only raw `.normal`/`.routed` IPv6 cache-mutating
`.send6` and `.out` steps while IPv6 static routes are installed. Every actual
native post-commit operation (timer advancement `.age`, `.commit`,
`.configuredReconfig6`, `.routedWrap4`, `.routedWrap6`, `.configuredOut`,
`.configuredOutUnsent`, `.configuredExpire4`, arrivals, refusals, and on-link
route-preserving sends) satisfies this condition. -/
def IpNativeRoutes6CacheCleanStep (st : IpEvolvedState) (e : IpEvolvedEv)
    (st' : IpEvolvedState) : Prop :=
  match e with
  | .normal (.send6 ..) | .routed (.send6 ..) _ _ _ | .taken (.send6 ..) _ _ _ _
  | .normal (.out ..) | .routed (.out ..) _ _ _ | .taken (.out ..) _ _ _ _ =>
      st.routes6 = [] ∨ st'.q.paths.routes = st.q.paths.routes
  | _ => True

private theorem pathUpdated_routes_eq {st st' : HostPaths} {e : PathEntry}
    (h : PathUpdated st e st') : st'.routes = st.routes := h.2.2.1

private theorem tooBigReceived4_routes_eq {cfg : HostConfig} {st st' : HostPaths}
    {now : Nat} {k : PathKey} {rep qt qh : Nat}
    (h : TooBigReceived4 cfg st now k rep qt qh st') : st'.routes = st.routes := by
  unfold TooBigReceived4 at h
  split_ifs at h
  · obtain ⟨_, _, _, _, hupd⟩ := h; exact hupd.2.2.1
  · rw [h]

private theorem tooBigReceived6_routes_eq {cfg : HostConfig} {st st' : HostPaths}
    {now : Nat} {k : PathKey} {rep : Nat} {sent : Bool}
    (h : TooBigReceived6 cfg st now k rep sent st') : st'.routes = st.routes := by
  unfold TooBigReceived6 at h
  split_ifs at h
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, hupd⟩
    · rfl
    · exact hupd.2.2.1
  · rw [h]

private theorem cachedTooBig6_routes_eq {slots : Nat} {cfg : HostConfig} {st st' : HostPaths}
    {now : Nat} {k : PathKey} {rep : Nat} {sent : Bool}
    (h : Whole.cachedTooBig6 slots cfg st now k rep sent st') : st'.routes = st.routes := by
  unfold Whole.cachedTooBig6 at h
  split_ifs at h
  · rw [h]
  · exact tooBigReceived6_routes_eq h

private theorem redirectReceived4_routes_subset {cfg : HostConfig} {st st' : HostPaths}
    {sender : List UInt8} {k : PathKey} {g : List UInt8}
    (hk : k.ipv6 = false) (h : RedirectReceived4 cfg st sender k g st') :
    ∀ entry ∈ st'.routes, entry ∈ st.routes ∨ entry.key.ipv6 = false := by
  by_cases ha : RedirectAcceptable4 cfg st sender k g
  · intro entry member
    rcases (h.1 ha).2.1 entry member with old | rfl
    · exact Or.inl old
    · exact Or.inr hk
  · rcases h.2 ha with rfl | hred
    · exact fun _ hm => Or.inl hm
    · intro entry member
      rcases hred.2.1 entry member with old | rfl
      · exact Or.inl old
      · exact Or.inr hk

private theorem answer4_routes_subset {cfg : HostConfig} {ch : Whole.Choices} {now : Nat}
    {st st' : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame}
    (h : Whole.Answer4 cfg ch now st p link act owe st') :
    ∀ entry ∈ st'.routes, entry ∈ st.routes ∨ entry.key.ipv6 = false := by
  by_cases hacc : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, _, hgood, hbad⟩ := h.1 hacc
    by_cases herr : ∃ e, FictionetSpec.Ip.Icmp4HasError d.payload e
    · rw [(hbad herr).2.2]; exact fun _ hm => Or.inl hm
    · have hno : ∀ e, ¬ FictionetSpec.Ip.Icmp4HasError d.payload e := fun e he => herr ⟨e, he⟩
      obtain ⟨x, spec, _, _, _, _, _, _, _, _, hact⟩ := hgood hno
      cases act with
      | reply out => rw [hact.2]; exact fun _ hm => Or.inl hm
      | updateRoute dst g _ =>
        exact redirectReceived4_routes_subset rfl hact.2
      | toTransport _ cause =>
        cases cause with
        | destinationUnreachable code nextMtu q =>
          have h2 := hact.2
          split_ifs at h2
          · rw [tooBigReceived4_routes_eq h2]; exact fun _ hm => Or.inl hm
          · rw [h2]; exact fun _ hm => Or.inl hm
        | _ => rw [hact.2]; exact fun _ hm => Or.inl hm
      | _ => rw [hact.2]; exact fun _ hm => Or.inl hm
  · rw [(h.2 hacc).2.2]; exact fun _ hm => Or.inl hm

private theorem answer6_routes_eq {cfg : HostConfig} {ch : Whole.Choices} {now : Nat}
    {st st' : HostPaths} {sent6 : List (List UInt8 × List UInt8)}
    {sent6Frag sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {pos : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    {hadFrag : Bool} {slots : Nat}
    (h : Whole.Answer6 cfg ch now st sent6 sent6Frag p pos act owe sent6Frag' st' hadFrag slots) :
    st'.routes = st.routes := by
  by_cases herr : ∃ e, FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
      (slice p pos (limit6 p - pos)) e
  · rw [(h.2 herr).2.2.2]
  · have hno : ∀ e, ¬ FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
        (slice p pos (limit6 p - pos)) e := fun e he => herr ⟨e, he⟩
    obtain ⟨x, refused, _, _, _, hact⟩ := h.1 hno
    cases act with
    | reply _ => rw [hact.2]
    | toUpperLayer _ cause =>
      cases cause with
      | packetTooBig _ _ =>
        have h2 := hact.2.2
        split_ifs at h2
        · rw [h2]
        · exact cachedTooBig6_routes_eq h2
      | _ => rw [hact.2.2]
    | discard =>
      have h2 := hact.2.2
      split_ifs at h2
      · rw [h2]
      · unfold Whole.discardPaths6 at h2
        cases x with
        | packetTooBig _ _ =>
          dsimp only at h2
          split_ifs at h2
          · exact cachedTooBig6_routes_eq h2
          · rw [h2]
        | _ => rw [h2]
    | _ => rw [hact.2.2]

private theorem sendAtCachedLimit4_routes_subset {cfg : HostConfig} {st st' : HostPaths}
    {cache : Whole.Pmtu4Cache} {now clockMs : Nat} {req : Send} {r : Ipv4SendResult}
    (h : Whole.SendAtCachedLimit4 cfg st cache now clockMs req r st') :
    ∀ entry ∈ st'.routes, entry ∈ st.routes ∨ entry.key.ipv6 = false := by
  cases r with
  | sent hop wire =>
    obtain ⟨_, _, d, hsend, _⟩ := h
    intro entry member
    rcases hsend.2.2.1.2.2.2.1 entry member with old | rfl
    · exact Or.inl old
    · exact Or.inr hsend.1.1
  | refused => rw [h.1]; exact fun _ hm => Or.inl hm
  | localError => rw [h]; exact fun _ hm => Or.inl hm

private theorem whole_step_routes_subset {cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {ev : Whole.Ev}
    (hclean : match ev with
      | .send6 .. | .out .. => q'.paths.routes = q.paths.routes
      | _ => True)
    (hstep : Whole.Step cfg ch q ev q') :
    ∀ entry ∈ q'.paths.routes, entry ∈ q.paths.routes ∨ entry.key.ipv6 = false := by
  cases ev with
  | recv4 _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | recv6 _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | reject6 _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | icmp4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, paths, _, hans, _, rfl⟩ := hstep
    exact answer4_routes_subset hans
  | icmp6 _ _ _ _ _ _ =>
    obtain ⟨_, _, paths, _, _, hans, rfl⟩ := hstep
    rw [answer6_routes_eq hans]; exact fun _ hm => Or.inl hm
  | handBack4 _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | handBack6 _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | send4 _ _ _ _ _ _ =>
    obtain ⟨_, paths, hsend, _, _, _, rfl⟩ := hstep
    exact sendAtCachedLimit4_routes_subset hsend
  | send4Unsent _ _ _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | send4Refused _ _ _ _ => rw [hstep.2.2]; exact fun _ hm => Or.inl hm
  | send6 _ _ _ _ => rw [hclean]; exact fun _ hm => Or.inl hm
  | send6Unsent _ _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | send6Refused _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | errorBack _ _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | setLoopback _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | setReassemblyTimeout _ _ =>
    obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep <;> exact fun _ hm => Or.inl hm
  | out _ _ => rw [hclean]; exact fun _ hm => Or.inl hm
  | outUnsent _ _ => obtain ⟨_, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | outTooBig _ _ => obtain ⟨_, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | frag4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep <;> exact fun _ hm => Or.inl hm
  | discardOverlap4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | completeReasm4 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, paths, _, hans, _, rfl⟩ := hstep
    exact answer4_routes_subset hans
  | dropReasm4 _ => obtain ⟨_, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | evictReasm4 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep <;> exact fun _ hm => Or.inl hm
  | expireReasm4 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | frag6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep <;> exact fun _ hm => Or.inl hm
  | completeReasm6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | completeReasmIcmp6 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, paths, _, _, hans, rfl⟩ := hstep
    rw [answer6_routes_eq hans]; exact fun _ hm => Or.inl hm
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | dropReasm6 _ => obtain ⟨_, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | evictReasm6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep <;> exact fun _ hm => Or.inl hm
  | releaseHeld now k packet4 =>
    obtain ⟨_, _, _, _, paths, _, _, _, hrel, _, rfl⟩ := hstep
    split_ifs at hrel
    · rw [hrel]; exact fun _ hm => Or.inl hm
    · cases k with
      | v4 _ _ _ _ => rw [hrel]; exact fun _ hm => Or.inl hm
      | v6 _ _ _ =>
        obtain ⟨_, _, _, _, ⟨_, _, _, htb⟩ | ⟨_, rfl⟩⟩ := hrel
        · rw [cachedTooBig6_routes_eq htb]; exact fun _ hm => Or.inl hm
        · exact fun _ hm => Or.inl hm
  | expireReasm6 _ _ _ => obtain ⟨_, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | advice _ _ =>
    obtain ⟨paths, hadv, rfl⟩ := hstep
    unfold AdviceReceived at hadv
    split at hadv
    · rw [hadv.1]; exact fun _ hm => Or.inl hm
    · rw [hadv]; exact fun _ hm => Or.inl hm
  | linkFailure _ =>
    obtain ⟨paths, hfail, rfl⟩ := hstep
    rcases hfail with rfl | ⟨_, _, hadv⟩
    · exact fun _ hm => Or.inl hm
    · rw [hadv.1]; exact fun _ hm => Or.inl hm
  | linkUnreachable _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | raise _ _ _ => obtain ⟨paths, hraise, rfl⟩ := hstep; rw [hraise.2.2.2.2.2.2.1]; exact fun _ hm => Or.inl hm
  | forget _ _ => obtain ⟨paths, hforg, rfl⟩ := hstep; rw [hforg.2.2.2.1]; exact fun _ hm => Or.inl hm
  | maxSizes _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | setAcquiring4 _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | linkMtu _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | linkAddress _ => rw [hstep]; exact fun _ hm => Or.inl hm
  | pathTooBig _ _ =>
    obtain ⟨paths, _, hrep, rfl⟩ := hstep
    unfold Whole.PathReported at hrep
    split_ifs at hrep
    · rw [hrep.2]; exact fun _ hm => Or.inl hm
    · rw [cachedTooBig6_routes_eq hrep.2]; exact fun _ hm => Or.inl hm
    · rw [hrep.1]; exact fun _ hm => Or.inl hm
    · rw [hrep.1]; exact fun _ hm => Or.inl hm
  | age _ _ _ => rw [hstep.2.2]; exact fun _ hm => Or.inl hm

private theorem takenStep_routes_subset {wide cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {ev : Whole.Ev}
    (hclean : match ev with
      | .send6 .. | .out .. => q'.paths.routes = q.paths.routes
      | _ => True)
    (hstep : TakenStep wide cfg ch q ev q') :
    ∀ entry ∈ q'.paths.routes, entry ∈ q.paths.routes ∨ entry.key.ipv6 = false := by
  cases ev with
  | reject6 _ _ _ _ _ | handBack6 _ _ _ _ _ => rw [hstep.2]; exact fun _ hm => Or.inl hm
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hstep; exact fun _ hm => Or.inl hm
  | _ => exact whole_step_routes_subset hclean (takenStep_plain rfl hstep)

/-- Single-step preservation of `IpNativeStaticRoutes6Clean` across the evolved
native transition relation, explicitly covering timer advancement (`.age`),
route commit (`.commit`), IPv6 link reconfiguration (`.configuredReconfig6`),
both operative wraps (`.routedWrap4` and `.routedWrap6`), configured outputs,
expiries, arrivals, and refusals. -/
theorem ipNativeEvolvedStep_preserves_routes6Clean
    {c₀ : Config}
    {st st' : IpEvolvedState} {e : IpEvolvedEv}
    (clean : IpNativeStaticRoutes6Clean st.routes6 st.q.paths)
    (step : IpNativeEvolvedStep c₀ st e st')
    (stepClean : IpNativeRoutes6CacheCleanStep st e st') :
    IpNativeStaticRoutes6Clean st'.routes6 st'.q.paths := by
  cases e with
  | normal ev =>
    obtain ⟨_, q', hst, rfl⟩ := step
    by_cases hrc : ev.Reconfig
    · cases ev with
      | linkMtu l =>
        rcases hst with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact clean
        · intro _ entry member
          simpa using (List.mem_filter.mp member).2
      | linkAddress r =>
        rcases hst with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact clean
        · intro _ entry member
          simpa using (List.mem_filter.mp member).2
      | _ => simp [Whole.Ev.Reconfig] at hrc
    · have hstep : Whole.Step (st.hostConfig c₀) ipChoices st.q ev q' :=
        (Whole.hostStep_iff hrc).1 hst
      by_cases empty : st.routes6 = []
      · rw [empty]; exact IpNativeStaticRoutes6Clean.of_empty _
      · have hsub := whole_step_routes_subset (by
            cases ev <;> first | trivial | exact stepClean.resolve_left empty) hstep
        exact clean.of_subset_routes hsub
  | routed ev _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, q', hstep, rfl⟩ := step
    by_cases empty : st.routes6 = []
    · rw [empty]; exact IpNativeStaticRoutes6Clean.of_empty _
    · have hsub := whole_step_routes_subset (by
          cases ev <;> first | trivial | exact stepClean.resolve_left empty) hstep
      exact clean.of_subset_routes hsub
  | taken ev _ _ sg4 sg6 =>
    obtain ⟨_, _, _, _, _, _, q', hstep, rfl⟩ := step
    by_cases empty : st.routes6 = []
    · rw [empty]; exact IpNativeStaticRoutes6Clean.of_empty _
    · have hsub := takenStep_routes_subset (by
          cases ev <;> first | trivial | exact stepClean.resolve_left empty) hstep
      exact clean.of_subset_routes hsub
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨_, rfl⟩ := step; exact clean
    | group => obtain ⟨_, _, _, rfl⟩ := step; exact clean
    | timeout =>
      obtain ⟨_, hw, rfl⟩ := step
      obtain ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := (Whole.hostStep_iff (by intro h; cases h)).1 hw <;> exact clean
  | routedWrap4 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbr⟩ := step
    rcases hbr with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, _, rfl⟩, _, _, rfl⟩
    · exact clean.of_same_routes rfl
    · exact clean.of_subset_routes (fun entry member => Or.inl (List.mem_filter.mp member).1)
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, rfl⟩, rfl⟩ := step
    exact clean.of_same_routes rfl
  | commit _ =>
    obtain ⟨_, rfl⟩ := step
    exact fun _ _ member => redirectRoutes_ipv4 member
  | configuredOut _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    exact clean
  | configuredOutUnsent _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact clean
  | configuredExpire4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact clean
  | configuredReconfig6 _ _ _ _ _ =>
    obtain ⟨_, _, hc⟩ := step
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact fun _ entry member => by simpa using (List.mem_filter.mp member).2

/-- Trace-level preservation of `IpNativeStaticRoutes6Clean` across any run of
`IpNativeEvolvedStep` from `ipEvolvedStart` whose steps satisfy
`IpNativeRoutes6CacheCleanStep`. -/
theorem ipNativeEvolvedRuns_routes6Clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {l : List IpEvolvedEv} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeEvolvedStep c₀) l st)
    (cleanSteps : ∀ pre e mid mid',
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeEvolvedStep c₀) pre mid →
      IpNativeEvolvedStep c₀ mid e mid' →
      (∃ post, l = pre ++ e :: post) →
      IpNativeRoutes6CacheCleanStep mid e mid') :
    IpNativeStaticRoutes6Clean st.routes6 st.q.paths := by
  induction runs with
  | nil init =>
    rw [init.2.2.2.1]
    exact IpNativeStaticRoutes6Clean.of_empty _
  | @snoc log mid after ev hprev hstep ih =>
    have hmid := ih (fun pre e s0 s1 hr hs ⟨post, heq⟩ =>
      cleanSteps pre e s0 s1 hr hs ⟨post ++ [ev], by rw [heq]; simp [List.append_assoc]⟩)
    exact ipNativeEvolvedStep_preserves_routes6Clean hmid hstep
      (cleanSteps log ev mid after hprev hstep ⟨[], rfl⟩)

/-! ### Unconditional IPv4 `TooLarge` refusal under `IpNativeStaticRoutes4Clean` -/

/-- Under `IpNativeStaticRoutes4Clean`, any IPv4 `TooLarge` refusal automatically
satisfies `IpNativeV4RefusalOperativeReady`: either `r4 = []`, or the path cache
has no entry at `sendKey (sendOf rq [])`, or the found entry is that of the IPv4 Redirect
in force, whose router is no broadcast address. -/
theorem ipNativeV4RefusalOperativeReady_tooLarge_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {most4 : U32}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da) :
    IpNativeV4RefusalOperativeReady c e4 r4 st rq (.TooLarge most4) ∧
      (∀ entry, r4 ≠ [] → st.q.paths.route (sendKey (sendOf rq [])) = some entry →
        ∃ rs rd rt rg,
          redirOf s.host = some (rs, rd, rt, rg) ∧
          entry = ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩ ∧
          bcastHop4 e4 rg = false) := by
  by_cases empty : r4 = []
  · subst empty
    exact ⟨IpNativeV4RefusalOperativeReady.of_empty_r4, fun _ hne => (hne rfl).elim⟩
  · cases hFind : st.q.paths.route (sendKey (sendOf rq [])) with
    | none =>
      exact ⟨IpNativeV4RefusalOperativeReady.of_route_none hFind,
        fun _ _ hsome => by cases hsome⟩
    | some entry =>
      have hMem : entry ∈ st.q.paths.routes := by
        unfold HostPaths.route at hFind; exact List.mem_of_find?_eq_some hFind
      have hKey : entry.key = sendKey (sendOf rq []) := by
        unfold HostPaths.route at hFind; simpa using List.find?_some hFind
      have hIs4 : entry.key.ipv6 = false := by
        rw [hKey]; simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination]
      obtain ⟨rs, rd, rt, rg, hRedir, hKeyRed, hHopRed⟩ :=
        clean.noStaleDefault empty entry hMem hIs4
      have hSet : s.host.redirect4_set = true := by
        unfold redirOf at hRedir
        split_ifs at hRedir with hs
        exact hs
      have hRgEq : s.host.redirect4_gw = rg := by
        unfold redirOf at hRedir
        simp only [hSet, ↓reduceIte, Option.some.injEq] at hRedir
        exact congrArg (fun x => x.2.2.2) hRedir
      have hRedNb : bcastHop4 e4 rg = false := hRgEq ▸ atSt.inv.redirGateway hSet
      have hEntryEq : entry = ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩ := by
        cases entry; simp only [RouteEntry.mk.injEq]; exact ⟨hKeyRed, hHopRed⟩
      refine ⟨Or.inr ?_, fun entry' _ hsome => ?_⟩
      · cases broadcast : bcastHop4 e4 c.gateway4 with
        | false => exact Or.inl fun _ => rfl
        | true =>
          refine Or.inr fun found same gateway => ?_
          obtain rfl := Option.some.inj (hFind.symm.trans same)
          rw [hEntryEq] at gateway
          have : rg = c.gateway4 :=
            UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) gateway)
          rw [this, broadcast] at hRedNb; cases hRedNb
      obtain rfl := Option.some.inj hsome
      exact ⟨rs, rd, rt, rg, hRedir, hEntryEq, hRedNb⟩

/-- Complete IPv4 `TooLarge` refusal on `IpNativeEvolvedAt` under
`IpNativeStaticRoutes4Clean`: combines the native refusal, the no-send refusal
clause (zero frames emitted, state unchanged), and the explicit active Redirect
witness whenever `r4 ≠ []` and the path cache holds an entry at `sendKey`. -/
theorem ipNativeEvolvedAt_header_tooLarge_v4_of_clean
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {most4 : U32}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4))) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq ∧
      (∀ now : U64, ∃ es,
        IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .up (.never (.TooLarge most4))]) ∧
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es ∧
        OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
          ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)) ∧
      (∀ entry, r4 ≠ [] → st.q.paths.route (sendKey (sendOf rq [])) = some entry →
        ∃ rs rd rt rg,
          redirOf s.host = some (rs, rd, rt, rg) ∧
          entry = ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩ ∧
          bcastHop4 e4 rg = false) := by
  obtain ⟨hReady, hRedWit⟩ := ipNativeV4RefusalOperativeReady_tooLarge_of_clean
    (most4 := most4) atSt clean destination
  have hClause := ipNativeEvolvedAt_header_never_v4 atSt destination header hReady
  refine ⟨hClause, ?_, hRedWit⟩
  obtain ⟨o, hEq, _, _, hNever⟩ := hClause
  have hSame : o = .Never (.TooLarge most4) := Library.ok_inj (hEq.symm.trans header)
  exact hNever (.TooLarge most4) hSame

/-! ### Exact `Last6Fresh` clock boundary and first failing transition -/

/-- Concrete first failing transition for `Last6Fresh`: an IPv4 `wrap` advances
`host.now` without calling `Host.set_now`, leaving `last6` and `last6_until`
unchanged. Whenever `r6 ≠ []`, `last6` holds a cached IPv6 hop, and the IPv4
wrap clock reaches `last6_until`, `Last6Fresh r6` holds before `wrap` and fails
immediately after `wrap`. -/
theorem ipNative_wrap4_breaks_last6Fresh_on_clock_advance
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {rq : IpSend U32 Unit} {sa da : Array U8 4#usize} {now : U64} {out out' : Slice U8}
    {src6 dst6 nh6 : U128}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (nonempty6 : r6 ≠ [])
    (cached6 : s.host.last6 = (src6, dst6, some nh6))
    (freshBefore : s.host.now.val < s.host.last6_until.val)
    (pastDeadline : s.host.last6_until.val ≤ callTime now)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View (ipMem R MB) s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime (ipMem R MB) s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime id issued)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    Last6Fresh r6 s ∧
      ∃ s', (ipLayer R MB).wrap s now rq out = ok (s', out') ∧ ¬ Last6Fresh r6 s' := by
  have hBefore : Last6Fresh r6 s := fun _ _ => freshBefore
  obtain ⟨host_new, hwrap, hnow, _, _, _, _, _, _, _, _, _, _, _, _, _, hlast6, huntil6, _⟩ :=
    ipNativeEvolvedInv_wrap4_exact hinv entries cache floorHeld hfloor hsrc_eq hdst_eq hsrc_ok
      id after hAllocation hw
  refine ⟨hBefore, { s with host := host_new }, hwrap, fun hFreshAfter => ?_⟩
  have hlt := hFreshAfter nonempty6 (by simp [hlast6, cached6])
  change host_new.now.val < host_new.last6_until.val at hlt
  rw [hnow, huntil6] at hlt
  omega

end NativeStaticRoutes6Clean

#print axioms IpNativeStaticRoutes6Clean.of_empty
#print axioms IpNativeStaticRoutes6Clean.of_routes_nil
#print axioms IpNativeStaticRoutes6Clean.of_same_routes
#print axioms IpNativeStaticRoutes6Clean.of_subset_routes
#print axioms IpNativeStaticRoutes6Clean.route_v6_none
#print axioms IpNativeStaticRoutes6Clean.pathView_eq
#print axioms routedWrap6PathView_eq_staticRoutePathView
#print axioms IpNativeStaticRoutes6Clean.staticRoutePathView_eq
#print axioms ipNativeEvolvedStep_preserves_routes6Clean
#print axioms ipNativeEvolvedRuns_routes6Clean
#print axioms ipNativeV4RefusalOperativeReady_tooLarge_of_clean
#print axioms ipNativeEvolvedAt_header_tooLarge_v4_of_clean
#print axioms ipNative_wrap4_breaks_last6Fresh_on_clock_advance

end StackGlue.Poll
