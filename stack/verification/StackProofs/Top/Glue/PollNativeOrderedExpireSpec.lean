import StackProofs.Top.Glue.PollNativeIpv4RouteOrder
import StackProofs.Top.Glue.PollNativeStaticRoutes4Clean

/-! Additive operative ordered IPv4 expiry transitions, exact projections,
Redirect-only route-cache cleanliness (`IpNativeStaticRoutes4CacheClean`),
tie-free arrival readiness (`IpEvolvedArriveReadyOrdered`), and shared native
ordered expiry postconditions consumed across prepare, evolved, and low-MTU
fragment expiry sites. Legacy `IpEvolvedStep` and `IpNativeEvolvedStep` remain
unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedExpireSpec

variable {R MB : Usize}

private theorem ord_exp_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Additive ordered transition relation paired with `IpEvolvedStep`: identical
on every non-expiry event, and using `OrderedExpire4ReplyOk` in both the reply
and silence branches of `.configuredExpire4` (for `≥ 576` evolved states where
atomic ICMPv4 Time Exceeded frames always fit in `c₀.mtu`). -/
def IpOrderedEvolvedStep (c₀ : Config) (g4 : List U32) (g6 : List U128)
    (st : IpEvolvedState) : IpEvolvedEv → IpEvolvedState → Prop
  | .configuredExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀ g4 g6
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.first + evolvedTimeout c₀ k ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
              ¬ ∃ fs, OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | ev, st' => IpEvolvedStep c₀ g4 g6 st ev st'

/-- Additive full-range (`68..65535`) native ordered transition relation paired
with `IpNativeEvolvedStep`: identical on every non-expiry event, and using
`OrderedExpire4ReplyOk` together with `Expire4NativeSilence c₀ z` inside
`.configuredExpire4`. -/
def IpNativeOrderedEvolvedStep (c₀ : Config) (g4 : List U32) (g6 : List U128)
    (st : IpEvolvedState) : IpEvolvedEv → IpEvolvedState → Prop
  | .configuredExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀ g4 g6
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.first + evolvedTimeout c₀ k ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨
            ∃ z, r.zero = some z ∧ (cfg.local4 (destination4 z.header) = false ∨
              Expire4NativeSilence c₀ z ∨
              ¬ ∃ fs, OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | ev, st' => IpNativeEvolvedStep c₀ g4 g6 st ev st'

abbrev IpOrderedEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ (fun _ => True)) (IpOrderedEvolvedStep c₀ g4 g6) l st

abbrev IpNativeOrderedEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ six₀ (fun _ => True)) (IpNativeOrderedEvolvedStep c₀ g4 g6) l st

/-- Every `IpOrderedEvolvedStep` embeds unconditionally into `IpNativeOrderedEvolvedStep`. -/
theorem ipOrderedEvolvedStep_imp_native {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (h : IpOrderedEvolvedStep c₀ g4 g6 st ev st') :
    IpNativeOrderedEvolvedStep c₀ g4 g6 st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
    refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
    rcases hbody with ⟨howe, hsil⟩ | hrep
    · left
      refine ⟨howe, ?_⟩
      rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hno⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr hno)⟩))
    · exact Or.inr hrep
  | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
  | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    unfold IpOrderedEvolvedStep at h
    exact ipEvolvedStep_imp_native h

/-- Threshold equivalence (`96 ≤ c₀.mtu.val`): above 95 bytes,
`Expire4NativeSilence` is unconditionally false, so `IpNativeOrderedEvolvedStep`
and `IpOrderedEvolvedStep` coincide identically. -/
theorem ipNativeOrderedEvolvedStep_iff_ordered_of_ge_96 {c₀ : Config} {g4 : List U32} {g6 : List U128}
    (h96 : 96 ≤ c₀.mtu.val) (st : IpEvolvedState) (ev : IpEvolvedEv) (st' : IpEvolvedState) :
    IpNativeOrderedEvolvedStep c₀ g4 g6 st ev st' ↔ IpOrderedEvolvedStep c₀ g4 g6 st ev st' := by
  constructor
  · intro h
    cases ev with
    | configuredExpire4 now k owe =>
      obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
      refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
      rcases hbody with ⟨howe, hsil⟩ | hrep
      · left
        refine ⟨howe, ?_⟩
        rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hnat | hno⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
        · exact absurd hnat (expire4NativeSilence_false_of_ge_96 h96 z)
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr hno⟩))
      · exact Or.inr hrep
    | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
    | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
      unfold IpNativeOrderedEvolvedStep at h
      exact (ipNativeEvolvedStep_iff_evolved_of_ge_96 h96 st _ st').mp h
  · exact ipOrderedEvolvedStep_imp_native

theorem ipNativeOrderedEvolvedStep_eq_ordered_of_ge_96 {c₀ : Config} {g4 : List U32} {g6 : List U128}
    (h96 : 96 ≤ c₀.mtu.val) :
    IpNativeOrderedEvolvedStep c₀ g4 g6 = IpOrderedEvolvedStep c₀ g4 g6 := by
  funext st ev st'
  exact propext (ipNativeOrderedEvolvedStep_iff_ordered_of_ge_96 h96 st ev st')

/-- Exact frame-level empty-route (`st.routes4 = []`) equivalence between
`IpOrderedEvolvedStep` and legacy `IpEvolvedStep`. -/
theorem ipOrderedEvolvedStep_nil_iff {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv} (hnil : st.routes4 = []) :
    IpOrderedEvolvedStep c₀ g4 g6 st ev st' ↔ IpEvolvedStep c₀ g4 g6 st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    unfold IpOrderedEvolvedStep IpEvolvedStep
    rw [hnil]
    constructor <;>
    · rintro ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩
      refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
      rcases hbody with ⟨howe, hsil⟩ | ⟨z, hz, hab, hring, hloc, hrep⟩
      · left; refine ⟨howe, ?_⟩
        rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hno⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr ?_⟩))
          intro ⟨fs, hfs⟩
          exact hno ⟨fs, by first
            | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z fs).mpr hfs
            | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z fs).mp hfs⟩
      · right; refine ⟨z, hz, hab, hring, hloc, ?_⟩
        first
        | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z owe).mp hrep
        | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z owe).mpr hrep
  | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
  | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact Iff.rfl

/-- Exact frame-level empty-route (`st.routes4 = []`) equivalence between
`IpNativeOrderedEvolvedStep` and legacy `IpNativeEvolvedStep`. -/
theorem ipNativeOrderedEvolvedStep_nil_iff {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv} (hnil : st.routes4 = []) :
    IpNativeOrderedEvolvedStep c₀ g4 g6 st ev st' ↔ IpNativeEvolvedStep c₀ g4 g6 st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    unfold IpNativeOrderedEvolvedStep IpNativeEvolvedStep
    rw [hnil]
    constructor <;>
    · rintro ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩
      refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
      rcases hbody with ⟨howe, hsil⟩ | ⟨z, hz, hab, hring, hloc, hrep⟩
      · left; refine ⟨howe, ?_⟩
        rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hnat | hno⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hnat)⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr ?_)⟩))
          intro ⟨fs, hfs⟩
          exact hno ⟨fs, by first
            | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z fs).mpr hfs
            | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z fs).mp hfs⟩
      · right; refine ⟨z, hz, hab, hring, hloc, ?_⟩
        first
        | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z owe).mp hrep
        | exact (orderedExpire4ReplyOk_nil_iff c₀ _ st.routes6 st.q.paths now z owe).mpr hrep
  | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
  | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact Iff.rfl

/-- Exact `Routes4NoBcastTie` projection from `IpOrderedEvolvedStep` to legacy
`IpEvolvedStep`: positive queued frames project via `.toExpire4ReplyOk`, and
hop-refusal silence projects via `exists_orderedExpire4ReplyOk_iff_of_noBcastTie`. -/
theorem ipOrderedEvolvedStep_to_evolved_of_noBcastTie {c₀ c : Config}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (hcfg : st.hostConfig c₀ g4 g6 = hostOf c st.addrs4 e6 g4 g6)
    (htie : Routes4NoBcastTie st.addrs4 st.routes4)
    (h : IpOrderedEvolvedStep c₀ g4 g6 st ev st') :
    IpEvolvedStep c₀ g4 g6 st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
    refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
    rcases hbody with ⟨howe, hsil⟩ | ⟨z, hz, hab, hring, hloc, hrep⟩
    · left; refine ⟨howe, ?_⟩
      rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hno⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr ?_⟩))
        intro hex
        rw [hcfg] at hex hno
        exact hno ((exists_orderedExpire4ReplyOk_iff_of_noBcastTie (c := c) (e4 := st.addrs4)
          (e6 := e6) (r4 := st.routes4) (r6 := st.routes6) (g4 := g4) (g6 := g6) htie).mpr hex)
    · exact Or.inr ⟨z, hz, hab, hring, hloc, hrep.toExpire4ReplyOk⟩
  | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
  | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact h

/-- Exact `Routes4NoBcastTie` projection from `IpNativeOrderedEvolvedStep` to
legacy `IpNativeEvolvedStep`. -/
theorem ipNativeOrderedEvolvedStep_to_native_of_noBcastTie {c₀ c : Config}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {st st' : IpEvolvedState} {ev : IpEvolvedEv}
    (hcfg : st.hostConfig c₀ g4 g6 = hostOf c st.addrs4 e6 g4 g6)
    (htie : Routes4NoBcastTie st.addrs4 st.routes4)
    (h : IpNativeOrderedEvolvedStep c₀ g4 g6 st ev st') :
    IpNativeEvolvedStep c₀ g4 g6 st ev st' := by
  cases ev with
  | configuredExpire4 now k owe =>
    obtain ⟨r, hmem, hk4, htime, hunf, hbody, hst'⟩ := h
    refine ⟨r, hmem, hk4, htime, hunf, ?_, hst'⟩
    rcases hbody with ⟨howe, hsil⟩ | ⟨z, hz, hab, hring, hloc, hrep⟩
    · left; refine ⟨howe, ?_⟩
      rcases hsil with h1 | h2 | h3 | ⟨z, hz, hloc | hnat | hno⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inl hloc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hnat)⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr ?_)⟩))
        intro hex
        rw [hcfg] at hex hno
        exact hno ((exists_orderedExpire4ReplyOk_iff_of_noBcastTie (c := c) (e4 := st.addrs4)
          (e6 := e6) (r4 := st.routes4) (r6 := st.routes6) (g4 := g4) (g6 := g6) htie).mpr hex)
    · exact Or.inr ⟨z, hz, hab, hring, hloc, hrep.toExpire4ReplyOk⟩
  | normal _ | routed _ _ _ _ | routedWrap4 _ _ _ _ _ | routedWrap6 _ _ _ | commit _ _ _ _ _ _
  | configuredOut _ _ | configuredOutUnsent _ _ | configuredReconfig6 _ _ _ _ _ =>
    exact h

/-- Selected-row uniqueness for `OrderedFirstHopWithStatic`: when `OrderedRoute4Match`
identifies the winning IPv4 static route row and no stale non-Redirect route
remains in `paths`, the selected static route hop is uniquely determined. -/
theorem orderedFirstHopWithStatic_static4_unique
    {r4 : List routes.Route4} {now : Nat} {k : PathKey} {gw1 gw2 : U32}
    (h1 : OrderedRoute4Match r4 (addr4 k.destination) now (some gw1))
    (h2 : OrderedRoute4Match r4 (addr4 k.destination) now (some gw2)) :
    gw1 = gw2 :=
  Option.some.inj (h1.unique h2)

/-- Redirect-only IPv4 static-route cache cleanliness, strictly separated from
`Routes4NoBcastTie` / `noBroadcastTie`. Holds after every accepted `Stack.configure`
regardless of whether installed IPv4 static routes contain broadcast ties. -/
structure IpNativeStaticRoutes4CacheClean
    (r4 : List routes.Route4) (s : StackDriven.IpState R MB) (paths : HostPaths) : Prop where
  noStaleDefault : r4 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false →
    ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧
      e.gateway = natBytes 4 rg.val

theorem IpNativeStaticRoutes4CacheClean.of_empty
    (s : StackDriven.IpState R MB) (paths : HostPaths) :
    IpNativeStaticRoutes4CacheClean [] s paths where
  noStaleDefault h := absurd rfl h

theorem IpNativeStaticRoutes4CacheClean.of_same_redir_routes
    {r4 : List routes.Route4} {s s' : StackDriven.IpState R MB} {paths paths' : HostPaths}
    (h : IpNativeStaticRoutes4CacheClean r4 s paths)
    (hRedir : redirOf s'.host = redirOf s.host) (hRoutes : paths'.routes = paths.routes) :
    IpNativeStaticRoutes4CacheClean r4 s' paths' where
  noStaleDefault hr4 e he hv4 := by
    rw [hRedir]; exact h.noStaleDefault hr4 e (hRoutes ▸ he) hv4

theorem IpNativeStaticRoutes4CacheClean.noStaleRoute4
    {r4 : List routes.Route4} {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4CacheClean r4 s paths) :
    r4 = [] ∨ NoStaleRoute4 (redirOf s.host) paths := by
  by_cases hr4 : r4 = []
  · exact Or.inl hr4
  · exact Or.inr (clean.noStaleDefault hr4)

/-- Every accepted `Stack.configure` commit yields `IpNativeStaticRoutes4CacheClean`
unconditionally (zero non-broadcast route restriction). -/
theorem IpNativeStaticRoutes4CacheClean.of_commit
    {c₀ : Config} {g4 : List U32} {g6 : List U128} {before after : IpEvolvedState}
    {gw4 : U32} {gw6 : U128} {e4 : List Cidr4} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {six : Whole.Six} (s : StackDriven.IpState R MB)
    (committed : IpNativeEvolvedStep c₀ g4 g6 before (.commit gw4 gw6 e4 r4 r6 six) after) :
    IpNativeStaticRoutes4CacheClean after.routes4 s after.q.paths := by
  obtain ⟨_, _, rfl⟩ := committed
  exact ⟨fun _ _ member => (List.not_mem_nil member).elim⟩

/-- Native static IPv4 wrap preserves `IpNativeStaticRoutes4CacheClean` both when
the Redirect is unchanged and when its key is evicted. -/
theorem IpNativeStaticRoutes4CacheClean.after_wrap4
    {r4 : List routes.Route4} {s s' : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4CacheClean r4 s paths)
    (transition : redirOf s'.host = redirOf s.host ∨
      ∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧ redirOf s'.host = none) :
    IpNativeStaticRoutes4CacheClean r4 s'
      (persistentPathsAfterWrap4 paths (redirOf s.host) (redirOf s'.host)) := by
  rcases transition with same | ⟨rs, rd, rt, rg, before, after⟩
  · refine clean.of_same_redir_routes same ?_
    rw [same, persistentPathsAfterWrap4_same]
  · refine ⟨fun nonempty row member family => ?_⟩
    rw [before, after, persistentPathsAfterWrap4_cleared] at member
    obtain ⟨original, kept⟩ := List.mem_filter.mp member
    obtain ⟨rs', rd', rt', rg', found, key, _⟩ := clean.noStaleDefault nonempty row original family
    rw [before] at found
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa only [Option.some.injEq, Prod.mk.injEq] using found
    simp [redirectPathKey, key] at kept

/-- Legacy `IpNativeStaticRoutes4Clean` projects directly to `IpNativeStaticRoutes4CacheClean`. -/
theorem IpNativeStaticRoutes4Clean.toCacheClean
    {e4 : List Cidr4} {r4 : List routes.Route4} {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) :
    IpNativeStaticRoutes4CacheClean r4 s paths where
  noStaleDefault := clean.noStaleDefault

/-- Tie-free arrival readiness structure (omitting `noBcastTie4`). -/
structure IpEvolvedArriveReadyOrdered
    (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (now : U64) : Prop where
  noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths
  redirGw4 : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)
  noRedir4 : r4 = [] ∨ s.host.redirect4_set = false
  monoRoutes : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val

theorem IpEvolvedArriveReadyOrdered.of_empty_routes
    {c : Config} {e4 : List Cidr4} {s : StackDriven.IpState R MB}
    {st : IpEvolvedState} {now : U64} :
    IpEvolvedArriveReadyOrdered c e4 [] [] s st now where
  noStale4 := Or.inl rfl
  redirGw4 := Or.inl rfl
  noRedir4 := Or.inl rfl
  monoRoutes := Or.inl ⟨rfl, rfl⟩

theorem IpEvolvedArriveReady.toOrdered
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {now : U64}
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpEvolvedArriveReadyOrdered c e4 r4 r6 s st now where
  noStale4 := ready.noStale4
  redirGw4 := ready.redirGw4
  noRedir4 := ready.noRedir4
  monoRoutes := ready.monoRoutes

theorem IpNativeStaticRoutes4CacheClean.arriveReadyOrdered
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState} {now : U64}
    (clean : IpNativeStaticRoutes4CacheClean r4 s st.q.paths)
    (defRouter : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (redirect : r4 = [] ∨ s.host.redirect4_set = false)
    (clock : s.host.now.val ≤ (callNow now).val) :
    IpEvolvedArriveReadyOrdered c e4 r4 r6 s st now where
  noStale4 := clean.noStaleRoute4
  redirGw4 := defRouter
  noRedir4 := redirect
  monoRoutes := Or.inr clock

/-- The ordered native source selection uses the exact IPv4 address slice and
ordered next-hop readbacks at the same native clock. -/
theorem native_v4_source_for_error4_ordered_of_addr4_lookup
    {c : Config} {e4 : List Cidr4}
    {r4 : List routes.Route4} {s : StackDriven.IpState R MB}
    (addr4 : ∃ addrs,
      (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok addrs ∧
      s.host.v4_len.val ≤ addrs.length ∧ addrs.val.take s.host.v4_len.val = e4)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst)
    (lookup : ∀ origin : U32, ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len src s.host.now = ok selected ∧
      OrderedRoute4Match r4 src.bv s.host.now.val selected ∧
      Host.next_hop4_for_at (ipMem R MB) s.host origin src 0#u8 s.host.now =
        ok (hop4WithStatic c e4 (redirOf s.host) selected origin src 0#u8)) :
    ∃ from_ selected,
      v4.source_for_error4 (ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len src s.host.now = ok selected ∧
      OrderedRoute4Match r4 src.bv s.host.now.val selected ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
        ∀ e ∈ e4, hop4WithStatic c e4 (redirOf s.host) selected e.address src 0#u8 = none) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := addr4
  obtain ⟨selected, htable, hord, hnh_at⟩ :=
    lookup dst
  have hnh : Host.next_hop4_for (ipMem R MB) s.host dst src 0#u8 =
      ok ((hop4WithStatic c e4 (redirOf s.host) selected dst src 0#u8).map
        fun g => .V4 (core.num.U32.to_be_bytes g)) := by
    unfold Host.next_hop4_for; rw [hnh_at, bind_ok]
    cases hop4WithStatic c e4 (redirOf s.host) selected dst src 0#u8 with
    | none => rfl
    | some nh => simp only [Option.map_some, (addrOf_v4 nh).1, bind_ok]
  cases hhopD : hop4WithStatic c e4 (redirOf s.host) selected dst src 0#u8 with
  | some nh =>
    refine ⟨dst, selected, by unfold v4.source_for_error4; rw [hhopD] at hnh; exact ord_exp_bind hnh rfl,
      hloc_d, htable, hord, fun hnone => ?_⟩
    exfalso; rw [hnh_at, hhopD, Result.ok.injEq] at hnone; cases hnone
  | none =>
    have hloop : ∀ (n : Nat) (k : Usize), s.host.v4_len.val - k.val ≤ n →
        ∃ from_,
          v4.source_for_error4_loop (ipMem R MB) s.host.config s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
            s.host.last4 s.host.last6 s.host.limit s.host.limit4 s.host.icmp
            s.host.payload_max s.host.routes4_len s.host.routes6_len s.host.now s.host.last4_until
            s.host.last6_until s.host.routes4 s.host.routes6 s.host.want_wake s.host.redirect4_src
            s.host.redirect4_dst s.host.redirect4_tos s.host.redirect4_set s.host.redirect4_gw
            s.host.groups4_len s.host.groups6_len s.host.groups4 s.host.groups6 s.host.pmtu6
            s.host.path_mtu_entries s.host.has_pmtu4 s.host.has_pmtu6
            s.host.ident4 s.host.ident4_wake s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
            s.host.address_limits s.host.route_limits dst src s4 k = ok from_ ∧
          IsLocal4 e4 from_ ∧
          (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
            ∀ e ∈ (s4.val.take s.host.v4_len.val).drop k.val,
              hop4WithStatic c e4 (redirOf s.host) selected e.address src 0#u8 = none) := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [v4.source_for_error4_loop]
        have hge : ¬ (k < s.host.v4_len) := by show ¬ (k.val < s.host.v4_len.val); omega
        have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
        exact ⟨dst, by simp only [hge, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
      | succ n ih =>
        intro k hk
        rw [v4.source_for_error4_loop]
        by_cases hlt : k < s.host.v4_len
        · have hklt_v : k.val < s.host.v4_len.val := by scalar_tac
          have hklt_s : k.val < s4.length := by omega
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Slice.index_usize_spec s4 k hklt_s)
          have hdrop : (s4.val.take s.host.v4_len.val).drop k.val =
              c1 :: (s4.val.take s.host.v4_len.val).drop (k.val + 1) := by
            have hkl : k.val < (s4.val.take s.host.v4_len.val).length := by
              rw [List.length_take]; simp only [Slice.length] at hs4le; omega
            rw [List.drop_eq_getElem_cons hkl, List.getElem_take, hc1v]
          have hc1_mem : c1 ∈ e4 := by
            rw [← hs4eq]; exact List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self)
          obtain ⟨sel1, _, hord1, hnh1_at⟩ :=
            lookup c1.address
          have hsel1 : sel1 = selected := hord1.unique hord
          rw [hsel1] at hnh1_at
          have hnh1 : Host.next_hop4_for (ipMem R MB) s.host c1.address src 0#u8 =
              ok ((hop4WithStatic c e4 (redirOf s.host) selected c1.address src 0#u8).map
                fun g => .V4 (core.num.U32.to_be_bytes g)) := by
            unfold Host.next_hop4_for; rw [hnh1_at, bind_ok]
            cases hop4WithStatic c e4 (redirOf s.host) selected c1.address src 0#u8 with
            | none => rfl
            | some nh => simp only [Option.map_some, (addrOf_v4 nh).1, bind_ok]
          cases hhop1 : hop4WithStatic c e4 (redirOf s.host) selected c1.address src 0#u8 with
          | some nh =>
            refine ⟨c1.address, ?_, ⟨c1, hc1_mem, rfl⟩, fun hnone => ?_⟩
            · simp only [hlt, ↓reduceIte]; rw [hhop1] at hnh1; exact ord_exp_bind hc1 (ord_exp_bind hnh1 rfl)
            · exfalso; rw [hnh1_at, hhop1, Result.ok.injEq] at hnone; cases hnone
          | none =>
            obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
            obtain ⟨from_, hrec, hloc_f, hall_rest⟩ := ih k1 (by omega)
            refine ⟨from_, ?_, hloc_f, fun hnone e he => ?_⟩
            · simp only [hlt, ↓reduceIte]; rw [hhop1] at hnh1
              exact ord_exp_bind hc1 (ord_exp_bind hnh1 (ord_exp_bind hk1 hrec))
            · rw [hdrop, List.mem_cons] at he
              rcases he with rfl | hrest
              · exact hhop1
              · rw [← hk1v'] at hrest; exact hall_rest hnone e hrest
        · have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
            have hkge : s.host.v4_len.val ≤ k.val := by scalar_tac
            rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
          exact ⟨dst, by simp only [hlt, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
    obtain ⟨from_, hloop_run, hloc_f, hall⟩ := hloop s.host.v4_len.val 0#usize (by omega)
    refine ⟨from_, selected, ?_, hloc_f, htable, hord, fun hnone e he => ?_⟩
    · unfold v4.source_for_error4; rw [hhopD] at hnh
      exact ord_exp_bind hnh (ord_exp_bind hs4 hloop_run)
    · exact hall hnone e (by simpa [hs4eq] using he)

/-- Ordered specification of `v4.source_for_error4`: returns the selected local
source together with the exact winning IPv4 static route `selected` at
`s.host.now`; if the selected source still has no next hop, every local IPv4
address fails `hop4WithStatic` under that same `selected` row (zero
`Routes4NoBcastTie`). -/
theorem native_v4_source_for_error4_ordered_spec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∃ from_ selected,
      v4.source_for_error4 (ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len src s.host.now = ok selected ∧
      OrderedRoute4Match r4 src.bv s.host.now.val selected ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
        ∀ e ∈ e4, hop4WithStatic c e4 (redirOf s.host) selected e.address src 0#u8 = none) :=
  native_v4_source_for_error4_ordered_of_addr4_lookup hinv.addr4 dst src hloc_d
    (fun origin => ipNative_next_hop4_at_ordered_lookup hinv origin src 0#u8 s.host.now)

/-- Shared unified postcondition of native `v4.timed_out` across all three
expiry sites (`prepare`, `≥ 576` evolved, and `68..575` low-MTU fragment). -/
structure NativeOrderedTimedOutPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (now : U64) (r : Reassembly)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.timed_out (ipMem R MB) s.host s.reasm atIdx now = ok h'
  now_eq : h'.now = s.host.now
  want_wake : h'.want_wake = s.host.want_wake
  ident4_wake : h'.ident4_wake = s.host.ident4_wake
  limit_last : h'.limit.last = s.host.limit.last
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count : h'.icmp.count = s.host.icmp.count
  icmp_len : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  reply :
    (owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ q.ring ≤ q.owed.length ∨
      ∃ z, r.zero = some z ∧ ((hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = false ∨
        ((hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧ (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true) ∨
        Expire4NativeSilence c₀ z ∨
        ¬ ∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z fs))) ∨
    (∃ z, r.zero = some z ∧ r.abandoned = false ∧ q.owed.length < q.ring ∧
      (hostOf c e4 e6 g4 g6).local4 (destination4 z.header) = true ∧
      OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 q.paths s.host.now.val z owe)

/-- Shared unified postcondition of `Ip.end_slot` on an expired active IPv4 slot,
producing an exact `IpNativeOrderedEvolvedStep` (`.configuredExpire4` or
`.normal (.expireReasm4 ...)`). -/
structure NativeOrderedEndSlot4Post
    (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (atIdx : Usize) (eff : U64) (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length)
    (h1 : StackHost R MB)
    (r1 : reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
      (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
    (owe : List StackBoundary.Frame) (ev : IpEvolvedEv) : Prop where
  run : Ip.end_slot (ipMem R MB) s atIdx eff = ok { s with host := h1, reasm := r1 }
  ev_kind : ev = .configuredExpire4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe ∨
    (owe = [] ∧ ev = .normal (.expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) []))
  silent : ipEvolvedBelow c₀ ev = [] ∧ ipEvolvedAbove c₀ ev = [] ∧
    ipEvolvedUp c₀ ev = [] ∧ ipEvolvedDown c₀ ev = [] ∧ ipEvolvedTime c₀ ev = some eff.val
  step : ∀ (st : IpEvolvedState),
    st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 →
    st.routes4 = r4 → st.routes6 = r6 → st.q = q →
    IpNativeOrderedEvolvedStep c₀ g4 g6 st ev
      { st with q := { q with
          owed := q.owed ++ owe,
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } }
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
    { q with
      owed := q.owed ++ owe,
      reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) }
  count : r1.count = s.reasm.count
  data_max : r1.data_max = s.reasm.data_max
  holding : r1.holding = s.reasm.holding
  now_eq : h1.now = eff
  want_wake : h1.want_wake = s.host.want_wake
  ident4_wake : h1.ident4_wake = s.host.ident4_wake
  limit_last : h1.limit.last = s.host.limit.last
  last6_eq : h1.last6 = s.host.last6
  last6_until_eq : h1.last6_until = s.host.last6_until
  pmtu6_eq : h1.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h1.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h1.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h1.payload_max = s.host.payload_max
  config_eq : h1.config = s.host.config
  redir_eq : redirOf h1 = redirOf s.host
  icmp_count : h1.icmp.count = s.host.icmp.count
  icmp_len : h1.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 1280
  slots_free : ∀ ss1, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
    ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }

end OrderedExpireSpec

#print axioms ipOrderedEvolvedStep_imp_native
#print axioms ipNativeOrderedEvolvedStep_iff_ordered_of_ge_96
#print axioms ipNativeOrderedEvolvedStep_eq_ordered_of_ge_96
#print axioms ipOrderedEvolvedStep_nil_iff
#print axioms ipNativeOrderedEvolvedStep_nil_iff
#print axioms ipOrderedEvolvedStep_to_evolved_of_noBcastTie
#print axioms ipNativeOrderedEvolvedStep_to_native_of_noBcastTie
#print axioms orderedFirstHopWithStatic_static4_unique
#print axioms IpNativeStaticRoutes4CacheClean.of_empty
#print axioms IpNativeStaticRoutes4CacheClean.of_same_redir_routes
#print axioms IpNativeStaticRoutes4CacheClean.noStaleRoute4
#print axioms IpNativeStaticRoutes4CacheClean.of_commit
#print axioms IpNativeStaticRoutes4CacheClean.after_wrap4
#print axioms IpNativeStaticRoutes4Clean.toCacheClean
#print axioms IpEvolvedArriveReadyOrdered.of_empty_routes
#print axioms IpEvolvedArriveReady.toOrdered
#print axioms IpNativeStaticRoutes4CacheClean.arriveReadyOrdered
#print axioms native_v4_source_for_error4_ordered_of_addr4_lookup
#print axioms native_v4_source_for_error4_ordered_spec

end StackGlue.Poll
