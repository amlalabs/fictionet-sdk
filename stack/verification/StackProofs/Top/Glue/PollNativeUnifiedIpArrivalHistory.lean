import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeUnifiedIpPacketFrame
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNetTraceStepQuietMeets
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Local packet histories on the capacity-bearing native IP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire (wire)
open IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)
open IpLayerAcceptance.Runs (EchoRequest6 Stops6)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Parameterized native arrival over any state relation `Rel` at all accepted,
held, refused, and offered-only continuation boundaries. -/
def IpNativeUnifiedArrivesOn
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
        Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

/-- Exact native arrival with the capacity-bearing unified relation at all
accepted, held, refused, and offered-only continuation boundaries. -/
abbrev IpNativeUnifiedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀
    (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) s l h now b

/-- Quiet-tail native arrival with `IpQuietFrom (IpNativeUnifiedRel ...) l₀`. -/
abbrev IpNativeUnifiedArrivesQuiet
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (l₀ : List IpNativeRoutedEv)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀
    (IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀) s l h now b

theorem IpNativeUnifiedArrivesOn.imp
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {Rel₁ Rel₂ : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    {now : U64} {b : fictionet_interface_packets.ToIp (Slice U8)}
    (ha : IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀ Rel₁ s l h now b)
    (himp : ∀ {s' l' h'}, Rel₁ s' l' h' → Rel₂ s' l' h') :
    IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀ Rel₂ s l h now b := by
  obtain ⟨a, s', run, hands, hdisj⟩ := ha
  refine ⟨a, s', run, hands, ?_⟩
  rcases hdisj with ⟨es, hne, hat, hon, hheld, href⟩ | ⟨ha', howes, es, hctrl, hrel, hat, hon⟩
  · exact Or.inl ⟨es, fun h' => himp (hne h'), hat, hon, fun h' => (hheld h').imp himp,
      fun u hu why hb => let ⟨s'', es', h1, h2, h3, h4⟩ := href u hu why hb; ⟨s'', es', h1, himp h2, h3, h4⟩⟩
  · exact Or.inr ⟨ha', howes, es, hctrl, himp hrel, hat, hon⟩

/-- The clause on a packet left waiting, read off the state that the arrival reached: a control message
for the host that accepts it at IP's own clock there, whether or not the arrival logged an event. -/
theorem IpNativeUnifiedRel.waiting_at_clock {c₀ e4₀ g4 g6 six₀ ctor s l h} {b : Whole.Below}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (control : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly l b) :
    ∃ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st ∧ st.ControlOnlyAt c₀ s.host.now.val b := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨st, atSt.runsInit, by
    rw [atSt.now_eq]; exact ipNativeRoutedRfc_controlOnly.1 control st atSt.runsInit⟩

#print axioms IpNativeUnifiedRel.waiting_at_clock

/-- Append a local routed run to the unified history. The post-step route readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_suffix_with_paths
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' es xs} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' })
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) { st with q := q' })
    (inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host)
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s.host = none → redirOf s'.host = none)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths)
    (clean : IpNativeStaticRoutes6Clean r6 q'.paths)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [])
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) { st with q := q' })
    (taken : ∀ b, .offered b ∉ xs := by simp) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := q' } := by
  have runs := runs_append_list atSt.runs run
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) _ :=
    runs_start_imp (fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  exact {
    cfgBase := atSt.cfgBase
    addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq
    places := atSt.places.kept limits
    runs
    inv
    noStale4 := noStale
    clean6 := clean
    noRedirect := atSt.noRedirect_after redirect
    hops
    lt1280NoV6 := fun mtu => by rw [six]; exact atSt.lt1280NoV6 mtu
    v6_entries := reasm
    kept := kept_native_routed_append runsInit atSt.kept below above up down
    now_eq := now
    errors := atSt.errors_after limit4 quiet4
    aged
    control
    left := atSt.left.append taken
  }

/-- Append a local routed run to the unified history. The route and Redirect readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_suffix
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' es xs} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' })
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) { st with q := q' })
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host)
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host)
    (routes : q'.paths.routes = st.q.paths.routes)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [] := by rfl)
    (about : es.all unjudged = true ∨
      Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' } := by exact .inl rfl)
    (taken : ∀ b, .offered b ∉ xs := by simp) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := q' } :=
  atSt.of_routed_suffix_with_paths run hops inv.toUnified six limits limit4
    redirect.trans
    (atSt.noStale4.imp id (fun clean e member ipv4 => by
      rw [redirect]
      exact clean e (routes ▸ member) ipv4))
    (atSt.clean6.of_same_routes routes) reasm now aged below above up down quiet4
    (atSt.control.covered (about.elim (runs_judged run) id)) taken

/-- IP leaves an IPv6 packet alone while its ring of owed messages is full: the packet is an Echo Request, or has an
error that ends its processing. -/
theorem IpNativeUnifiedAt.leave6 {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {p : Slice U8} {mc : Bool}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (control : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly l (.input (.ipv6 (wire p.val) mc)))
    (full : s.host.icmp.count ≤ s.host.icmp.len)
    (asks : EchoRequest6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) ∨
      ∃ e, Stops6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) e) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l (h ++ [.offered (.Packet (.Ipv6 p mc))]) st :=
  { atSt with
    kept := atSt.kept.offered _
    left := atSt.left.leave atSt.kept control fun covered => ⟨st, (atSt.control covered).control, by
      have inv := atSt.inv.toRoutedInv
      have ring : st.q.ring ≤ st.q.owed.length := by rw [inv.ringFrozen, inv.owed.frames_len]; exact full
      rw [← atSt.hostConfig_eq] at asks
      exact ⟨ring, asks⟩⟩ }

/-- The shadow state has the default router the state has. -/
theorem IpNativeUnifiedAt.shadow_router
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
  unfold Whole.Six.defaultRouter
  rw [atSt.inv.six.gateway, atSt.inv.six.router]
  rfl

/-- Restore the reached Six on a local routed run and append the run to the
original unified history. The post-step route readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_shadow_suffix_with_paths
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' es xs} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 })
      (IpNativeRoutedStep c₀) es { st with q := q' })
    (preservesSix : ∀ e ∈ es, IpNativeRoutedEv.PreservesSix e)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6) q')
    (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host)
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s.host = none → redirOf s'.host = none)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths)
    (clean : IpNativeStaticRoutes6Clean r6 q'.paths)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [] := by rfl)
    (about : es.all unjudged = true ∨
      Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 }) (JudgedStep c₀) es { st with q := q' } :=
        by exact .inl rfl)
    (taken : ∀ b, .offered b ∉ xs := by simp) (still : es.any (·.touchesHops4) = false := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := { q' with six := st.q.six } } := by
  obtain ⟨shadowSix, lifted⟩ := ipNativeRoutedRuns_lift_six preservesSix atSt.inv.six.held atSt.shadow_router run
  have suffix : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es
      { st with q := { q' with six := st.q.six } } := by
    simpa only [withShadowQSix] using lifted
  exact atSt.of_routed_suffix_with_paths suffix (atSt.hops_after suffix still) (atSt.inv.of_shadowStep six (address_limits_eq limits) shadowSix inv) six limits limit4
    redirect noStale clean reasm now aged below above up down quiet4
    (atSt.control.judged (about.elim (runs_judged run) id) preservesSix atSt.inv.six.held atSt.shadow_router) taken

/-- Restore the reached Six on a local routed run and append the run to the
original unified history. The route and Redirect readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_shadow_suffix
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' es xs} {s' : StackDriven.IpState R MB}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (run : Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 })
      (IpNativeRoutedStep c₀) es { st with q := q' })
    (preservesSix : ∀ e ∈ es, IpNativeRoutedEv.PreservesSix e)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s' e6) q')
    (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host)
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host)
    (routes : q'.paths.routes = st.q.paths.routes)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [] := by rfl)
    (about : es.all unjudged = true ∨
      Machines.Rfc.Runs (· = { st with q := withShadowQSix st.q s.host.six e6 }) (JudgedStep c₀) es { st with q := q' } :=
        by exact .inl rfl)
    (taken : ∀ b, .offered b ∉ xs := by simp) (still : es.any (·.touchesHops4) = false := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := { q' with six := st.q.six } } :=
  atSt.of_routed_shadow_suffix_with_paths run preservesSix inv six limits limit4
    redirect.trans
    (atSt.noStale4.imp id (fun clean e member ipv4 => by
      rw [redirect]
      exact clean e (routes ▸ member) ipv4))
    (atSt.clean6.of_same_routes routes) reasm now aged below above up down quiet4 about taken still

end StackGlue.Poll
