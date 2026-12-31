import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNetTraceStepQuietMeets
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Local packet histories on the capacity-bearing native IP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire (wire)
open IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)
open IpLayerAcceptance.Runs (EchoRequest6 Stops6)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- Parameterized native arrival over any state relation `Rel` at all accepted,
held, refused, and offered-only continuation boundaries. -/
def IpNativeUnifiedArrivesOn
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List IpEv → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes im
  let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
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
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀
    (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) s l h now b

/-- Quiet-tail native arrival with `IpQuietFrom (IpNativeUnifiedRel ...) l₀`. -/
abbrev IpNativeUnifiedArrivesQuiet (apart : Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (l₀ : List IpNativeRoutedEv)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  IpNativeUnifiedArrivesOn c₀ e4₀ g4 g6 six₀
    (IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀) s l h now b

theorem IpNativeUnifiedArrivesOn.imp
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {Rel₁ Rel₂ : StackDriven.IpState im → List IpNativeRoutedEv → List IpEv → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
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

/-- Append a local routed run to the unified history. The post-step route readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_suffix_with_paths
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' due es xs was next but} {s' : StackDriven.IpState im}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q', due := due } (IpLayerId4.hostIds s'.host))
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) { st with q := q', due := due } but)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (settled : SameSettled s s')
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : ∀ r, redirOf s'.host = some r → redirOf s.host = some r)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q'.paths)
    (clean : IpNativeStaticRoutes6Clean r6 q'.paths)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [])
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) { st with q := q', due := due } next but)
    (passes : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h → IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ es) (h ++ xs) := by
      exact (·.append (by simp)))
    (reports : ReportsAt s'.host due := by keeps_reports) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := q', due := due } next but := by
  have runs := atSt.runs.append ids
  exact {
    cfgBase := atSt.cfgBase
    addrs4Eq := atSt.addrs4Eq
    routes4Eq := atSt.routes4Eq
    routes6Eq := atSt.routes6Eq
    places := atSt.places.kept settled.limits
    tables := settled.liveTables_eq.trans atSt.tables
    runs
    inv
    noStale4 := noStale
    clean6 := clean
    redirects := atSt.redirects_after redirect
    hops
    v6_entries := reasm
    kept := kept_native_routed_append runs atSt.kept below above up down
    now_eq := now
    errors := atSt.errors_after limit4 quiet4
    aged
    reports
    control
    passed := passes atSt.passed
  }

/-- Append a local routed run to the unified history. The route and Redirect readbacks carry freshness. -/
theorem IpNativeUnifiedAt.of_routed_suffix
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' due es xs was next but} {s' : StackDriven.IpState im}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
        (crossed : Crossed c₀ (l ++ es) next)
    (own : OwnUntilCame c₀ (l ++ es) q' but)
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q', due := due } (IpLayerId4.hostIds s'.host))
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) { st with q := q', due := due } but)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (settled : SameSettled s s')
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host)
    (routes : q'.paths.routes = st.q.paths.routes)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [] := by rfl)
    (about : es.all unjudged = true ∨
      Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q', due := due } := by exact .inl rfl)
    (passes : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h → IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ es) (h ++ xs) := by
      exact (·.append (by simp)))
    (reports : ReportsAt s'.host due := by keeps_reports) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := q', due := due } next but :=
  atSt.of_routed_suffix_with_paths ids hops inv settled limit4
    (fun _ => redirect.symm.trans)
    (atSt.noStale4.imp id (fun clean e member ipv4 => by
      rw [redirect]
      exact clean e (routes ▸ member) ipv4))
    (atSt.clean6.of_same_routes routes) reasm now aged below above up down quiet4
    (atSt.control.covered crossed own (about.elim (runs_judged ids.runs) id)) passes reports

/-- The same for events outside the host that bring no packet to be judged. -/
theorem IpNativeUnifiedAt.of_unjudged_suffix
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st q' due es xs} {s' : StackDriven.IpState im}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q', due := due } (IpLayerId4.hostIds s'.host))
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) { st with q := q', due := due })
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (settled : SameSettled s s')
    (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host)
    (routes : q'.paths.routes = st.q.paths.routes)
    (reasm : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q'.reasm)
    (now : s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (aged : q'.aged = s'.host.now.val)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (quiet4 : errorTimes4 es = [] := by rfl)
    (about : es.all unjudged = true ∨ Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q', due := due } ∧
      ∀ e ∈ es, HandsNoneBack c₀ e := by exact .inl rfl)
    (passes : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h → IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ es) (h ++ xs) := by
      exact (·.append (by simp)))
    (reports : ReportsAt s'.host due := by keeps_reports)
    (outside : es.any StackAccept.insideOnly = false := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs)
      { st with q := q', due := due } :=
  atSt.of_routed_suffix (atSt.control.crossed.outside outside)
    (atSt.control.own.run ids.runs (fun _ inside _ _ _ is => by subst is; exact List.any_eq_false.mp outside _ inside rfl)
      (.inl (about.elim (fun plain e inside => handsNone_of_unjudged (List.all_eq_true.mp plain e inside)) And.right)))
    ids hops inv settled limit4 redirect routes reasm now aged below above up down quiet4 (about.imp_right And.left) passes reports

/-- IP leaves an IPv6 packet alone while its ring of owed messages is full: the packet is an Echo Request, or has an
error that ends its processing. -/
theorem IpNativeUnifiedAt.leave6 {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} {p : Slice U8} {mc : Bool}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (control : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).controlOnly l (.input (.ipv6 (wire p.val) mc)))
    (full : s.host.icmp.most ≤ s.host.icmp.len)
    (asks : EchoRequest6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) ∨
      ∃ e, Stops6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) e) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l (h ++ [.offered (.Packet (.Ipv6 p mc))]) st :=
  { atSt with
    kept := atSt.kept.offered _
    passed := atSt.passed.leave (ipOwnClock_kept.2 atSt.kept) control fun covered => ⟨st, (atSt.control.reasons covered).control, by
      have ring : st.q.ring ≤ st.q.messages := by
        rw [atSt.inv.ringFrozen, atSt.inv.routed.messages]; exact full
      rw [← atSt.hostConfig_eq] at asks
      exact ⟨ring, asks⟩⟩ }

end StackGlue.Poll
