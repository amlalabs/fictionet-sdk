import StackProofs.Top.Glue.PollNativeRoute4OfferedWrapReplay
import StackProofs.Top.Glue.PollNativeRoute4OperativeRefusal

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem send4_step_iff_cache_after_restoring_routes
    {cfg : HostConfig} {q transient after : Whole.State} {now clock : Nat}
    {req : Send} {hop : List UInt8} {dg : Ipv4Datagram} {frame : StackBoundary.Frame}
    {routes : List RouteEntry}
    (step : Whole.Step cfg ipChoices q (.send4 now clock req (.sent hop [dg]) [frame] .sent) transient)
    (restore : after = { transient with paths := { transient.paths with routes := routes } })
    (subset : ∀ entry ∈ routes, entry ∈ q.paths.routes) :
    Whole.Step cfg ipChoices q (.send4 now clock req (.sent hop [dg]) [frame] .sent) after ↔
      (direct cfg req.ipv6 req.source req.destination = false →
        after.paths.route (sendKey req) = some ⟨sendKey req, hop⟩) := by
  constructor
  · intro actual remote
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts actual
    obtain ⟨_, _, _, valid, _⟩ := facts.send
    have pathsEq : after.paths = paths := congrArg Whole.State.paths facts.state_eq
    rw [pathsEq]
    exact valid.2.2.1.2.2.2.2 remote
  · intro compatible
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts step
    obtain ⟨keep, mayForget, built, valid, fits⟩ := facts.send
    have pathsEq : transient.paths = paths := congrArg Whole.State.paths facts.state_eq
    have cache := valid.2.2.1
    have changed : after.paths = { paths with routes := routes } := by
      rw [restore, pathsEq]
    have newCache : CacheAfterSend cfg q.paths (sendKey req) hop after.paths := by
      refine ⟨?_, ?_, ?_, ?_, compatible⟩
      · rw [changed]; exact cache.1
      · rw [changed]; exact cache.2.1
      · rw [changed]; exact cache.2.2.1
      · intro entry member
        rw [changed] at member
        exact Or.inl (subset entry member)
    have afterEq : after = { q with paths := after.paths, sent4 := q.sent4 ++ [(now, cfg.mdl, dg)] } := by
      rw [changed, restore, pathsEq, facts.state_eq]
    exact Whole.StepSend4Facts.step ⟨facts.not_local_error,
      ⟨keep, mayForget, built, ⟨valid.1, valid.2.1, newCache, valid.2.2.2⟩, fits⟩,
      facts.hands_link, facts.result_up, facts.ident_unique, afterEq⟩

/-- The operative IPv4 send with the exact native wrap state exists when
an off-link send already has the required cached first hop. On-link sends
need no cache entry. The criterion applies whether the native wrap retains
or clears a Redirect. -/
theorem ipNativeEvolvedAt_wrap4_iff_cached_firstHop
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths) (installed : r4 ≠ [])
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (out : Slice U8) (size : out.length = hd.requested.bytes.val) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    ∃ selected : Option U32, ∃ s' out' dg,
      let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
      let after := { st.q with
        paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
        sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧ IpNativeStaticRoutes4Clean e4 r4 s' after.paths ∧
      (IpNativeEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) { st with q := after } ↔
        (direct cfg req.ipv6 req.source req.destination = false →
          st.q.paths.route (sendKey req) = some ⟨sendKey req, frame.nextHop⟩)) := by
  obtain ⟨selected, s', out', dg, wrap, _, bytes, payload, clock, longest, inv, cleanAfter, keyKept, branch⟩ :=
    ipNative_route4_wrap_of_offered_header atSt.inv atSt.aged destination header now out size
  let req := sendOf rq (wire (out.val.drop hd.len.val))
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
  let after := { st.q with
    paths := persistentPathsAfterWrap4 st.q.paths (redirOf s.host) (redirOf s'.host)
    sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
  have view := clean.pathView_eq installed
  have restored : ∃ transient routes, Whole.Step cfg ipChoices st.q send transient ∧
      after = { transient with paths := { transient.paths with routes := routes } } ∧
      ∀ entry ∈ routes, entry ∈ st.q.paths.routes := by
    rcases branch with ⟨_, _, replay⟩ | ⟨rs, rd, rt, rg, redirect, _, _, _, _, replay⟩
    · obtain ⟨transient, step, restore⟩ := replay
      exact ⟨transient, st.q.paths.routes, by simpa only [view] using step, restore, fun _ mem => mem⟩
    · obtain ⟨transient, step, restore⟩ := replay
      refine ⟨transient, (redirectEvictedPaths st.q.paths rs rd rt).routes, ?_, restore, ?_⟩
      · rw [← redirect, view] at step
        exact step
      · intro entry member
        exact (List.mem_filter.mp member).1
  obtain ⟨transient, routes, step, restore, subset⟩ := restored
  have whole := send4_step_iff_cache_after_restoring_routes step restore subset
  refine ⟨selected, s', out', dg, wrap, bytes, payload, clock, inv, cleanAfter clean, ?_⟩
  dsimp only
  rw [← keyKept, ← whole]
  constructor
  · intro routed
    obtain ⟨modeled, step, eq⟩ := sendEv_step_inv rfl routed
    have same : modeled = after := (congrArg IpEvolvedState.q eq).symm
    rw [same, atSt.hostConfig_eq] at step
    exact step
  · intro actual
    apply atSt.step_send (by simp [Whole.Ev.Reconfig]) rfl rfl ?_ (by intro _ bad; cases bad) actual
    intro gw equal
    refine ⟨addr4 req.destination, ?_⟩
    rw [← atSt.aged]
    rw [equal, Option.map_some] at longest
    exact longest

#print axioms ipNativeEvolvedAt_wrap4_iff_cached_firstHop

end StackGlue.Poll
