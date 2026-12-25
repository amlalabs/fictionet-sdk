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

/-- A send that hands down one frame, taken in a view of the routes and with the kept routes put back after
it, is a step of the host just when an off-link send finds its first hop among the kept routes. -/
theorem send4_anyIds4_iff_cache_after_restoring_routes
    {cfg : HostConfig} {q transient after : Whole.State} {now clock : Nat}
    {req : Send} {hop : List UInt8} {dg : Ipv4Datagram} {frame : StackBoundary.Frame}
    {routes : List RouteEntry}
    (step : Whole.StepAnyIds4 cfg ipChoices q (.send4 now clock req (.sent hop [dg]) [frame] .sent) transient)
    (restore : after = { transient with paths := { transient.paths with routes := routes } })
    (subset : ∀ entry ∈ routes, entry ∈ q.paths.routes) :
    Whole.StepAnyIds4 cfg ipChoices q (.send4 now clock req (.sent hop [dg]) [frame] .sent) after ↔
      (direct cfg req.ipv6 req.source req.destination = false →
        after.paths.route (sendKey req) = some ⟨sendKey req, hop⟩) := by
  constructor
  · rintro ⟨s, actual, -⟩ remote
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts actual
    obtain ⟨_, _, _, valid, _⟩ := facts.send
    have pathsEq : after.paths = paths := congrArg Whole.State.paths facts.state_eq
    rw [pathsEq]
    exact valid.2.2.1.2.2.2.2 remote
  · intro compatible
    subst restore
    obtain ⟨s, step, sent⟩ := step
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts step
    obtain ⟨keep, mayForget, built, valid, fits⟩ := facts.send
    obtain rfl : transient.paths = paths := congrArg Whole.State.paths facts.state_eq
    have cache := valid.2.2.1
    have newCache : CacheAfterSend cfg q.paths (sendKey req) hop { transient.paths with routes := routes } :=
      ⟨cache.1, cache.2.1, cache.2.2.1, fun entry member => Or.inl (subset entry member), compatible⟩
    exact ⟨s, Whole.StepSend4Facts.step ⟨facts.not_local_error,
      ⟨keep, mayForget, built, ⟨valid.1, valid.2.1, newCache, valid.2.2.2⟩, fits⟩,
      facts.hands_link, facts.result_up, facts.ident_unique,
      congrArg (fun after : Whole.State => { after with paths := { transient.paths with routes := routes } })
        facts.state_eq⟩, sent⟩

/-- The operative IPv4 send with the exact native wrap state exists when
an off-link send already has the required cached first hop. On-link sends
need no cache entry. -/
theorem ipNativeEvolvedAt_wrap4_iff_cached_firstHop
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
      let after := { st.q with sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' after ∧ IpNativeStaticRoutes4Clean e4 r4 s' after.paths ∧
      (IpEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) { st with q := after } ↔
        (direct cfg req.ipv6 req.source req.destination = false →
          st.q.paths.route (sendKey req) = some ⟨sendKey req, frame.nextHop⟩)) := by
  obtain ⟨selected, s', out', dg, wrap, _, bytes, payload, clock, longest, inv, sameRedir, replay⟩ :=
    ipNative_route4_wrap_of_offered_header atSt.inv atSt.aged destination header now out size
  let req := sendOf rq (wire (out.val.drop hd.len.val))
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) selected none) (senderOf c e4 e6 r4 r6 s.host.now rq)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let send := Whole.Ev.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent
  let after := { st.q with sent4 := st.q.sent4 ++ [(s'.host.now.val, cfg.mdl, dg)] }
  have view := clean.pathView_eq installed
  obtain ⟨transient, step, restore⟩ := replay
  have whole := send4_anyIds4_iff_cache_after_restoring_routes (by simpa only [view] using step) restore
    fun _ member => member
  refine ⟨selected, s', out', dg, wrap, bytes, payload, clock, inv, clean.of_same_redir_routes sameRedir rfl, ?_⟩
  dsimp only
  rw [← whole]
  constructor
  · intro routed
    obtain ⟨modeled, step, eq⟩ := sendEv_step_inv rfl routed
    have same : modeled = after := (congrArg IpEvolvedState.q eq).symm
    rw [same, atSt.hostConfig_eq] at step
    exact step.toAny
  · intro actual
    apply atSt.step_send (by simp [Whole.Ev.Reconfig]) rfl rfl ?_ (by intro _ bad; cases bad)
      (.of_any actual fun _ => inv.sent4Ids.sentCountedAs inv.ident4Key)
    intro gw equal
    refine ⟨addr4 req.destination, ?_⟩
    rw [← atSt.aged]
    rw [equal, Option.map_some] at longest
    exact longest

#print axioms send4_anyIds4_iff_cache_after_restoring_routes
#print axioms ipNativeEvolvedAt_wrap4_iff_cached_firstHop

end StackGlue.Poll
