import StackProofs.Top.Glue.PollNativeRoute4UnsentReplay
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- When a native IPv4 static table is installed and the path invariant
holds, its provisional IPv4 projection keeps every cached row. -/
theorem IpNativeStaticRoutes4Clean.pathView_eq
    {e4 : List Cidr4} {r4 : List routes.Route4} {s : StackDriven.IpState R MB} {paths : HostPaths}
    (clean : IpNativeStaticRoutes4Clean e4 r4 s paths) (installed : r4 ≠ []) :
    staticRoutePathView paths (redirOf s.host) false = paths := by
  unfold staticRoutePathView
  rw [List.filter_eq_self.mpr]
  intro entry member
  apply decide_eq_true
  by_cases is4 : entry.key.ipv6 = false
  · obtain ⟨rs, rd, rt, rg, redirect, key, gateway⟩ := clean.noStaleDefault installed entry member is4
    right
    rw [redirect]
    change some (⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩,
      natBytes 4 rg.val⟩ : RouteEntry) = some entry
    cases entry
    simp only [Option.some.injEq, RouteEntry.mk.injEq]
    exact ⟨key.symm, gateway.symm⟩
  · exact Or.inl is4

/-- A link refusal after an IPv4 header extends the current operational
relation. Installed static routes use its existing routed transition.
The original IP state and its send histories are retained. -/
theorem ipNativeEvolvedAt_headerRefusal_v4
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selected f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es, IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨g, refused, sameReason⟩ := configured_headerRefusal_ok s hd.len f selected
  by_cases empty : r4 = []
  · have liveEmpty := atSt.inv.routes4Take.trans empty
    have rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atSt⟩
    obtain ⟨answer, actual, clause, _, _⟩ :=
      ipNativeEvolvedRel_header_v4_of_empty_r4 rel liveEmpty destination
    have same := Library.ok_inj (actual.symm.trans header)
    obtain ⟨g', native, replay⟩ := (clause hd same).2 f selected
    have sameResult : g' = g := Library.ok_inj (native.symm.trans refused)
    subst g'
    exact ⟨g, refused, sameReason, replay⟩
  · let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    refine ⟨g, refused, sameReason, fun now => ?_⟩
    let time := r.clock l now
    let request := RfcFormIpReading.ipRequestOf rq
    let send := Whole.Ev.send4Unsent time 0 request (sendRefusalOf f)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    obtain ⟨gateway, g', _, native, _, longest, replay, below, above, down, up, timeless⟩ :=
      ipNative_route4_headerRefusal_of_header (c₀ := c₀) (now := time) (why := f) (selected := selected)
        atSt.inv atSt.aged destination header
    have sameResult : g' = g := Library.ok_inj (native.symm.trans refused)
    subst g'
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) gateway none)
      (senderOf c e4 e6 r4 r6 s.host.now rq)
    have pathView := clean.pathView_eq empty
    obtain ⟨transient, step, _⟩ := replay
    have actualStep : Whole.Step cfg ipChoices st.q send transient := by
      simpa only [pathView] using step
    have state := (Whole.step_send4_unsent_facts actualStep).state_eq
    rw [state] at actualStep
    have lpm4 (gw : U32) (eq : gateway = some gw) :
        ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst s.host.now.val (some gw.bv) := by
      refine ⟨(core.num.U32.from_be_bytes da).bv, ?_⟩
      rw [← atSt.aged]
      rw [eq, Option.map_some] at longest
      exact longest
    have routed : IpEvolvedStep c₀ st (sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) gateway none) st :=
      atSt.step_send (by simp [send, Whole.Ev.Reconfig]) rfl rfl lpm4 (by intro _ impossible; cases impossible)
        (.quiet actualStep)
    rw [sameReason] at up
    exact ⟨[sendEv send s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) gateway none],
      ipNativeEvolvedRel_headerRefusal_of_step atSt sameReason routed below above down up timeless now⟩

#print axioms IpNativeStaticRoutes4Clean.pathView_eq
#print axioms ipNativeEvolvedAt_headerRefusal_v4

end StackGlue.Poll
