import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap6

/-! Recording an actual selected IPv6 header refusal on the unified relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem firstHop6_of_routed_header
    {c e4 e6 r4 r6 g4 g6 s q selected src dst hop tos}
    (inv : IpNativeRoutedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q)
    (clean : IpNativeStaticRoutes6Clean r6 q.paths)
    (longest : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val (selected.map UScalar.bv))
    (native : hop6Of (selected.getD c.gateway6) e6 dst = some hop) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      q.paths ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val) := by
  by_cases empty : r6 = []
  · have chosen : selected = none := by
      cases selected with
      | none => rfl
      | some router =>
        simp only [empty, List.map_nil, Option.map_some, LongestPrefixRoute6] at longest
        obtain ⟨row, belongs, _⟩ := longest
        cases belongs
    subst selected
    have first := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 none _ inv.toEvolvedV6Only.paths src dst tos
    change hop6Of c.gateway6 e6 dst = some hop at native
    rw [native] at first
    exact (firstHop_v6_filter_iff rfl).mp first.1
  · have first := firstHop6_provisional_of_routed (src := src) (tos := tos) inv native
    rwa [clean.staticRoutePathView_eq (redirOf s.host) empty] at first

/-- A selected IPv6 header that is refused below records its exact request,
native first hop, byte count and refusal on the reached native state. -/
theorem IpNativeUnifiedAt.headerRefusal_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (fresh : Last6Fresh r6 s) (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  have shadowConfig : shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    change (hostsOfConfig (st.settings c₀) st.gateway4 st.addrs4 st.groups4 st.groups6 shadow.q.six).now shadow.q.six = _
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six
  let sSh := withShadowSix s e6
  let sClear : StackDriven.IpState R MB :=
    { sSh with host := { sSh.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerSh : Host.header_for (ipMem R MB) sSh.host rq = ok (.Now hd) := by
    change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = ok (.Now hd)
    rwa [host_header_for_sixLim]
  have headerClear : Host.header_for (ipMem R MB) sClear.host rq = ok (.Now hd) :=
    (header_for_v6_eq_cleared sSh rq da destination).trans headerSh
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, src, _, bytes, tos, hop, chosen, _, payBound,
      p0, p43, p44, p46, p50, p51, p59, p60, d0, d1, dmc, s1, smc, srcOk⟩ :=
    ipNative_header6_now_arguments_of_fresh atSt.inv.shadowRouted.toEvolvedV6Only fresh
      atSt.aged destination headerClear
  obtain ⟨selected, longest, hopEq⟩ := chosen
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let cfg := hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) none selected
  let req := RfcFormIpReading.ipRequestOf rq
  let event := Whole.Ev.send6Unsent (r.clock l now) req (sendRefusalOf f)
    (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
  let ev : IpNativeRoutedEv := .evolved (.routed event shadow.q.aged none selected)
  have first : FirstHop cfg shadow.q.paths (sendKey (sendOf rq [])) (addrOf hd.requested.next_hop) := by
    have hopFact := firstHop6_of_routed_header (src := wire sa.val) (tos := rq.tos.val)
      atSt.inv.shadowRouted atSt.clean6 longest hopEq.symm
    rw [hop, (addrOf_v6 nh).2]
    simpa only [cfg, sendKey, sendOf, RfcFormIpReading.ipSendOf, src, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst, u128_from_be_bytes_wire] using hopFact
  have packet : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ fr, Ipv6Built cfg (sendOf rq pay) fr ∧
        hd.requested.bytes.val = fr.bytes.length ∧ hd.requested.tos.val = rq.tos.val := by
    intro pay payLen
    have bound : 40 + pay.length ≤ Usize.max := by
      have limit : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      change 65575 ≤ Usize.max at limit
      omega
    let buf := mkBuf 40 pay bound
    obtain ⟨out, built⟩ := ipv6_built_of_write c e4 e6 st.groups4 st.groups6 rq sa da nh buf src destination
      (by rw [mkBuf_length, payLen]; omega) (by rw [mkBuf_length, payLen]; omega)
      p0 p43 p44 p46 p50 p51 p59 p60 d0 d1 dmc s1 smc srcOk
    have valid := built.built
    rw [show wire (buf.val.drop 40) = pay by rw [wire_drop]; exact mkBuf_drop 40 pay bound] at valid
    refine ⟨⟨natBytes 16 nh.val, wire out.val, rq.tos.val⟩, valid, ?_, congrArg UScalar.val tos⟩
    change hd.requested.bytes.val = (wire out.val).length
    rw [wire_length, show out.val.length = out.length from rfl, built.length_eq, mkBuf_length, payLen, bytes]
  have whole : Whole.Step cfg ipChoices shadow.q event shadow.q := by
    refine Whole.StepSend6UnsentFacts.step ⟨fun pay length => ?_, rfl⟩
    obtain ⟨fr, built, size, traffic⟩ := packet pay length
    rw [show req.send pay = sendOf rq pay from RfcFormIpReading.ipRequestOf_send rq pay]
    have key : sendKey (sendOf rq pay) = sendKey (sendOf rq []) := rfl
    exact ⟨built.1, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
      (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      by rw [key]; exact first, ⟨fr, built, size, traffic⟩⟩
  have step : IpNativeRoutedStep c₀ shadow ev shadow := by
    refine ⟨by simp [event, Whole.Ev.Reconfig], Or.inl rfl, (fun _ h => nomatch h), ?_, shadow.q, ?_, rfl⟩
    · intro router matchRouter
      refine ⟨dst.bv, ?_⟩
      change LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst.bv st.q.aged (some router.bv)
      rw [atSt.routes6Eq, atSt.aged]
      rw [matchRouter] at longest
      exact longest
    · rwa [shadowConfig]
  have localRun : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [ev] shadow := by
    have initial : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [] shadow := .nil rfl
    exact .snoc initial step
  let xs : List IpEv := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]
  have reached := atSt.of_routed_shadow_suffix (xs := xs) localRun
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; trivial)
    atSt.inv.shadowRouted rfl rfl rfl rfl atSt.v6_entries
    (by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]; exact atSt.now_eq)
    atSt.aged
    (by simp [xs, tookBelow, RfcFormIpReading.ipReading, ipSendRefusalOf_eq, ev, event,
      ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [xs, tookAbove, RfcFormIpReading.ipReading, ipSendOf_eq, ev, event, req,
      ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps])
    (by exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, reason]) .nil)
    (by exact .cons (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq]) .nil)
  have timed : r.At (r.clock l now) [ev] := by
    intro e member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from rfl] at time
    cases time
  exact ⟨[ev], ⟨c, e4, e6, r4, r6, _, reached⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k a member _ => atSt.inv.shadowRouted.sound k a member)
      reached.runsInit atSt.inv.shadowRouted.heldNone
      (fun frame member => by rw [← atSt.mtu_eq_base]; exact atSt.inv.shadowRouted.owedWire frame member) timed⟩

#print axioms IpNativeUnifiedAt.headerRefusal_v6

end StackGlue.Poll
