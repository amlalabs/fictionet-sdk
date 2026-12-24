import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap6
import StackProofs.Top.Glue.PollAnyIpSend6Unified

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
native first hop, byte count and refusal on the reached native state, keeping
the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.headerRefusal_v6_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  let sSh := withShadowSix s e6
  let sClear : StackDriven.IpState R MB :=
    { sSh with host := { sSh.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerSh : Host.header_for (ipMem R MB) sSh.host rq = ok (.Now hd) :=
    IpLayerTop.header_now_any_table (ipMem R MB) s.host _ _ header
  have headerClear : Host.header_for (ipMem R MB) sClear.host rq = ok (.Now hd) :=
    (header_for_v6_eq_cleared sSh rq da destination).trans headerSh
  obtain ⟨selected, refused6⟩ := atSt.shadowSendView.unsent6_step atSt.inv.shadowRouted.toEvolvedV6Only
    (fun longest chosen src tos => firstHop6_of_routed_header atSt.inv.shadowRouted atSt.clean6 longest chosen)
    atSt.aged destination headerClear
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let ev : IpNativeRoutedEv := .evolved (sendEv (.send6Unsent (r.clock l now) (RfcFormIpReading.ipRequestOf rq)
    (sendRefusalOf f) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
    s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) none selected)
  obtain ⟨readBelow, readAbove, readUp, readDown, untimed⟩ := sendEv_reads (c₀ := c₀)
    (ev := .send6Unsent (r.clock l now) (RfcFormIpReading.ipRequestOf rq)
      (sendRefusalOf f) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
    (clock := s.host.now) (address := senderOf c e4 e6 r4 r6 s.host.now rq) (sg4 := none) (sg6 := selected)
  have step : IpNativeRoutedStep c₀ shadow ev shadow :=
    ⟨refused6 (r.clock l now) (sendRefusalOf f), IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above (readAbove.trans rfl))⟩
  have localRun : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [ev] shadow := by
    have initial : Machines.Rfc.Runs (· = shadow) (IpNativeRoutedStep c₀) [] shadow := .nil rfl
    exact .snoc initial step
  let xs : List IpEv := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]
  have reached := atSt.of_routed_shadow_suffix (xs := xs) localRun
    (fun _ member => by obtain rfl := List.mem_singleton.mp member; exact sendEv_preservesSix)
    atSt.inv.shadowRouted rfl rfl rfl rfl rfl atSt.v6_entries
    (by rw [IpLayerTop.latest_append, latest_singleton_none _ _ untimed, Nat.max_zero]; exact atSt.now_eq)
    atSt.aged
    (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = _ from readBelow]
        simp [xs, tookBelow, RfcFormIpReading.ipReading, ipSendRefusalOf_eq, ipEvolvedBelow, Whole.whole,
          Machines.Rfc.ofSteps])
    (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from readAbove]
        simp [xs, tookAbove, RfcFormIpReading.ipReading, ipSendOf_eq, ipEvolvedAbove, Whole.whole,
          Machines.Rfc.ofSteps])
    (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from readUp]
        exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq, reason]) .nil)
    (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from readDown]
        exact .cons (by simp [RfcFormIpReading.ipReading, ipAddrOf_eq]) .nil)
    (errorTimes4_request step (readAbove.trans rfl))
    (.inl (unjudged_of_request (readAbove.trans rfl)))
  have timed : r.At (r.clock l now) [ev] := by
    intro e member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from untimed] at time
    cases time
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc (ipEvQuiet_of_evolved_preservesSix sendEv_preservesSix)⟩, timed,
    fun _ later => ipNativeRouted_onTime_from_of_runs atSt.runsInit
      (fun k a member _ => atSt.inv.shadowRouted.sound k a member) reached.runsInit atSt.inv.shadowRouted.heldNone
      (fun frame member => by rw [← atSt.mtu_eq_base]; exact atSt.inv.shadowRouted.owedWire frame member) timed
      rfl later⟩

/-- A selected IPv6 header that is refused below records its exact request,
native first hop, byte count and refusal on the reached native state. -/
theorem IpNativeUnifiedAt.headerRefusal_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer R MB) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨g, refused, reason, rest⟩ := atSt.headerRefusal_v6_quiet .refl destination header f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  obtain ⟨es, hrel, timed, onTime⟩ := rest now
  exact ⟨es, hrel.1, timed, onTime⟩

#print axioms IpNativeUnifiedAt.headerRefusal_v6_quiet
#print axioms IpNativeUnifiedAt.headerRefusal_v6

end StackGlue.Poll
