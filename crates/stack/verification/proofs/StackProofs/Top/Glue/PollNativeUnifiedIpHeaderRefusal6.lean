import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap
import StackProofs.Top.Glue.PollAnyIpSend6Event
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import IpLayer.Top.Routed.PathsHop

/-! Recording an actual selected IPv6 header refusal on the unified relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

private theorem firstHop6_of_routed_header
    {c e4 e6 r4 r6 g4 g6 s q selected src dst hop tos}
    (inv : IpNativeRoutedInv (im := im) c e4 e6 r4 r6 g4 g6 s q)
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
    have first := RoutedPaths.firstHop6_of c e4 e6 g4 g6 none _ inv.toEvolvedV6Only.paths src dst tos
    change hop6Of c.gateway6 e6 dst = some hop at native
    rw [native] at first
    exact (firstHop_v6_filter_iff rfl).mp first.1
  · have first := firstHop6_provisional_of_routed (src := src) (tos := tos) inv native
    rwa [clean.staticRoutePathView_eq (redirOf s.host) empty] at first

/-- A selected IPv6 header that is refused below records its exact request,
native first hop, byte count and refusal on the reached native state, keeping
the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.headerRefusal_v6_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer im) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        ipOffTurn es = [] ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  let sClear : StackDriven.IpState im :=
    { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerClear : Host.header_for (ipMem im) sClear.host rq = ok (.Now hd) :=
    (header_for_v6_eq_cleared s rq da destination).trans header
  obtain ⟨selected, refused6⟩ := atSt.routedAt.sendView.unsent6_step atSt.inv.toEvolvedV6Only
    (fun longest chosen src tos => firstHop6_of_routed_header atSt.inv atSt.clean6 longest chosen)
    atSt.aged destination headerClear
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
  let ev : IpNativeRoutedEv := .evolved (sendEv (.send6Unsent (r.clock l now) (RfcFormIpReading.ipRequestOf rq)
    (sendRefusalOf f) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
    s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) none selected)
  obtain ⟨readBelow, readAbove, readUp, readDown, untimed⟩ := sendEv_reads (c₀ := c₀)
    (ev := .send6Unsent (r.clock l now) (RfcFormIpReading.ipRequestOf rq)
      (sendRefusalOf f) (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
    (clock := s.host.now) (address := senderOf c e4 e6 r4 r6 s.host.now rq) (sg4 := none) (sg6 := selected)
  have step : IpNativeRoutedStep c₀ st ev st :=
    ⟨refused6 (r.clock l now) (sendRefusalOf f), IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above (readAbove.trans rfl))⟩
  have localRun := CountedRun.one (c₀ := c₀) (i' := IpLayerId4.hostIds s.host) step (sendEv_ids (.still rfl))
  let xs : List IpEv := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]
  have reached := atSt.of_unjudged_suffix (xs := xs) localRun
    (atSt.hops_after localRun.runs (touchesHops4_of_request (readAbove.trans rfl))) atSt.inv (.refl s) rfl rfl rfl atSt.v6_entries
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
    (·.refuse atSt.kept.up rfl (by simp [xs]) (by rw [show ipNativeRoutedUp c₀ ev = _ from readUp]; nofun)
      fun _ _ _ _ none_ => nomatch (show ipNativeRoutedBelow c₀ ev = _ from readBelow).symm.trans none_)
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [ev] := by
    intro e member t time
    rw [List.mem_singleton.mp member, show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time ev = none from untimed] at time
    cases time
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc (ipEvQuiet_of_evolved_preservesSix sendEv_preservesSix)⟩, by
      simp [ipOffTurn, offTurn_of_asked (c₀ := c₀) (ev := ev)
        (.inr ⟨RfcFormIpReading.ipRequestOf rq, by rw [show ipNativeRoutedAbove c₀ ev = _ from readAbove]; exact List.mem_singleton_self _⟩)],
    ipOwnClock_at timed,
    fun _ => atSt.onTime_from reached timed rfl⟩

/-- A selected IPv6 header that is refused below records its exact request,
native first hop, byte count and refusal on the reached native state. -/
theorem IpNativeUnifiedAt.headerRefusal_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : SendRefusal) (selectedLink : Bool) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ g, headerRefusal (ipLayer im) s hd.len selectedLink f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∀ now : U64, ∃ es,
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
        r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨g, refused, reason, rest⟩ := atSt.headerRefusal_v6_quiet (apart := True) .refl destination header f selectedLink
  refine ⟨g, refused, reason, fun now => ?_⟩
  obtain ⟨es, hrel, -, timed, onTime⟩ := rest now
  exact ⟨es, hrel.1, timed, onTime⟩

#print axioms IpNativeUnifiedAt.headerRefusal_v6_quiet
#print axioms IpNativeUnifiedAt.headerRefusal_v6

end StackGlue.Poll
