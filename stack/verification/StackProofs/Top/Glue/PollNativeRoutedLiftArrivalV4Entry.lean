import StackProofs.Top.Glue.PollNativeRoutedLiftArrival4

/-! Native IPv4 entry dispatch for an addressed whole Redirect, including the
actual parser rejection and pending-owed paths. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem arriveBind {α β : Type} {x : Result α} {a : α}
    {next : α → Result β} {result : Result β} (read : x = ok a) (rest : next a = result) :
    (do let value ← x; next value) = result := by rw [read, bind_ok, rest]

/-- Rejected IPv4 ingress leaves native IP unchanged and records the exact
malformed routed receive event. -/
theorem ipNativeRoutedAt_arrive_v4_malformed_dispatch
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (taken : v4.taken_ingress p = ok none) :
    (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s) ∧
    IpNativeRoutedStep c₀ st
      (.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))) st := by
  obtain ⟨parsed, runTaken, decoded⟩ := ok_of_spec (taken_ingress_spec p)
  have noneEq : parsed = none := Result.ok_injective (runTaken.symm.trans taken)
  subst parsed
  have run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    dsimp only
    unfold v4.arrive
    rw [taken, bind_ok]
  have malformed : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
      (.recv4 (wire p.val) (castOf link) .none) st.q := by
    by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
    · exact ⟨Or.inl ⟨allowed,
        ⟨fun hc => decoded ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
         fun hc => decoded ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
        fun hc => decoded ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
        fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ decoded⟩, rfl⟩
    · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
  refine ⟨run, _, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
  change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
  rw [atSt.hostConfig_eq]
  exact malformed

/-- Read back the actual native IPv4 arrival for a whole Redirect, starting
at the exact reached routed state. -/
theorem ipNativeRoutedAt_arrive_v4_redirect_dispatch
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (redirect : byteAt (payload4 (wire p.val)) 0 = 5) :
    let t := max (callNow now).val s.host.now.val
    ∃ s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s') ∧
      ((v4.taken_ingress p = ok none ∧ s' = s ∧
        IpNativeRoutedStep c₀ st
          (.evolved (.normal (.recv4 (wire p.val) (castOf link) .none))) st) ∨
      ∃ header cast host state pre host',
        v4.taken_ingress p = ok (some header) ∧ TakenPost p header ∧ cast ≠ .Not ∧
        s' = { s with host := host' } ∧
        RoutedArrivalSettlePost c e4 e6 r4 r6 st.groups4 st.groups6 s st.q (callNow now) host state pre ∧
        v4.deliver (ipMem R MB) s.host (callNow now) header { cast := cast, link := link } p =
          ok (.Done, host') ∧
        ((host' = host ∧ LeftOwed (ipMem R MB) s.host (callNow now)) ∨
        ∃ host1 msg sg action paths owed,
          host1.now.val = t ∧ redirOf host1 = redirOf s.host ∧ state.owed = [] ∧
          wire msg.val = payload4 (wire p.val) ∧
          RoutedRedirect4Post c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host1 } state t
            (wire p.val) (castOf link) header.source msg host' action paths owed sg ∧
          IpNativeRoutedStep c₀ { st with q := state }
            (.routedRedirect4 t none (wire p.val) (castOf link) action sg)
            { st with q := { state with paths := paths, owed := owed } } ∧
          host'.now.val = t ∧
          IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 { s with host := host' } { state with paths := paths, owed := owed } ∧
          (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last)) := by
  dsimp only
  obtain ⟨parsed, taken, decoded⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none =>
    obtain ⟨run, step⟩ := ipNativeRoutedAt_arrive_v4_malformed_dispatch now p link atSt taken
    exact ⟨s, run, Or.inl ⟨taken, rfl, step⟩⟩
  | some header =>
    have info := decoded.1
    let c1280 : Config := { c with mtu := 1280#usize }
    have cfg1280 : ConfigOk c1280 e4 e6 st.groups4 st.groups6 := atSt.inv.cfgOk.toConfigOkWithMtu1280
    obtain ⟨addresses, read, bound, same⟩ := atSt.inv.addr4
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_spec (ipMem R MB) c1280 e4 e6 st.groups4 st.groups6 cfg1280 s.host
        addresses read bound same atSt.inv.groups4Len atSt.inv.groups4Take
        (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff) (by rw [atSt.inv.cfgEq])
        header.source header.destination link)
    have castSpec := addressed4_iff_spec c1280 e4 e6 st.groups4 st.groups6 cfg1280
      (wire p.val) info.well_formed.1 header.source header.destination info.source_eq info.destination_eq link
    rw [← castEq] at castSpec
    have addressMtu := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)
    have classAccepted : cast ≠ .Not := castSpec.1.mpr (addressMtu.mpr addressed)
    have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
      have noneMore := info.more_fragments_eq.trans whole.1
      have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (info.fragment_offset_eq.trans whole.2)
      simp [noneMore, zero]
    obtain ⟨host, state, pre, host', settled, delivery, result⟩ :=
      native_v4_deliver_redirect_routed_step atSt.hostConfig_eq atSt.routes4Eq atSt.routes6Eq rfl
        atSt.inv noStale4 (callNow now) (callNow_callNow now) atSt.aged link p header taken
        info.well_formed whole info.clean addressed info.header_len_eq info.total_len_eq
        info.source_eq info.protocol_eq (UScalar.eq_of_val_eq (info.protocol_eq.trans icmp))
        info.meaning length valid redirect cast
    have run : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, { s with host := host' }) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok]
      refine arriveBind (match_cast_not cast classAccepted) ?_
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, delivery]
      rfl
    refine ⟨_, run, Or.inr ⟨header, cast, host, state, pre, host', taken, info, classAccepted, rfl,
      settled, delivery, ?_⟩⟩
    rcases result with left | ⟨host1, msg, sg, action, paths, owed, clock, redirEq, empty, payload,
      handled, _, _, nowEq, inv, noStale, limitEq, step⟩
    · exact Or.inl left
    · exact Or.inr ⟨host1, msg, sg, action, paths, owed, clock, redirEq, empty, payload,
        handled, step, nowEq, inv, noStale, limitEq⟩

end StackGlue.Poll
