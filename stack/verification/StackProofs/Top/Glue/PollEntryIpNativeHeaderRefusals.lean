import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollAnyIpSender4Refused
import StackProofs.Top.Glue.PollAnyIpSendEvent

/-! Pre-offer `.Never` refusal branches (`.Arguments`, `.TooLarge`, `.NoRoute`,
and provably unreachable `.LocalNetwork` / `.AddressUnreachable6`) and `.Later`
packaging across the full native `68..65535` link MTU range and arbitrary
installed IPv4 and IPv6 static route tables:
1. Still-operative `IpNativeEvolvedRel` theorems:
   - IPv6 `.Never (.TooLarge _)` and `.Never .NoRoute` are unconditional across
     arbitrary `r4`/`r6` under `IpLast6FreshAtPollClock`; together with
     `ipNativeEvolvedRel_header_arguments_at_poll_clock`, every IPv6 `.Never f`
     extends the still-operative trace unconditionally.
   - IPv4 `.Never (.TooLarge _)` and `.Never .NoRoute` extend the still-operative
     trace unconditionally when `r4 = []` or no active static route matches, and
     under the exact `IpNativeV4RefusalOperativeReady` condition (excluding only
     stale cached default entries conflicting with a matching static route) for
     arbitrary `r4`.
2. Candidate provisional static-route replay (`IpNativeProvisionalRefusalReplay`,
   kept strictly distinct from the still-operative relation): unconditional for
   all IPv4 `.Never (.TooLarge _)` and `.Never .NoRoute` across `68..65535` and
   arbitrary `r4`/`r6`.
3. Unified pre-offer non-`.Now` packagers combining `.Later` and all `.Never`
   variants. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeHeaderRefusals

variable {R MB : Usize}

private theorem wholeState_restore_staticRoutePathView (q : Whole.State)
    (redir : Option (U32 × U32 × U8 × U32)) (family : Bool) :
    q = { { q with paths := staticRoutePathView q.paths redir family } with
      paths := { staticRoutePathView q.paths redir family with routes := q.paths.routes } } := by
  cases q
  rfl

/-- Lift `Host.header_for = ok .Later` into the full `IpNativeHeaderClause` on
unmodified `IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6`. -/
theorem ipNativeEvolvedRel_header_later_clause
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (hLater : Host.header_for (ipMem R MB) s.host rq = ok .Later) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  ⟨.Later, hLater, (fun _ bad => by cases bad),
    fun _ => ipNativeEvolvedRel_header_later rel hLater,
    fun _ bad => by cases bad⟩

/-- **Unconditional operative IPv6 `.Never (.TooLarge most6)` theorem**:
extends the still-operative `IpNativeEvolvedRel` trace across `68..65535` and
arbitrary installed route tables `r4`/`r6` under `IpLast6FreshAtPollClock s`. -/
theorem ipNativeEvolvedRel_header_tooLarge_v6_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {most6 : U32}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (ready : IpLast6FreshAtPollClock s)
    (hdst_eq : rq.destination = .V6 da)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Never (.TooLarge most6))) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hFresh := last6Fresh_of_pollClock ready atSt.inv.routes6Take
  obtain ⟨selected, step⟩ := atSt.sendView.tooLarge6_step (entries := st.q.paths.routes) atSt.inv (fun _ h => h)
    hFresh atSt.aged hdst_eq hHeader
  obtain ⟨below, above, up, down, time⟩ := sendEv_reads
  exact ipNativeEvolvedRel_never_clause_of_step atSt hHeader
    fun _ => ⟨_, step, below, above, up, down, time⟩

/-- **Unconditional operative IPv6 `.Never .NoRoute` theorem**:
extends the still-operative `IpNativeEvolvedRel` trace across `68..65535` and
arbitrary installed route tables `r4`/`r6` under `IpLast6FreshAtPollClock s`. -/
theorem ipNativeEvolvedRel_header_noRoute_v6_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (ready : IpLast6FreshAtPollClock s)
    (hdst_eq : rq.destination = .V6 da)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Never .NoRoute)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have hFresh := last6Fresh_of_pollClock ready atSt.inv.routes6Take
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh atSt.aged hdst_eq
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
  have refused := post.never .NoRoute rfl
  simp only [NativeHeaderRefusal, hdst_eq] at refused
  rcases refused with ⟨bad, _⟩ | ⟨_, hConf⟩ | ⟨_, bad, _⟩
  · cases bad
  · set dst128 := core.num.U128.from_be_bytes da
    have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
        ⟨true, RfcFormIpReading.ipAddrOf rq.source, natBytes 16 dst128.val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hdst_eq,
        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
    have hv6 (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
      simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]
    have hno := ipNative_no_firstHop6_of_configuredHop6_none (e4 := e4) (g4 := st.groups4) (g6 := st.groups6)
      (src := RfcFormIpReading.ipAddrOf rq.source) (tos := rq.tos.val) atSt.inv.paths hConf
    apply ipNativeEvolvedRel_never_clause_of_step atSt hHeader
    intro _
    have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
        (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute) st.q := by
      apply Whole.StepSend6RefusedFacts.step
      refine ⟨fun pay _ => ?_, rfl⟩
      exact ⟨hv6 pay, (fun bad => by cases bad),
        Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, fun ⟨nh, hfh⟩ => by
          rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6] at hfh
          exact hno ⟨nh, hfh⟩⟩)⟩,
        (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        (fun _ _ _ bad => by cases bad)⟩
    exact ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute),
      ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
        rw [atSt.hostConfig_eq]
        exact hStep), rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  · cases bad

/-- **Complete unconditional operative IPv6 `.Never f` theorem**:
for EVERY `f : SendRefusal` (`.Arguments`, `.NoRoute`, `.TooLarge _`, and the
unreachable variants `.LocalNetwork`, `.AddressUnreachable6`), any IPv6
`Host.header_for = ok (.Never f)` extends the still-operative
`IpNativeEvolvedRel` trace unconditionally across `68..65535` and arbitrary
installed `r4`/`r6` under `IpLast6FreshAtPollClock s`. -/
theorem ipNativeEvolvedRel_header_never_v6_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {f : fictionet_interface_datagrams.SendRefusal}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (ready : IpLast6FreshAtPollClock s)
    (hdst_eq : rq.destination = .V6 da)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Never f)) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq := by
  cases f with
  | Arguments =>
    exact ipNativeEvolvedRel_header_arguments_at_poll_clock rel ready hHeader
  | NoRoute =>
    exact ipNativeEvolvedRel_header_noRoute_v6_at_poll_clock rel ready hdst_eq hHeader
  | TooLarge most6 =>
    exact ipNativeEvolvedRel_header_tooLarge_v6_at_poll_clock rel ready hdst_eq hHeader
  | LocalNetwork =>
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hFresh := last6Fresh_of_pollClock ready atSt.inv.routes6Take
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh atSt.aged hdst_eq
    obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hFresh := last6Fresh_of_pollClock ready atSt.inv.routes6Take
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 atSt.inv hFresh atSt.aged hdst_eq
    obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)

/-- Exact operative readiness condition for IPv4 `.Never f` on unmodified
`IpNativeEvolvedRel`: vacuous for `.Arguments`, unreachable variants, and
`r4 = []`; for nonempty `r4` on `.TooLarge _` / `.NoRoute`, excludes only a
stale cached default entry conflicting with a matching IPv4 static route. -/
def IpNativeV4RefusalOperativeReady (c : Config) (e4 : List Cidr4)
    (r4 : List routes.Route4) (st : IpEvolvedState)
    (rq : IpSend U32 Unit) (f : fictionet_interface_datagrams.SendRefusal) : Prop :=
  match f with
  | .Arguments => True
  | .TooLarge _ =>
    r4 = [] ∨ (c.gateway4 ≠ 0#u32 → bcastHop4 e4 c.gateway4 = false) ∨
      ∀ entry, st.q.paths.route (sendKey (sendOf rq [])) = some entry → entry.gateway ≠ natBytes 4 c.gateway4.val
  | .NoRoute =>
    r4 = [] ∨ st.q.paths.route (sendKey (sendOf rq [])) = none ∨
      c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true
  | .LocalNetwork => True
  | .AddressUnreachable6 => True

theorem IpNativeV4RefusalOperativeReady.of_route_none {c : Config} {e4 : List Cidr4}
    {r4 : List routes.Route4} {st : IpEvolvedState} {rq : IpSend U32 Unit}
    {f : fictionet_interface_datagrams.SendRefusal}
    (hnone : st.q.paths.route (sendKey (sendOf rq [])) = none) :
    IpNativeV4RefusalOperativeReady c e4 r4 st rq f := by
  cases f <;> simp [IpNativeV4RefusalOperativeReady, hnone]

theorem IpNativeV4RefusalOperativeReady.of_empty_r4 {c : Config} {e4 : List Cidr4}
    {st : IpEvolvedState} {rq : IpSend U32 Unit}
    {f : fictionet_interface_datagrams.SendRefusal} :
    IpNativeV4RefusalOperativeReady c e4 [] st rq f := by
  cases f <;> simp [IpNativeV4RefusalOperativeReady]

/-- Operative IPv4 `.Never (.TooLarge most4)` theorem on unmodified
`IpNativeEvolvedRel` across `68..65535` and arbitrary `r4`/`r6`. -/
theorem ipNativeEvolvedAt_header_tooLarge_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {most4 : U32}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4)))
    (hClean : (c.gateway4 ≠ 0#u32 → bcastHop4 e4 c.gateway4 = false) ∨
      ∀ entry, st.q.paths.route (sendKey (sendOf rq [])) = some entry →
        entry.gateway ≠ natBytes 4 c.gateway4.val) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
  have refused := post.never (.TooLarge most4) rfl
  simp only [NativeHeaderRefusal, hdst_eq] at refused
  rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨most4', heq, hgt, hcap, sa, nh, hsrc_eq, hConf⟩
  · cases bad
  · cases bad
  · injection heq with heq
    subst heq
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
    have hClean' : (c.gateway4 ≠ 0#u32 → bcastHop4 e4 c.gateway4 = false) ∨
        ∀ entry, st.q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ = some entry →
          entry.gateway ≠ natBytes 4 c.gateway4.val := by
      simpa only [hkey []] using hClean
    let refusalFloor := st.q.paths.floorHeld (sendKey (sendOf rq []))
    have hbuilt := ipNative_header_tooLarge_v4_built atSt.inv hdst_eq hsrc_eq hHeader refusalFloor
    apply ipNativeEvolvedRel_never_clause_of_step atSt hHeader
    intro t
    obtain ⟨sg4, hop, longest, first⟩ := sender4_firstHop_some (e6 := e6) (g4 := st.groups4)
      (g6 := st.groups6) atSt.inv.paths hConf hClean'
    rw [← senderOf_v4 (e6 := e6) (r6 := r6) hsrc_eq hdst_eq] at first
    have hnofit := ipNative_send4_no_fit_of_tooLarge (e4 := e4) (e6 := e6) (g4 := st.groups4) (g6 := st.groups6)
      (sg4 := sg4) (st := st.q.paths) (taken := (senderOf c e4 e6 r4 r6 s.host.now rq)) hdst_eq hgt hcap
    have step : Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq))
        ipChoices st.q (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .tooLarge) st.q := by
      apply Whole.StepSend4RefusedFacts.step
      refine ⟨fun pay hpay => ?_, atSt.inv.sent4Ids.unique, rfl⟩
      exact ⟨⟨rfl, hnofit pay hpay⟩, Or.inr (Or.inr ⟨rfl, hbuilt pay hpay,
        ⟨hop, by rw [RfcFormIpReading.ipRequestOf_send, hkey]; exact first⟩⟩)⟩
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀) (clock := s.host.now)
      (address := (senderOf c e4 e6 r4 r6 s.host.now rq)) (sg4 := sg4) (sg6 := none)
      (ev := .send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .tooLarge)
    exact ⟨_, atSt.step_send (by simp [Whole.Ev.Reconfig]) rfl rfl
        (fun gw named => ⟨dst32.bv, longest gw named⟩) (fun _ h => by cases h) step,
      below, above, up, down, time⟩

/-- Operative IPv4 `.Never .NoRoute` theorem on unmodified `IpNativeEvolvedRel`
across `68..65535` and arbitrary `r4`/`r6`: unconditional whenever no active
static route in `r4` matches `dst`, and under the exact stale-default exclusion
when a broadcast static route matches. -/
theorem ipNativeEvolvedAt_header_noRoute_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute))
    (hNoStale :
      (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4)
          (core.num.U32.from_be_bytes da).bv s.host.now.val (some gw.bv)) →
      st.q.paths.route (sendKey (sendOf rq [])) = none ∨
        c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
  have refused := post.never .NoRoute rfl
  simp only [NativeHeaderRefusal, hdst_eq] at refused
  rcases refused with ⟨bad, _⟩ | ⟨_, sa, hsrc_eq, hConf⟩ | ⟨_, bad, _⟩
  · cases bad
  · set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
    have hNoStale' :
        (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4) dst32.bv s.host.now.val (some gw.bv)) →
        st.q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ = none ∨
          c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true := by
      simpa only [hkey []] using hNoStale
    apply ipNativeEvolvedRel_never_clause_of_step atSt hHeader
    intro t
    obtain ⟨sg4, longest, noHop⟩ := sender4_firstHop_none (e6 := e6) (g4 := st.groups4)
      (g6 := st.groups6) atSt.inv.paths hConf hNoStale'
    rw [← senderOf_v4 (e6 := e6) (r6 := r6) hsrc_eq hdst_eq] at noHop
    have step : Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq))
        ipChoices st.q (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .noRoute) st.q := by
      apply Whole.StepSend4RefusedFacts.step
      refine ⟨fun pay _ => ?_, atSt.inv.sent4Ids.unique, rfl⟩
      have noPay : ¬ ∃ nh, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq))
          st.q.paths (sendKey (sendOf rq pay)) nh := by rw [hkey]; exact noHop
      exact ⟨⟨rfl, fun ⟨nh, _, _, hs, _⟩ => noPay ⟨nh, hs.2.1⟩⟩, Or.inr (Or.inl ⟨rfl, noPay⟩)⟩
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀) (clock := s.host.now)
      (address := (senderOf c e4 e6 r4 r6 s.host.now rq)) (sg4 := sg4) (sg6 := none)
      (ev := .send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .noRoute)
    exact ⟨_, atSt.step_send (by simp [Whole.Ev.Reconfig]) rfl rfl
        (fun gw named => ⟨dst32.bv, longest gw named⟩) (fun _ h => by cases h) step,
      below, above, up, down, time⟩
  · cases bad

/-- Unconditional operative IPv4 `.Never .NoRoute` corollary when no active
static route in `r4` matches `dst` (even when `r4` is nonempty). -/
theorem ipNativeEvolvedAt_header_noRoute_v4_of_no_static_match
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute))
    (hNoMatch : LongestPrefixRoute4 (r4.map toSpecRoute4)
      (core.num.U32.from_be_bytes da).bv s.host.now.val none) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  refine ipNativeEvolvedAt_header_noRoute_v4 atSt hdst_eq hHeader (fun ⟨gw, hsome⟩ => ?_)
  obtain ⟨r, hmem, hmatch, _, _⟩ := hsome
  exact False.elim (hNoMatch r hmem hmatch)

/-- Unified operative IPv4 `.Never f` theorem on unmodified `IpNativeEvolvedRel`
under `IpNativeV4RefusalOperativeReady c e4 r4 st rq f`. -/
theorem ipNativeEvolvedAt_header_never_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {f : fictionet_interface_datagrams.SendRefusal}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never f))
    (hReady : IpNativeV4RefusalOperativeReady c e4 r4 st rq f) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  cases f with
  | Arguments =>
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
    obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
    have refused := post.never .Arguments rfl
    simp only [NativeHeaderRefusal, hdst_eq] at refused
    rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
    · apply ipNativeEvolvedRel_never_clause_of_step atSt hHeader
      intro t
      have hStep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q
          (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .arguments) st.q := by
        apply Whole.StepSend4RefusedFacts.step
        refine ⟨fun pay hpay => ?_, atSt.inv.sent4Ids.unique, rfl⟩
        have unbuilt := invalid pay hpay
        exact ⟨⟨rfl, fun ⟨_, dg, _, sendable, _⟩ => unbuilt ⟨dg, sendable.1⟩⟩,
          Or.inl ⟨rfl, unbuilt⟩⟩
      exact ⟨.normal (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .arguments),
        ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 (by
          change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
          rw [atSt.hostConfig_eq]
          exact hStep), rfl⟩,
        rfl, rfl, rfl, rfl, rfl⟩
    · cases bad
    · cases bad
  | NoRoute =>
    rcases hReady with rfl | hClean
    · exact ipNativeEvolvedRel_header_v4_of_empty_r4 ⟨c, e4, e6, [], r6, st, atSt⟩
        atSt.inv.routes4Take hdst_eq
    · exact ipNativeEvolvedAt_header_noRoute_v4 atSt hdst_eq hHeader (fun _ => hClean)
  | TooLarge most4 =>
    rcases hReady with rfl | hClean
    · exact ipNativeEvolvedRel_header_v4_of_empty_r4 ⟨c, e4, e6, [], r6, st, atSt⟩
        atSt.inv.routes4Take hdst_eq
    · exact ipNativeEvolvedAt_header_tooLarge_v4 atSt hdst_eq hHeader hClean
  | LocalNetwork =>
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
    obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
    obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)

/-- Candidate provisional static-route refusal replay (strictly distinct from
the still-operative `IpNativeEvolvedRel`): replays an IPv4 pre-offer refusal in
`staticRoutePathView` without modifying persistent state, with exact longest-prefix
static-route evidence and exact boundary observations. -/
def IpNativeProvisionalRefusalReplay (c₀ : Config)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (rq : IpSend U32 Unit) (f : fictionet_interface_datagrams.SendRefusal) : Prop :=
  ∀ t : Nat,
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send4Refused t 0 request (sendRefusalOf f)
    ∃ (sg4 : Option U32) (address : TakenAddress),
      let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address
      let routed := sendEv ev s.host.now address sg4 none
      st.Taking c₀ s.host.now address none ∧
      (∀ gw, sg4 = some gw →
        LongestPrefixRoute4 (st.routes4.map toSpecRoute4)
          (addr4 (sendKey (sendOf rq [])).destination) st.q.aged (some gw.bv)) ∧
      StaticRouteSendReplay cfg st.q (redirOf s.host) false ev st.q ∧
      ipEvolvedBelow c₀ routed = [] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf f)] ∧
      ipEvolvedDown c₀ routed = [] ∧
      ipEvolvedTime c₀ routed = none

/-- **Unconditional candidate provisional static-route replay for IPv4
`.Never (.TooLarge most4)`**: holds across all `68..65535` MTU and arbitrary
installed `r4`/`r6` with zero route-cache or default-gateway premise. -/
theorem ipNativeEvolvedAt_header_tooLarge_v4_provisional
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {most4 : U32}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never (.TooLarge most4))) :
    IpNativeProvisionalRefusalReplay c₀ s st rq (.TooLarge most4) := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
  have refused := post.never (.TooLarge most4) rfl
  simp only [NativeHeaderRefusal, hdst_eq] at refused
  rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨most4', heq, hgt, hcap, sa, nh, hsrc_eq, hConf⟩
  · cases bad
  · cases bad
  · injection heq with heq
    subst heq
    set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
    obtain ⟨sg4, hLpm, hfh⟩ := sender4_firstHop_some_view
      (e6 := e6) (g4 := st.groups4) (g6 := st.groups6) atSt.inv.paths hConf
    rw [← senderOf_v4 (e6 := e6) (r6 := r6) hsrc_eq hdst_eq] at hfh
    let view := staticRoutePathView st.q.paths (redirOf s.host) false
    have hnofit := ipNative_send4_no_fit_of_tooLarge (e4 := e4) (e6 := e6) (g4 := st.groups4) (g6 := st.groups6)
      (sg4 := sg4) (st := view) (taken := (senderOf c e4 e6 r4 r6 s.host.now rq)) hdst_eq hgt hcap
    have hbuilt := ipNative_header_tooLarge_v4_built atSt.inv hdst_eq hsrc_eq hHeader
      (view.floorHeld (sendKey (sendOf rq [])))
    intro t
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀) (clock := s.host.now)
      (address := (senderOf c e4 e6 r4 r6 s.host.now rq)) (sg4 := sg4) (sg6 := none)
      (ev := .send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .tooLarge)
    refine ⟨sg4, (senderOf c e4 e6 r4 r6 s.host.now rq), atSt.sender_taking, ?_, ?_,
      below, above, up, down, time⟩
    · intro gw hgw
      rw [atSt.routes4Eq, atSt.aged, hkey []]
      simpa [addr4_natBytes] using hLpm gw hgw
    · rw [atSt.hostConfig_eq]
      refine ⟨{ st.q with paths := view }, ?_,
        wholeState_restore_staticRoutePathView st.q (redirOf s.host) false⟩
      apply Whole.StepSend4RefusedFacts.step
      refine ⟨fun pay hpay => ?_, atSt.inv.sent4Ids.unique, rfl⟩
      exact ⟨⟨rfl, hnofit pay hpay⟩,
        Or.inr (Or.inr ⟨rfl, hbuilt pay hpay,
          ⟨natBytes 4 nh.val, by rw [RfcFormIpReading.ipRequestOf_send, hkey]; exact hfh⟩⟩)⟩

/-- **Unconditional candidate provisional static-route replay for IPv4
`.Never .NoRoute`**: holds across all `68..65535` MTU and arbitrary installed
`r4`/`r6` with zero stale-cache premise. -/
theorem ipNativeEvolvedAt_header_noRoute_v4_provisional
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute)) :
    IpNativeProvisionalRefusalReplay c₀ s st rq .NoRoute := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 atSt.inv atSt.aged hdst_eq
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans hHeader)
  have refused := post.never .NoRoute rfl
  simp only [NativeHeaderRefusal, hdst_eq] at refused
  rcases refused with ⟨bad, _⟩ | ⟨_, sa, hsrc_eq, hConf⟩ | ⟨_, bad, _⟩
  · cases bad
  · set src32 := core.num.U32.from_be_bytes sa
    set dst32 := core.num.U32.from_be_bytes da
    have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
        ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ := by
      simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, hdst_eq,
        RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, src32, dst32, ← u32_from_be_bytes_wire]
    obtain ⟨sg4, hLpm, hno⟩ := sender4_firstHop_none_view
      (e6 := e6) (g4 := st.groups4) (g6 := st.groups6) atSt.inv.paths hConf
    rw [← senderOf_v4 (e6 := e6) (r6 := r6) hsrc_eq hdst_eq] at hno
    let view := staticRoutePathView st.q.paths (redirOf s.host) false
    intro t
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀) (clock := s.host.now)
      (address := (senderOf c e4 e6 r4 r6 s.host.now rq)) (sg4 := sg4) (sg6 := none)
      (ev := .send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .noRoute)
    refine ⟨sg4, (senderOf c e4 e6 r4 r6 s.host.now rq), atSt.sender_taking, ?_, ?_,
      below, above, up, down, time⟩
    · intro gw hgw
      rw [atSt.routes4Eq, atSt.aged, hkey []]
      simpa [addr4_natBytes] using hLpm gw hgw
    · rw [atSt.hostConfig_eq]
      refine ⟨{ st.q with paths := view }, ?_,
        wholeState_restore_staticRoutePathView st.q (redirOf s.host) false⟩
      apply Whole.StepSend4RefusedFacts.step
      refine ⟨fun pay _ => ?_, atSt.inv.sent4Ids.unique, rfl⟩
      have hnoPay : ¬ ∃ nh, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq))
          view (sendKey (sendOf rq pay)) nh := by
        rw [hkey]; exact hno
      exact ⟨⟨rfl, fun ⟨nh, _, _, hs, _⟩ => hnoPay ⟨nh, hs.2.1⟩⟩, Or.inr (Or.inl ⟨rfl, hnoPay⟩)⟩
  · cases bad

/-- **Unified operative pre-offer non-`.Now` packager**: combines `.Later` and
all `.Never` variants (`.Arguments`, `.NoRoute`, `.TooLarge _`, and unreachable
variants) into `IpNativeHeaderClause` on unmodified `IpNativeEvolvedRel` across
`68..65535` and arbitrary `r4`/`r6`, under `IpLast6FreshAtPollClock s` and (for
IPv4 `.Never` only) `IpNativeV4RefusalOperativeReady`. -/
theorem ipNativeEvolvedAt_header_non_now_operative_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit}
    {o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st)
    (ready : IpLast6FreshAtPollClock s)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host rq = ok o)
    (hNonNow : o = .Later ∨ ∃ f, o = .Never f)
    (hV4Ready : ∀ da f, rq.destination = .V4 da → o = .Never f →
      IpNativeV4RefusalOperativeReady c e4 r4 st rq f) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq := by
  have rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h :=
    ⟨c, e4, e6, r4, r6, st, atSt⟩
  rcases hNonNow with rfl | ⟨f, rfl⟩
  · exact ipNativeEvolvedRel_header_later_clause rel hHeader
  · cases hdst : rq.destination with
    | V4 da =>
      exact ipNativeEvolvedAt_header_never_v4 atSt hdst hHeader (hV4Ready da f hdst rfl)
    | V6 da =>
      exact ipNativeEvolvedRel_header_never_v6_at_poll_clock rel ready hdst hHeader

/-- **Unconditional pre-offer non-`.Now` packager**: across `68..65535` and
arbitrary installed `r4`/`r6` under `IpLast6FreshAtPollClock s`, every `.Later`
or `.Never f` answer either extends the still-operative `IpNativeEvolvedRel`
directly (all `.Later`, all `.Arguments`, all IPv6 `.Never f`, and all IPv4
operative-ready `.Never f`) or yields the candidate provisional static-route
replay `IpNativeProvisionalRefusalReplay` (kept strictly distinct from the
operative relation) for the residual IPv4 static-route `.TooLarge`/`.NoRoute`
case. -/
theorem ipNativeEvolvedRel_header_non_now_at_poll_clock
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : Stack R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    {o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s.ip l h)
    (ready : IpLast6FreshAtPollClock s)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host rq = ok o)
    (hNonNow : o = .Later ∨ ∃ f, o = .Never f) :
    IpNativeHeaderClause c₀ e4₀ g4 g6 six₀ ctor s.ip l h rq ∨
      ∃ c e4 e6 r4 r6 st da f,
        rq.destination = .V4 da ∧ o = .Never f ∧
        (f = .NoRoute ∨ ∃ most4, f = .TooLarge most4) ∧
        IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st ∧
        IpNativeProvisionalRefusalReplay c₀ s.ip st rq f := by
  rcases hNonNow with rfl | ⟨f, rfl⟩
  · exact Or.inl (ipNativeEvolvedRel_header_later_clause rel hHeader)
  · cases hdst : rq.destination with
    | V6 da =>
      exact Or.inl (ipNativeEvolvedRel_header_never_v6_at_poll_clock rel ready hdst hHeader)
    | V4 da =>
      cases f with
      | Arguments =>
        exact Or.inl (ipNativeEvolvedRel_header_arguments_at_poll_clock rel ready hHeader)
      | NoRoute =>
        obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
        exact Or.inr ⟨c, e4, e6, r4, r6, st, da, .NoRoute, rfl, rfl, Or.inl rfl, atSt,
          ipNativeEvolvedAt_header_noRoute_v4_provisional atSt hdst hHeader⟩
      | TooLarge most4 =>
        obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
        exact Or.inr ⟨c, e4, e6, r4, r6, st, da, .TooLarge most4, rfl, rfl,
          Or.inr ⟨most4, rfl⟩, atSt,
          ipNativeEvolvedAt_header_tooLarge_v4_provisional atSt hdst hHeader⟩
      | LocalNetwork =>
        obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
        exact Or.inl (ipNativeEvolvedAt_header_never_v4 atSt hdst hHeader trivial)
      | AddressUnreachable6 =>
        obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
        exact Or.inl (ipNativeEvolvedAt_header_never_v4 atSt hdst hHeader trivial)

end NativeHeaderRefusals

#print axioms ipNativeEvolvedRel_header_later_clause
#print axioms ipNativeEvolvedRel_header_tooLarge_v6_at_poll_clock
#print axioms ipNativeEvolvedRel_header_noRoute_v6_at_poll_clock
#print axioms ipNativeEvolvedRel_header_never_v6_at_poll_clock
#print axioms IpNativeV4RefusalOperativeReady
#print axioms IpNativeV4RefusalOperativeReady.of_route_none
#print axioms IpNativeV4RefusalOperativeReady.of_empty_r4
#print axioms ipNativeEvolvedAt_header_tooLarge_v4
#print axioms ipNativeEvolvedAt_header_noRoute_v4
#print axioms ipNativeEvolvedAt_header_noRoute_v4_of_no_static_match
#print axioms ipNativeEvolvedAt_header_never_v4
#print axioms IpNativeProvisionalRefusalReplay
#print axioms ipNativeEvolvedAt_header_tooLarge_v4_provisional
#print axioms ipNativeEvolvedAt_header_noRoute_v4_provisional
#print axioms ipNativeEvolvedAt_header_non_now_operative_at_poll_clock
#print axioms ipNativeEvolvedRel_header_non_now_at_poll_clock

end StackGlue.Poll
