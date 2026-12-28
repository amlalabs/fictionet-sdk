import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollAnyIpSender4Refused
import StackProofs.Top.Glue.PollAnyIpSendEvent

/-! `NoRoute` for an IPv4 request, on `IpNativeEvolvedRel`, over every link MTU from 68 to 65535. -/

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

/-- Operative IPv4 `.Never .NoRoute` theorem on unmodified `IpNativeEvolvedRel`
across `68..65535` and arbitrary `r4`/`r6`: unconditional whenever no active
static route in `r4` matches `dst`, and under the exact stale-default exclusion
when a broadcast static route matches. -/
theorem ipNativeEvolvedAt_header_noRoute_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hdst_eq : rq.destination = .V4 da)
    (hHeader : Host.header_for (ipMem R MB) s.host rq = ok (.Never .NoRoute))
    (hNoStale :
      (∃ gw : U32, LongestPrefixRoute4 (r4.map toSpecRoute4)
          (core.num.U32.from_be_bytes da).bv s.host.now.val (some gw.bv)) →
      (∀ e, st.q.paths.route (sendKey (sendOf rq [])) = some e → e.insteadOf ≠ none) ∨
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
        (∀ e, st.q.paths.route ⟨false, natBytes 4 src32.val, natBytes 4 dst32.val, rq.tos.val⟩ = some e →
          e.insteadOf ≠ none) ∨
          c.gateway4 = 0#u32 ∨ bcastHop4 e4 c.gateway4 = true := by
      simpa only [hkey []] using hNoStale
    apply ipNativeEvolvedRel_never_clause_of_step atSt hHeader
    intro t
    obtain ⟨sg4, longest, noHop⟩ := sender4_firstHop_none (e6 := e6) (g4 := st.groups4)
      (g6 := st.groups6) atSt.inv.paths (redirUnicast_of_host atSt.inv.redirGateway) hConf hNoStale'
    rw [← senderOf_v4 (e6 := e6) (r6 := r6) hsrc_eq hdst_eq] at noHop
    have step : CountedIds4 c (Whole.Step (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 st.groups4 st.groups6) sg4 none)
        (senderOf c e4 e6 r4 r6 s.host.now rq)) ipChoices) st.q (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) .noRoute) st.q := by
      refine .of_any (.of_empty_same (Whole.StepSend4RefusedFacts.step ?_)) fun _ => atSt.inv.sent4Ids.sentCountedAs atSt.inv.ident4Key
      refine ⟨fun pay _ => ?_, Whole.uniqueEach_nil, rfl⟩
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
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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

end NativeHeaderRefusals

#print axioms ipNativeEvolvedAt_header_noRoute_v4
#print axioms ipNativeEvolvedAt_header_noRoute_v4_of_no_static_match
end StackGlue.Poll
