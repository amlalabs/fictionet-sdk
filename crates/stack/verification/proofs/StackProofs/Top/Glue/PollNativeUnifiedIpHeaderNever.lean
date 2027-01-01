import IpLayer.Top.HeaderMost
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollAnyIpSend6Event
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Acceptance.Takes

/-! Exact terminal header observations on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- IP names what the path takes. -/
private theorem IpNativeUnifiedAt.names_most
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st} (atSt : IpNativeUnifiedAt
        (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {most : U32} (header : Host.header_for (ipMem im) s.host rq = ok (.Never (.TooLarge most)))
        {e : IpEvolvedEv}
    (above : ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)]) :
    NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l (.evolved e) most := by
  intro req asked _ covered
  cases (show ipNativeRoutedAbove c₀ (.evolved e) = _ from above).symm.trans asked
  refine ⟨st, (atSt.control.reasons covered).control, ?_⟩
  obtain ⟨-, limit⟩ := atSt.inv.routed.header_limit atSt.aged header
  change _ = StackAccept.pathTakes c₀ st (sendKey (RfcFormIpReading.ipSendOf rq []))
  cases destination : rq.destination with
  | V4 to_ =>
    rw [destination] at limit
    rw [pathTakes4 (by simp [sendKey, RfcFormIpReading.ipSendOf, destination]), atSt.hostConfig_eq]
    change _ = st.q.pmtu4.limit c.mtu.val (addr4 (RfcFormIpReading.ipAddrOf rq.destination))
    rw [destination, ipAddrOf_eq, addrOf, ← u32_from_be_bytes_wire, addr4_natBytes]
    simpa [RfcFormIpReading.ipRequestOf, destination] using limit
  | V6 to_ =>
    rw [destination] at limit
    unfold StackAccept.pathTakes
    rw [atSt.hostConfig_eq]
    simpa [sendKey, RfcFormIpReading.ipSendOf, RfcFormIpReading.ipRequestOf, destination, ipAddrOf_eq, addrOf,
      u128_from_be_bytes_wire] using limit (RfcFormIpReading.ipAddrOf rq.source) rq.tos.val

/-- An untimed terminal header event records the native request and response
without changing the reached state, keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.record_header_never_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    {rq : IpSend U32 Unit} {why : SendRefusal} (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) (now : U64)
        (e : IpEvolvedEv)
    (hquiet : IpEvQuiet apart (.evolved e))
    (step : IpEvolvedStep c₀ st e st) (ids : ∀ i, RoutedIds c₀ st i (.evolved e) st i) (below : ipEvolvedBelow c₀ e = [])
    (above : ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)])
    (up : ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)]) (down : ipEvolvedDown c₀ e = [])
    (untimed : ipEvolvedTime c₀ e = none) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  intro r
  let ev : IpNativeRoutedEv := .evolved e
  have routed : IpNativeRoutedStep c₀ st ev st :=
    ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩
  have runs := atSt.runs.snoc routed (ids _)
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time ev = none from untimed] at time
    cases time
  have reached : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
      (h ++ [.above (.request rq), .up (.never why)]) st := { atSt with
    runs
    control := atSt.control.step routed (unjudged_of_request above)
    passed := atSt.passed.refuse atSt.kept.up rfl (by simp) (by rw [show ipNativeRoutedUp c₀ ev = _ from up]; nofun)
      fun _ is_ => atSt.names_most (is_ ▸ header) above
    redirects := atSt.redirects_after
    hops := atSt.hops_step routed (touchesHops4_of_request above)
    errors := atSt.errors_after rfl (errorTimes4_request (rq := RfcFormIpReading.ipRequestOf rq) routed above)
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none r ev untimed, Nat.max_zero]; exact atSt.now_eq
    kept := kept_native_routed_append runs atSt.kept
      (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = [] from below]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from above]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from up]
          exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil)
      (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from down]; exact .nil) }
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc hquiet⟩, ipOwnClock_at timed,
    fun _ => atSt.onTime_from reached timed rfl⟩

private theorem header_never_v6_event
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (view : SendView c₀ c e4 e6 r4 r6 g4 g6 st) (aged : st.q.aged = s.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) :
    ∃ e : IpEvolvedEv, IpEvolvedStep c₀ st e st ∧ (∀ i, RoutedIds c₀ st i (.evolved e) st i) ∧ e.PreservesSix ∧
      ipEvolvedBelow c₀ e = [] ∧
      ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)] ∧
      ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = none := by
  let sClear : StackDriven.IpState im :=
    { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerClear : Host.header_for (ipMem im) sClear.host rq = ok (.Never why) :=
    (header_for_v6_eq_cleared s rq da destination).trans header
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv.toEvolvedV6Only aged destination
  obtain rfl := Library.ok_inj (post.header_eq.symm.trans headerClear)
  have hv6 (pay : List UInt8) : (sendOf rq pay).ipv6 = true := by
    simp [sendOf, RfcFormIpReading.ipSendOf, destination]
  cases why with
  | Arguments =>
    have refused := post.never .Arguments rfl
    simp only [NativeHeaderRefusal, destination] at refused
    rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
    · refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments), ?_, fun _ => .still rfl,
        by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments) st.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay hpay => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inl ⟨rfl, invalid pay hpay⟩⟩,
          (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ bad => by cases bad)⟩
      exact (IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
        rwa [view.host]))
    · cases bad
    · cases bad
  | NoRoute =>
    have refused := post.never .NoRoute rfl
    simp only [NativeHeaderRefusal, destination] at refused
    rcases refused with ⟨bad, _⟩ | ⟨_, hConf⟩ | ⟨_, bad, _⟩
    · cases bad
    · set dst128 := core.num.U128.from_be_bytes da
      have hkey (pay : List UInt8) : sendKey (sendOf rq pay) =
          ⟨true, RfcFormIpReading.ipAddrOf rq.source, natBytes 16 dst128.val, rq.tos.val⟩ := by
        simp [sendKey, sendOf, RfcFormIpReading.ipSendOf, destination,
          RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst128, ← u128_from_be_bytes_wire]
      have hno := ipNative_no_firstHop6_of_configuredHop6_none (e4 := e4) (g4 := g4) (g6 := g6)
        (src := RfcFormIpReading.ipAddrOf rq.source) (tos := rq.tos.val) inv.toEvolvedV6Only.paths hConf
      refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute), ?_, fun _ => .still rfl,
        by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute) st.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay _ => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, fun ⟨nh, hfh⟩ => by
            rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6] at hfh
            exact hno ⟨nh, (firstHop_v6_filter_iff rfl).mpr hfh⟩⟩)⟩,
          (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          (fun _ _ _ bad => by cases bad)⟩
      exact (IpEvolvedStep.normal id st.q (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
        rwa [view.host]))
    · cases bad
  | TooLarge most6 =>
    obtain ⟨selected, step⟩ := view.tooLarge6_step inv.toEvolvedV6Only (firstHop_v6_filter_iff · |>.mp)
      aged destination headerClear
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads
    exact ⟨_, step, fun _ => sendEv_ids (.still rfl), sendEv_preservesSix, below, above, up, down, time⟩
  | LocalNetwork =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)


theorem IpNativeUnifiedAt.header_never_v6_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨ev, step, ids, six, below, above, up, down, untimed⟩ :=
    header_never_v6_event atSt.inv atSt.routedAt.sendView atSt.aged destination header
  exact atSt.record_header_never_quiet htail header now ev (ipEvQuiet_of_evolved_preservesSix six)
    step ids below above up down untimed

theorem IpNativeUnifiedAt.header_never_v6
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨es, hrel, hAt, hOn⟩ := atSt.header_never_v6_quiet (apart := True) .refl destination header now
  exact ⟨es, hrel.1, hAt, hOn⟩

#print axioms IpNativeUnifiedAt.header_never_v6_quiet
#print axioms IpNativeUnifiedAt.header_never_v6

end StackGlue.Poll
