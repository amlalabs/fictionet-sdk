import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollNativeRoute6OperativeHeader
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollAnyIpSend6Unified

/-! Exact terminal header observations on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An untimed terminal header event records the native request and response
without changing the reached state, keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.record_header_never_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (rq : IpSend U32 Unit) (why : SendRefusal) (now : U64) (e : IpEvolvedEv)
    (hquiet : IpEvQuiet (.evolved e))
    (step : IpEvolvedStep c₀ st e st) (below : ipEvolvedBelow c₀ e = [])
    (above : ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)])
    (up : ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)]) (down : ipEvolvedDown c₀ e = [])
    (untimed : ipEvolvedTime c₀ e = none) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  let ev : IpNativeRoutedEv := .evolved e
  have runs := atSt.runs.snoc (show IpNativeRoutedStep c₀ st ev st from
    ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩)
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have timed : r.At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from untimed] at time
    cases time
  have reached : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
      (h ++ [.above (.request rq), .up (.never why)]) st := { atSt with
    runs
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none r ev untimed, Nat.max_zero]; exact atSt.now_eq
    kept := kept_native_routed_append runsInit atSt.kept
      (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = [] from below]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from above]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from up]
          exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil)
      (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from down]; exact .nil) }
  have inv := atSt.inv.toRoutedInv
  exact ⟨[ev], ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail.snoc hquiet⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k a member _ => inv.sound k a member)
      runsInit inv.heldNone
      (fun frame member => by rw [← atSt.mtu_eq_base]; exact inv.owedWire frame member) timed⟩

/-- An untimed terminal header event records the native request and response
without changing the reached state. -/
theorem IpNativeUnifiedAt.record_header_never
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) (why : SendRefusal) (now : U64) (e : IpEvolvedEv)
    (step : IpEvolvedStep c₀ st e st) (below : ipEvolvedBelow c₀ e = [])
    (above : ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)])
    (up : ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)]) (down : ipEvolvedDown c₀ e = [])
    (untimed : ipEvolvedTime c₀ e = none) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  let ev : IpNativeRoutedEv := .evolved e
  have runs := atSt.runs.snoc (show IpNativeRoutedStep c₀ st ev st from
    ⟨step, IpEvolvedEv.noEnd4 (IpEvolvedEv.endsReasm4_of_above above)⟩)
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi =>
      ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have timed : r.At (r.clock l now) [ev] := by
    intro event member t time
    rw [List.mem_singleton.mp member, show r.time ev = none from untimed] at time
    cases time
  have reached : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
      (h ++ [.above (.request rq), .up (.never why)]) st := { atSt with
    runs
    now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none r ev untimed, Nat.max_zero]; exact atSt.now_eq
    kept := kept_native_routed_append runsInit atSt.kept
      (by rw [List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = [] from below]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from above]; rfl)
      (by rw [List.flatMap_singleton, show ipNativeRoutedUp c₀ ev = _ from up]
          exact .cons (by simp [RfcFormIpReading.ipReading, ipSendRefusalOf_eq]) .nil)
      (by rw [List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from down]; exact .nil) }
  have inv := atSt.inv.toRoutedInv
  exact ⟨[ev], ⟨c, e4, e6, r4, r6, _, reached⟩, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k a member _ => inv.sound k a member)
      runsInit inv.heldNone
      (fun frame member => by rw [← atSt.mtu_eq_base]; exact inv.owedWire frame member) timed⟩

private theorem header_never_v6_event
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {shadow : IpEvolvedState}
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s shadow.q)
    (view : SendView c₀ c e4 e6 r4 r6 g4 g6 shadow) (aged : shadow.q.aged = s.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) :
    ∃ e : IpEvolvedEv, IpEvolvedStep c₀ shadow e shadow ∧ e.PreservesSix ∧
      ipEvolvedBelow c₀ e = [] ∧
      ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)] ∧
      ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = none := by
  let sClear : StackDriven.IpState R MB :=
    { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
  have headerClear : Host.header_for (ipMem R MB) sClear.host rq = ok (.Never why) :=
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
    · refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments), ?_, (by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]), rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices shadow.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .arguments) shadow.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay hpay => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inl ⟨rfl, invalid pay hpay⟩⟩,
          (fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩)), (fun _ _ _ bad => by cases bad)⟩
      exact (IpEvolvedStep.normal id shadow.q (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (shadow.hostConfig c₀) ipChoices shadow.q _ shadow.q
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
      refine ⟨.normal (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute), ?_, (by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]), rfl, rfl, rfl, rfl, rfl⟩
      have hStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices shadow.q
          (.send6Refused (RfcFormIpReading.ipRequestOf rq) .noRoute) shadow.q := by
        apply Whole.StepSend6RefusedFacts.step
        refine ⟨fun pay _ => ?_, rfl⟩
        exact ⟨hv6 pay, (fun bad => by cases bad),
          Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, fun ⟨nh, hfh⟩ => by
            rw [RfcFormIpReading.ipRequestOf_send, hkey, Whole.firstHop_cfg6] at hfh
            exact hno ⟨nh, (firstHop_v6_filter_iff rfl).mpr hfh⟩⟩)⟩,
          (fun _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          (fun _ _ _ bad => by cases bad)⟩
      exact (IpEvolvedStep.normal id shadow.q (by simp [Whole.Ev.Reconfig]) (by
        change Whole.Step (shadow.hostConfig c₀) ipChoices shadow.q _ shadow.q
        rwa [view.host]))
    · cases bad
  | TooLarge most6 =>
    obtain ⟨selected, step⟩ := view.tooLarge6_step inv.toEvolvedV6Only (firstHop_v6_filter_iff · |>.mp)
      aged destination headerClear
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads
    exact ⟨_, step, sendEv_preservesSix, below, above, up, down, time⟩
  | LocalNetwork =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.1 rfl)
  | AddressUnreachable6 =>
    exact False.elim ((ipNative_header_never_variant_cases post).2.2 rfl)


theorem IpNativeUnifiedAt.header_never_v6_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨ev, step, six, below, above, up, down, untimed⟩ :=
    header_never_v6_event atSt.inv.toRoutedInv atSt.sendView atSt.aged destination header
  exact atSt.record_header_never_quiet htail rq why now ev (ipEvQuiet_of_evolved_preservesSix six)
    step below above up down untimed

theorem IpNativeUnifiedAt.header_never_v6
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {rq : IpSend U32 Unit} {why : SendRefusal} {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) (now : U64) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es)
        (h ++ [.above (.request rq), .up (.never why)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨es, hrel, hAt, hOn⟩ := atSt.header_never_v6_quiet .refl destination header now
  exact ⟨es, hrel.1, hAt, hOn⟩

#print axioms IpNativeUnifiedAt.header_never_v6_quiet
#print axioms IpNativeUnifiedAt.header_never_v6

end StackGlue.Poll
