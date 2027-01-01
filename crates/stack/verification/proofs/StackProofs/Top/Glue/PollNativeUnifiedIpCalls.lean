import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Settings.Paths
import IpLayer.Top.Settings.Sizes
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native path calls recorded on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
  IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

section UnifiedIpCoreOps

variable {im : IpMemory}

theorem ipNativeUnifiedRel_call_maxSizes_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (query : U32 × U32 × U8)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ ans es, Ip.max_sizes4 (ipMem im) s now query = ok ans ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s (l ++ es)
        (h ++ [.above (.call (.maxSizes query)), .up (.answer (.sizes ans))]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨⟨_, _, _, _, _, st, atSt⟩, tail⟩ := rel
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨sizes, ran, logged⟩ := here.max_sizes4 now query
  have at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [.evolved (.normal (.maxSizes
      ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ sizes.1.val sizes.2.val))] :=
    List.forall_mem_singleton.mpr nofun
  have next := atSt.goes_quietly (xs := [.above (.call (.maxSizes query)), .up (.answer (.sizes sizes))]) here counted here
    (.one logged (.still rfl)) ⟨rfl, rfl, .cons ⟨rfl, rfl⟩ .nil, .nil⟩ (atSt.untimed (latest_singleton_none _ _ rfl))
    (atSt.control.step logged) (atSt.passed.append (by simp))
  exact ⟨sizes, _, ran, ⟨⟨_, _, _, _, _, _, next⟩, tail.snoc (by simp [IpEvQuiet, StackAccept.insideOnly])⟩,
    ipOwnClock_at at_, atSt.onTime next at_⟩

/-- **IP takes a path report**: two events of the record, and neither the messages owed nor the neighbors change. -/
theorem IpNativeUnifiedAt.path_too_big
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
    {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {st : IpEvolvedState} {but : List UInt8 → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st .none but) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es q, Ip.path_too_big (ipMem im) s now t = ok s' ∧ s'.host.now.val = r.clock l now ∧ q.six = st.q.six ∧ q.owed = st.q.owed
        ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) { st with q } .none but ∧ (∀ e ∈ es, IpEvQuiet apart e) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨s', keep4, keep6, q, _, ran, steps, after, aged, -, table, reasm, owed⟩ := here.path_too_big now t
  have run := steps.mono And.left
  have each : ∀ e ∈ [.evolved (.normal (.age (st.clock now) keep4 keep6)),
      .evolved (.normal (.pathTooBig (st.clock now) (RfcFormIpReading.ipReportOf t)))], ipMovesTo c₀ e = some (st.clock now) :=
    List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_singleton.mpr rfl⟩
  have at_ := atSt.at_time each
  have next := atSt.goes_on (xs := [.above (.call (.pathTooBig t)), .up (.answer .taken)]) here after run
    ⟨rfl, rfl, .cons trivial .nil, .nil⟩ (aged.trans (atSt.timed (List.cons_ne_nil _ _) each))
    (by rw [errorTimes4_append]; exact counted.trans (List.append_nil _).symm)
    (atSt.redirects_on here fun _ => id) (atSt.hops_after run.runs)
    ⟨atSt.control.crossed.outside rfl,
      fun covered => controlRun_unjudged
        (atSt.control.reasons fun e inside => covered e (List.mem_append_left _ inside)) run.runs rfl,
      atSt.control.own.still reasm (by rw [owed]) (by rw [owed]; exact id)⟩
    (atSt.passed.append (by simp)) (runs_same_loopback run.runs rfl)
  exact ⟨s', _, q, ran, by rw [← after.aged, ← atSt.clock]; exact aged, table, owed, next,
    List.forall_mem_cons.mpr ⟨ipEvQuiet_of_normal _, List.forall_mem_singleton.mpr (ipEvQuiet_of_normal _)⟩, ipOwnClock_at at_,
    atSt.onTime next at_⟩

theorem ipNativeUnifiedRel_call_pathTooBig_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (t : fictionet_interface_datagrams.TooBig)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, Ip.path_too_big (ipMem im) s now t = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call (.pathTooBig t)), .up (.answer .taken)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨s', es, _, ran, -, -, -, after, quiet, timed, onTime⟩ := atSt.path_too_big now t
  exact ⟨s', es, ran, ⟨⟨_, _, _, _, _, _, after⟩, tail.append quiet⟩, timed, onTime⟩

theorem ipNativeUnifiedRel_call_spec_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (adm : (StackIpLessons.ipApi (ipMem im)).admits s q) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem im)).call s now q = ok (a, s') ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  cases q with
  | maxSizes query =>
    obtain ⟨ans, es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_maxSizes_quiet now query rel
    exact ⟨.sizes ans, s, es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | pathTooBig report =>
    obtain ⟨s', es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_pathTooBig_quiet now report rel
    exact ⟨.taken, s', es, by simp [StackIpLessons.ipApi, IpLayerTop.ipTransportApi, hcall],
      hrel', hAt, hOn⟩
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ => exact False.elim adm

theorem ipNativeUnifiedRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (ipMem im)).admits s q) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem im)).call s now q = ok (a, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨a, s', es, hcall, hrel', hAt, hOn⟩ := ipNativeUnifiedRel_call_spec_quiet (apart := True) now q ⟨rel, .refl⟩ adm
  exact ⟨a, s', es, hcall, hrel'.1, hAt, hOn⟩

end UnifiedIpCoreOps

end StackGlue.Poll
