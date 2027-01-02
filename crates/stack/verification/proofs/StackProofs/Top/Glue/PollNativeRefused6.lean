import IpLayer.Top.Routed.Refused6
import StackProofs.Top.Glue.PollControlRefusedV6
import StackProofs.Top.Glue.PollNativeErrorsCounted4
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeWhole6

/-! # The layer above refuses what an IPv6 packet gave it

By IP's own theorem on a datagram handed back (`refused_datagram6`). An ICMP error handed back changes nothing. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerId4 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {hosted : Hosted} {s : StackDriven.IpState im} {st : IpEvolvedState} {now : U64}
  {above : RfcFormIpReading.IpLayerUp}

/-- IP takes `why` back by the steps `es`, after the calls `h`. Of the host only the clock, the messages owed and the
limit on ICMPv6 errors change; the clock is that of the call, or nothing changes. -/
structure TookBack6 (c₀ : Config) (hosted : Hosted) (now : U64) (s : StackDriven.IpState im) (st : IpEvolvedState)
    (h : List IpEv) (why : fictionet_core.layer.PairRefusal RfcFormIpReading.IpLayerUp
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (s' : StackDriven.IpState im) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop where
  run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st'
  ids : RoutedIdsRun c₀ st (hostIds s.host) es st' (hostIds s'.host)
  events : ∀ e ∈ es, Arrived6 now e
  tells : Tells c₀ h [.above (.refusal why)] es
  quiet4 : errorTimes4 es = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some now.val
  left : RoutedAt (ipMem im) c₀ hosted s' st'
  same : st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six
  host : tableLimits s'.host = tableLimits s.host ∧ s'.host.limit4 = s.host.limit4 ∧
    redirOf s'.host = redirOf s.host
  clock : (s'.host.now = s.host.now ∧ st' = st ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now = now

/-- **The layer above refuses what IP handed up**, after any calls `h`. -/
theorem _root_.IpLayerTop.RoutedAt.refused6 (at_ : RoutedAt (ipMem im) c₀ hosted s st)
    (admitted : s.host.now.val ≤ callTime now) (h : List IpEv) (handed : Handed6 c₀ hosted.host st (callNow now) above)
    {why} (back : RfcFormIpReading.ipBackUp why above) :
    ∃ s' es st', (ipTakes im).refused s now why = ok s' ∧ TookBack6 c₀ hosted (callNow now) s st h why s' es st' := by
  obtain ⟨⟨record, rfl⟩, datagram⟩ := handed
  have handBack {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} (which : Refused)
      (is_ : (.Upward record : RfcFormIpReading.IpLayerUp) = .Upward (.Transport protocol d))
      (names : refusal_of why = ok (some (d, which)))
      (tells : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
        [.handBack (wire d.packet.val) (castOf d.link) (handBackOf which)]) :
      ∃ s' es st', (ipTakes im).refused s now why = ok s' ∧
        TookBack6 c₀ hosted (callNow now) s st h why s' es st' := by
    have accepted := datagram protocol d is_
    obtain ⟨s', ev, st', q, drops, run, prefix_, step, left, same, back, host, limit4, ident4, shape, _⟩ :=
      refused_datagram6 at_ (now := now) (Nat.max_eq_left ((callNow_val now).symm ▸ admitted)).symm names ⟨_, accepted⟩
    let before := drops.map fun f => IpNativeRoutedEv.evolved (.normal (.outTooBig (callNow now).val f))
    have between : ∀ e ∈ before, Between (callNow now).val e := by
      intro e member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl
    have shows : Shows6 c₀ (callNow now).val before [] := shows_all fun e member => (between e member).shows
    have plain : before.all unjudged = true := by
      rw [List.all_eq_true]
      intro e member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl
    have judged := runs_judged (prefix_.mono And.left).runs plain
    have last := judged_back6 step accepted.choose_spec.1.1.2.1 (by
      have leftHost : ({ st with q } : IpEvolvedState).hostConfig c₀ = hosted.host := by rw [shape]; exact at_.host
      rw [leftHost, at_.routes4, at_.routes6]
      exact back)
    rcases back with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩
    all_goals
      refine ⟨s', _, st', run, {
        run := judged.snoc last
        ids := ((prefix_.mono And.left).snoc step.1 (routedEv_ids step.1 (by first | exact .inr trivial | exact .inl rfl))).idle
          (hostIds_idle ident4 (by rw [host, callNow_val]; exact admitted))
        events := fun e inside => (List.mem_append.mp inside).elim (fun old => .inl (between e old))
          (fun final => .inr ⟨_, _, _, ⟨id, id⟩, List.mem_singleton.mp final⟩)
        tells := ⟨?_, ?_, ?_, ?_⟩
        quiet4 := by
          rw [errorTimes4_append, errorTimes4_silent (steps_of_judged judged) (List.Subset.refl _)
            (List.flatMap_eq_nil_iff.mpr shows.above), List.nil_append]
          unfold routedEv
          split <;> rfl
        timed := fun e inside => (List.mem_append.mp inside).elim (shows.timed e) fun final =>
          .inr (by rw [List.mem_singleton.mp final, (routedEv_shows ..).2.2.2.2]; rfl)
        left, same
        host := ⟨by rw [host]; rfl, limit4, by rw [host]; rfl⟩
        clock := .inr (by rw [host]) }⟩
      · rw [List.flatMap_append, shows.below, List.nil_append, List.flatMap_singleton]
        exact (routedEv_shows ..).1
      · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shows.above, List.nil_append, List.flatMap_singleton]
        exact (routedEv_shows ..).2.1.trans tells.symm
      · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shows.up, List.nil_append, List.flatMap_singleton,
          (routedEv_shows ..).2.2.1]
        exact .nil
      · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr shows.down, List.nil_append, List.flatMap_singleton,
          (routedEv_shows ..).2.2.2.1]
        exact .nil
  rcases back with rfl | ⟨protocol, d, is_, rfl⟩
  · cases record with
    | Transport protocol d =>
      exact handBack .Protocol rfl rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, handBackOf])
    | Error protocol e =>
      refine ⟨s, [.evolved (.normal (.errorBack protocol.val (RfcFormIpReading.ipErrorOf e)))], st,
        refused_error _ s now protocol e, {
          run := .snoc (log := []) (.nil rfl) (judgedStep_plain ⟨.normal id _ id rfl, IpEvolvedEv.noEnd4 rfl⟩
            (by rintro _ ⟨⟩; rfl))
          ids := .one ⟨.normal id _ id rfl, IpEvolvedEv.noEnd4 rfl⟩ (.still rfl)
          events := fun e inside => .inr ⟨_, {}, none, ⟨id, id⟩, List.mem_singleton.mp inside⟩
          tells := ⟨rfl, by simp [ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, RfcFormIpReading.ipReading,
            Whole.whole, Machines.Rfc.ofSteps], .nil, .nil⟩
          quiet4 := rfl
          timed := fun e inside => .inl (by rw [List.mem_singleton.mp inside]; rfl)
          left := at_
          same := ⟨rfl, rfl, rfl⟩
          host := ⟨rfl, rfl, rfl⟩
          clock := .inl ⟨rfl, rfl, fun e inside => by rw [List.mem_singleton.mp inside]; rfl⟩ }⟩
  · exact handBack .Port is_ rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev, handBackOf])

end StackGlue.Poll
