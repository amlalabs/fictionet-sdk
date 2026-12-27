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
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerId4 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config} {hosted : Hosted} {s : StackDriven.IpState R MB} {st : IpEvolvedState} {now : U64}
  {above : RfcFormIpReading.IpLayerUp}

/-- IP takes `why` back by the steps `es`, after the calls `h`. Of the host only the clock, the messages owed and the
limit on ICMPv6 errors change; the clock is that of the call, or nothing changes. -/
structure TookBack6 (c₀ : Config) (hosted : Hosted) (now : U64) (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (h : List IpEv) (why : fictionet_core.layer.PairRefusal RfcFormIpReading.IpLayerUp
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))
    (s' : StackDriven.IpState R MB) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop where
  run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st'
  ids : RoutedIdsRun c₀ st (hostIds s.host) es st' (hostIds s'.host)
  events : ∀ e ∈ es, Arrived6 now e
  tells : Tells c₀ h [.above (.refusal why)] es
  quiet4 : errorTimes4 es = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some now.val
  left : RoutedAt (ipMem R MB) c₀ hosted s' st'
  same : st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six
  host : tableLimits s'.host = tableLimits s.host ∧ s'.host.limit4 = s.host.limit4 ∧
    redirOf s'.host = redirOf s.host
  clock : (s'.host.now = s.host.now ∧ st' = st ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now = now

/-- **The layer above refuses what IP handed up**, after any calls `h`. -/
theorem _root_.IpLayerTop.RoutedAt.refused6 (at_ : RoutedAt (ipMem R MB) c₀ hosted s st)
    (admitted : s.host.now.val ≤ callTime now) (h : List IpEv) (handed : Handed6 c₀ hosted.host st (callNow now) above)
    {why} (back : RfcFormIpReading.ipBackUp why above) :
    ∃ s' es st', (ipTakes R MB).refused s now why = ok s' ∧ TookBack6 c₀ hosted (callNow now) s st h why s' es st' := by
  obtain ⟨⟨record, rfl⟩, datagram⟩ := handed
  have handBack {protocol : U8} {d : fictionet_interface_datagrams.Datagram (Slice U8)} (which : Refused)
      (is_ : (.Upward record : RfcFormIpReading.IpLayerUp) = .Upward (.Transport protocol d))
      (names : refusal_of why = ok (some (d, which)))
      (tells : tookAbove RfcFormIpReading.ipReading h [.above (.refusal why)] =
        [.handBack (wire d.packet.val) (castOf d.link)
          (match (generalizing := false) which with | .Protocol => .noTransport | .Port => .noPort)]) :
      ∃ s' es st', (ipTakes R MB).refused s now why = ok s' ∧
        TookBack6 c₀ hosted (callNow now) s st h why s' es st' := by
    have accepted := datagram protocol d is_
    obtain ⟨s', owe, st', run, step, left, same, quiet, host, limit4, ident4⟩ := refused_datagram6 at_ (now := now)
      (Nat.max_eq_left ((callNow_val now).symm ▸ admitted)).symm names accepted
    refine ⟨s', _, st', run, {
      run := .snoc (log := []) (.nil rfl) (judged_handBack6 step accepted.choose_spec.choose_spec.1.1.2.1
        fun none_ => by rw [at_.host, at_.routes4, at_.routes6]; exact quiet none_)
      ids := (CountedRun.one step.1 (routedEv_ids step.1 (.inr trivial))).after
        (hostIds_idle ident4 (by rw [host, callNow_val]; exact admitted))
      events := fun e inside => .inr ⟨_, _, _, ⟨id, id⟩, List.mem_singleton.mp inside⟩
      tells := ⟨?_, ?_, ?_, ?_⟩
      quiet4 := by unfold routedEv; split <;> rfl
      timed := fun e inside => .inr (by rw [List.mem_singleton.mp inside, (routedEv_shows ..).2.2.2.2]; rfl)
      left, same
      host := ⟨by rw [host]; rfl, limit4, by rw [host]; rfl⟩
      clock := .inr (by rw [host]) }⟩ <;>
      rw [List.nil_append, List.flatMap_singleton]
    · exact (routedEv_shows ..).1
    · exact (routedEv_shows ..).2.1.trans tells.symm
    · rw [(routedEv_shows ..).2.2.1]; exact .nil
    · rw [(routedEv_shows ..).2.2.2.1]; exact .nil
  rcases back with rfl | ⟨protocol, d, is_, rfl⟩
  · cases record with
    | Transport protocol d =>
      exact handBack .Protocol rfl rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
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
  · exact handBack .Port is_ rfl (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

end StackGlue.Poll
