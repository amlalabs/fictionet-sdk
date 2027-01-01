import IpLayer.Top.HeaderReady
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV4
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Fragment
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareCall
import StackProofs.Top.Glue.PollNativeUnifiedIpCalls
import StackProofs.Top.Glue.PollNativeUnifiedIpNoticeFailure
import StackProofs.Top.Glue.PollNativeUnifiedIpNoticeReports
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability

/-! The admitted-clock operations on the unified native IP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- The exact grouped packet receipts needed by the layer's native dispatch,
keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_arrive_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {deviceMtu : U32}
    (mtu : c₀.mtu.val = deviceMtu.val)
    {s l₀ l h} (now : U64) (b : ToIp (Slice U8))
    (rel : IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) (evidence : linkSixNoticeMtuOk deviceMtu b) :
    IpNativeUnifiedArrivesQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now b := by
  cases b with
  | Packet input =>
    cases input with
    | Ipv4 p link =>
      obtain ⟨⟨_, _, _, _, _, _, atSt⟩, htail⟩ := rel
      exact ipNativeUnifiedAt_arrive_v4_quiet atSt htail now p link clock
    | Ipv6 p mc => exact IpNativeUnifiedRel.arrive_v6_quiet now p mc rel clock
    | Failure f => exact ipNativeUnifiedRel_notice_failure_quiet now f rel
  | Unreachable u => exact ipNativeUnifiedRel_notice_unreachable_quiet now u rel
  | Parameters p => exact ipNativeUnifiedRel_notice_parameters_quiet now p rel
  | Address report =>
    exact ipNativeUnifiedRel_notice_address_quiet now report (by rw [mtu]; exact evidence) rel

/-- The exact grouped packet receipts needed by the layer's native dispatch. -/
theorem ipNativeUnifiedRel_arrive
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {deviceMtu : U32}
    (mtu : c₀.mtu.val = deviceMtu.val)
    {s l h} (now : U64) (b : ToIp (Slice U8))
    (rel : IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) (evidence : linkSixNoticeMtuOk deviceMtu b) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b :=
  (ipNativeUnifiedRel_arrive_quiet (apart := True) mtu now b ⟨rel, .refl⟩ clock evidence).imp (fun h => h.1)

/-- Assemble the IP specifications at every reached state, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_quiet_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (deviceMtu : U32)
    (mtu : c₀.mtu.val = deviceMtu.val) (l₀ : List IpNativeRoutedEv) :
    IpAdmittedClockSpec im (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀)
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
      (some (linkSixNoticeMtuOk deviceMtu)) where
  kept := fun rel => ipOwnClock_kept.2 rel.1.kept
  expireAt := fun now rel _ =>
    let ⟨s', es, ran, next, quiet, _⟩ := rel.1.expires now
    ⟨s', es, ran, next, rel.2.append quiet⟩
  arriveAt := fun now b rel clock evidence => ipNativeUnifiedRel_arrive_quiet mtu now b rel clock evidence
  call := fun now q adm rel => ipNativeUnifiedRel_call_spec_quiet now q rel adm
  pull := fun now rel => ipNativeUnifiedRel_pull_quiet now rel
  headerDecision := fun rq rel => by
    obtain ⟨o, ran, bounded⟩ := ipNativeUnifiedRel_header_decision rq rel.1
    exact ⟨o, _, ran, rel, ran, bounded⟩
  header := fun rq rel => by
    obtain ⟨o, hHead, ready, later, never⟩ := IpNativeUnifiedRel.header_quiet rq rel
    have decision := header_ready.mpr ⟨hHead, rfl⟩
    refine ⟨o, _, decision, rel, decision, ?_, later, fun why isNever now =>
      let ⟨es, live, atTime, onTime⟩ := never why isNever now
      ⟨es, live, atTime, onTime _ le_rfl⟩⟩
    intro hd isReady
    subst o
    obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem im) _ rq hd hHead
    refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, fun why selected =>
      let ⟨told, run, events⟩ := (ready hd rfl).2 why selected
      ⟨told, run, fun now => let ⟨es, live, atTime, onTime⟩ := events now
        ⟨es, live, atTime, onTime _ le_rfl⟩⟩⟩
    intro now clock out fits sized
    obtain ⟨next, out', events, wrapped, -, live, atTime, onTime⟩ := (ready hd rfl).1 now clock out fits sized
    have length := IpLayerTop.wrap_length wrapped
    have noPadding : pad hd.least.val out'.val = out'.val :=
      pad_of_le (by rw [least]; exact Nat.zero_le _)
    refine ⟨next, out', events, wrapped, length, IpLayerTop.wrap_keeps_body decision wrapped, ?_, ?_, atTime, onTime _ le_rfl⟩
    · rw [noPadding]
      change out'.length = hd.requested.bytes.val
      change out.length - hd.len.val = rq.payload.val at sized
      rw [length, bytes]
      omega
    · simpa only [noPadding] using live
  want := fun now rq rel =>
    let ⟨s', ran, next⟩ := rel.1.wants now rq
    ⟨s', [], ran, by rw [List.append_nil]; exact ⟨next, rel.2⟩, (fun _ inside => nomatch inside),
      fun recoverable => by simpa using recoverable⟩
  prepareAt := fun now rel _ => ipNativeUnifiedRel_prepareAt_quiet now rel
  unblocked := fun rel =>
    let ⟨s', run, next⟩ := rel.1.unblocked
    ⟨s', run, next, rel.2⟩
  wake := fun rel => ipNativeUnifiedRel_wake_spec rel.1

/-- Assemble the IP specifications at every reached state, with
the notice evidence supplied by the configured link. -/
theorem ipNativeUnifiedRel_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (deviceMtu : U32)
    (mtu : c₀.mtu.val = deviceMtu.val) :
    IpAdmittedClockSpec im (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
      (some (linkSixNoticeMtuOk deviceMtu)) where
  kept := fun rel => ipOwnClock_kept.2 rel.kept
  expireAt := fun now rel _ =>
    let ⟨s', es, ran, next, _⟩ := rel.expires (apart := True) now
    ⟨s', es, ran, next⟩
  arriveAt := fun now b rel clock evidence => ipNativeUnifiedRel_arrive mtu now b rel clock evidence
  call := fun now q adm rel => ipNativeUnifiedRel_call_spec now q rel adm
  pull := fun now rel => ipNativeUnifiedRel_pull_spec now rel
  headerDecision := fun rq rel => by
    obtain ⟨o, ran, bounded⟩ := ipNativeUnifiedRel_header_decision rq rel
    exact ⟨o, _, ran, rel, ran, bounded⟩
  header := fun rq rel => by
    obtain ⟨o, hHead, ready, later, never⟩ := rel.header rq
    have decision := header_ready.mpr ⟨hHead, rfl⟩
    refine ⟨o, _, decision, rel, decision, ?_, later, fun why isNever now =>
      let ⟨es, live, atTime, onTime⟩ := never why isNever now
      ⟨es, live, atTime, onTime _ le_rfl⟩⟩
    intro hd isReady
    subst o
    obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem im) _ rq hd hHead
    refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, fun why selected =>
      let ⟨told, run, events⟩ := (ready hd rfl).2 why selected
      ⟨told, run, fun now => let ⟨es, live, atTime, onTime⟩ := events now
        ⟨es, live, atTime, onTime _ le_rfl⟩⟩⟩
    intro now clock out fits sized
    obtain ⟨next, out', events, wrapped, -, live, atTime, onTime⟩ := (ready hd rfl).1 now clock out fits sized
    have length := IpLayerTop.wrap_length wrapped
    have noPadding : pad hd.least.val out'.val = out'.val :=
      pad_of_le (by rw [least]; exact Nat.zero_le _)
    refine ⟨next, out', events, wrapped, length, IpLayerTop.wrap_keeps_body decision wrapped, ?_, ?_, atTime, onTime _ le_rfl⟩
    · rw [noPadding]
      change out'.length = hd.requested.bytes.val
      change out.length - hd.len.val = rq.payload.val at sized
      rw [length, bytes]
      omega
    · simpa only [noPadding] using live
  want := fun now rq rel =>
    let ⟨s', ran, next⟩ := rel.wants now rq
    ⟨s', [], ran, by rw [List.append_nil]; exact next, (fun _ inside => nomatch inside),
      fun recoverable => by simpa using recoverable⟩
  prepareAt := fun now rel _ => ipNativeUnifiedRel_prepareAt now rel
  unblocked := fun rel => rel.unblocked
  wake := fun rel => ipNativeUnifiedRel_wake_spec rel

#print axioms ipNativeUnifiedRel_arrive_quiet
#print axioms ipNativeUnifiedRel_quiet_admittedClockSpec
#print axioms ipNativeUnifiedRel_arrive
#print axioms ipNativeUnifiedRel_admittedClockSpec

end StackGlue.Poll
