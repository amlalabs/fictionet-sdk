import StackProofs.Top.Glue.PollNativeUnifiedIpHeader
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareCall
import StackProofs.Top.Glue.PollNativeUnifiedIpCalls
import StackProofs.Top.Glue.PollNativeUnifiedIpNoticeFailure
import StackProofs.Top.Glue.PollNativeUnifiedCapNoticeAddress
import StackProofs.Top.Glue.PollNativeUnifiedCapNoticeParameters
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability

/-! The admitted-clock operations on the unified native IP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The exact grouped packet receipts needed by the layer's native dispatch. -/
theorem ipNativeUnifiedRel_arrive
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {deviceMtu : U32}
    (mtu : c₀.mtu.val = deviceMtu.val)
    (v4 : ∀ {s l h} (now : U64) p link,
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)))
    (v6 : ∀ {s l h} (now : U64) p mc,
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)))
    {s l h} (now : U64) (b : ToIp (Slice U8))
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) (evidence : linkSixNoticeMtuOk deviceMtu b) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  cases b with
  | Packet input =>
    cases input with
    | Ipv4 p link => exact v4 now p link rel clock
    | Ipv6 p mc => exact v6 now p mc rel clock
    | Failure f => exact ipNativeUnifiedRel_notice_failure now f rel
  | Unreachable u => exact ipNativeUnifiedRel_notice_unreachable now u rel
  | Parameters p => exact ipNativeUnifiedRel_notice_parameters now p rel
  | Address report =>
    exact ipNativeUnifiedRel_notice_address now report (by rw [mtu]; exact evidence) rel

/-- Assemble the IP specifications at the actual header read site and with
the notice evidence supplied by the configured link. -/
theorem ipNativeUnifiedRel_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) (deviceMtu : U32)
    (arrive : ∀ {s l h} (now : U64) (b : ToIp (Slice U8)),
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now → linkSixNoticeMtuOk deviceMtu b →
      IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b)
    (header : ∀ {s l h} (rq : IpSend U32 Unit),
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      Last6Fresh (liveRoutes6 s) s →
      IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq) :
    IpAdmittedClockSpec R MB (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true
      (some (linkSixNoticeMtuOk deviceMtu)) (some (fun s => Last6Fresh (liveRoutes6 s) s)) where
  kept := fun rel => rel.kept
  arriveAt := fun now b rel clock evidence => arrive now b rel clock evidence
  call := fun now q adm rel => ipNativeUnifiedRel_call_spec now q rel adm
  pull := fun now rel => ipNativeUnifiedRel_pull_spec now rel
  headerDecision := fun rq rel => by
    obtain ⟨o, ran, bounded⟩ := ipNativeUnifiedRel_header_decision rq rel
    exact ⟨o, _, ran, rel, ran, bounded⟩
  header := fun rq rel fresh => by
    obtain ⟨o, hHead, ready, later, never⟩ := header rq rel fresh
    have decision := layer_header_of_host hHead
    refine ⟨o, _, decision, rel, decision, ?_, later, never⟩
    intro hd isReady
    subst o
    obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd hHead
    refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, (ready hd rfl).2⟩
    intro now clock out fits sized
    obtain ⟨next, out', events, wrapped, payload, live, atTime, onTime⟩ := (ready hd rfl).1 now clock out fits sized
    have length := ip_wrap_length wrapped
    have noPadding : pad hd.least.val out'.val = out'.val :=
      pad_of_le (by rw [least]; exact Nat.zero_le _)
    refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
    · rw [noPadding]
      change out'.length = hd.requested.bytes.val
      change out.length - hd.len.val = rq.payload.val at sized
      rw [length, bytes]
      omega
    · simpa only [noPadding] using live
  want := fun now rq rel => ipNativeUnifiedRel_want now rq rel
  prepareAt := fun now rel clock => ipNativeUnifiedRel_prepareAt now rel clock
  unblocked := fun rel => by
    obtain ⟨s', run, _, next⟩ := ipNativeUnifiedRel_unblocked_spec rel
    exact ⟨s', run, next⟩
  wake := fun rel => ipNativeUnifiedRel_wake_spec rel

#print axioms ipNativeUnifiedRel_arrive
#print axioms ipNativeUnifiedRel_admittedClockSpec

end StackGlue.Poll
