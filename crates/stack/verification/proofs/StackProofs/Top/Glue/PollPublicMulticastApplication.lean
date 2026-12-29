import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicMulticastApplicationCall
import StackProofs.Top.Glue.PollPublicMulticastApplicationMembers
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.MldPacketRead

/-! The public group calls, read at the state they return. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip
open IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A group call always returns. -/
theorem multicast_call_returns {s : stackOn! lm R MB} {owed : List StackBoundary.Frame}
    (ready : MulticastReady s.ip owed) (call : MulticastCall) :
    ∃ joined out, call.run s = ok (joined, out) := by
  obtain ⟨joined, out, _, run, _⟩ := multicast_call_spec ready call
  exact ⟨joined, out, run⟩

/-- What a successful group call did, whichever branch it took. The stack it returns is ready for
the next call with what is owed then. -/
theorem multicast_call_receipt {s out : stackOn! lm R MB} {owed : List StackBoundary.Frame}
    {call : MulticastCall} {joined : Bool} (ready : MulticastReady s.ip owed)
    (returned : call.run s = ok (joined, out)) :
    ∃ after, MulticastReceipt call s owed joined out after ∧ MulticastReady out.ip after := by
  obtain ⟨joined', out', after, run, receipt, next⟩ := multicast_call_spec ready call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (returned.symm.trans run))
  exact ⟨after, receipt, next⟩

/-- A configured history of IP gives what a group call reads. -/
theorem IpNativeUnifiedAt.multicastReady {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    MulticastReady s st.q.owed := by
  have bounds := atSt.inv.nativeBounds
  have routed := atSt.inv
  have size : c.mtu.val ≤ s.host.icmp.size.val := routed.icmpSizeMtu
  have config : s.host.config.mtu = c.mtu := routed.mtuEq
  have floor := bounds.mtuGe
  rw [config] at floor
  exact {
    groups4 := routed.groups4Len, groups6 := routed.groups6Len
    addresses4 := bounds.v4Len, addresses6 := bounds.v6Len, countHalf := bounds.icmpCountHalf
    slot := by omega
    slot6 := by rw [config]; omega
    held6 := fun some => by
      obtain ⟨g, inside⟩ := List.exists_mem_of_ne_nil _ some
      rw [config]
      exact (atSt.inv.cfgOk.groups6_ok g (routed.groups6Take ▸ inside)).2.2.2
    owes := routed.owed }

/-- What a successful group call did at a configured history of IP. -/
theorem IpNativeUnifiedAt.multicast_call {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l h st}
    {s out : stackOn! lm R MB} {call : MulticastCall} {joined : Bool}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st)
    (returned : call.run s = ok (joined, out)) :
    ∃ after, MulticastReceipt call s st.q.owed joined out after ∧ MulticastReady out.ip after :=
  multicast_call_receipt atSt.multicastReady returned

/-- The octets of a call that answered `true` are the RFC message of the call. -/
theorem MulticastReceipt.message {s out : stackOn! lm R MB} {owed after : List StackBoundary.Frame}
    {call : MulticastCall} (receipt : MulticastReceipt call s owed true out after)
    (cfg : Ipv6Config) : MulticastMessage cfg s.ip call (call.octets s.ip) := by
  have groups : call.Groups s.ip out.ip true := by cases receipt <;> assumption
  cases call with
  | join4 group =>
    obtain ⟨d, read⟩ := IpLayerMulticast.igmpPacket_read .V2Report (by simp) (multicastSource4 s.ip)
      group group
    exact .join4 group _ d read.encodes read.source read.options read.alert
      ⟨groups.1.reportable, read.destination, read.ttl, read.protocol, read.message⟩
  | leave4 group =>
    obtain ⟨d, read⟩ := IpLayerMulticast.igmpPacket_read .Leave (by simp) (multicastSource4 s.ip)
      igmp.ALL_ROUTERS group
    exact .leave4 group _ d read.encodes read.source read.options read.alert
      ⟨groups.1.reportable, read.destination.trans IpLayerMulticast.igmp_all_routers_bv, read.ttl,
        read.protocol, read.message⟩
  | join6 group =>
    obtain ⟨p, read⟩ := IpLayerMulticast.mldPacket_read cfg .ChangeToExclude (multicastSource6 s.ip)
      group
    exact .join6 group _ p _ _ read.encodes read.source read.extensions read.alert read.upper
      ⟨groups.1.reportable.2, by rw [read.source]; exact multicastSource6_valid s.ip,
        read.destination, read.hopLimit, rfl, read.message⟩
  | leave6 group =>
    obtain ⟨p, read⟩ := IpLayerMulticast.mldPacket_read cfg .ChangeToInclude (multicastSource6 s.ip)
      group
    exact .leave6 group _ p _ _ read.encodes read.source read.extensions read.alert read.upper
      ⟨groups.1.reportable, by rw [read.source]; exact multicastSource6_valid s.ip,
        read.destination, read.hopLimit, rfl, read.message⟩

/-- A message is made exactly when the call answered `true` and the ring had a place. -/
theorem MulticastReceipt.owed_after {s out : stackOn! lm R MB} {owed after : List StackBoundary.Frame}
    {call : MulticastCall} {joined : Bool}
    (receipt : MulticastReceipt call s owed joined out after) :
    after = if joined = true ∧ s.ip.host.icmp.len ≠ s.ip.host.icmp.count
      then owed ++ [call.frame s.ip] else owed := by
  cases receipt with
  | refused => simp
  | ringFull _ _ _ full => simp [full]
  | queued _ _ _ room =>
    have ne : s.ip.host.icmp.len ≠ s.ip.host.icmp.count := fun e => by rw [e] at room; omega
    simp [ne]

/-- The groups after the call are the ones RFC 2236 and RFC 3810 give. -/
theorem MulticastReceipt.transition {s out : stackOn! lm R MB} {owed after : List StackBoundary.Frame}
    {call : MulticastCall} (receipt : MulticastReceipt call s owed true out after)
    (distinct4 : (liveGroups4 s.ip).Nodup) (distinct6 : (liveGroups6 s.ip).Nodup) :
    match call with
    | .join4 group => Igmp2JoinTransition (· ∈ (liveGroups4 s.ip).map UScalar.bv)
        (· ∈ (liveGroups4 out.ip).map UScalar.bv) group.bv
    | .leave4 group => Igmp2LeaveTransition (· ∈ (liveGroups4 s.ip).map UScalar.bv)
        (· ∈ (liveGroups4 out.ip).map UScalar.bv) group.bv
    | .join6 group => Mld2JoinTransition (· ∈ (liveGroups6 s.ip).map UScalar.bv)
        (· ∈ (liveGroups6 out.ip).map UScalar.bv) group.bv
    | .leave6 group => Mld2LeaveTransition (· ∈ (liveGroups6 s.ip).map UScalar.bv)
        (· ∈ (liveGroups6 out.ip).map UScalar.bv) group.bv := by
  have groups : call.Groups s.ip out.ip true := by cases receipt <;> assumption
  cases call with
  | join4 group => exact ⟨groups.1.reportable, groups.1.members⟩
  | leave4 group => exact ⟨groups.1.reportable, groups.1.members distinct4⟩
  | join6 group => exact ⟨groups.1.reportable.2, groups.1.members⟩
  | leave6 group => exact ⟨groups.1.reportable, groups.1.members distinct6⟩

/-- No call puts a group in a table twice. -/
theorem MulticastReceipt.distinct {s out : stackOn! lm R MB} {owed after : List StackBoundary.Frame}
    {call : MulticastCall} {joined : Bool}
    (receipt : MulticastReceipt call s owed joined out after)
    (distinct4 : (liveGroups4 s.ip).Nodup) (distinct6 : (liveGroups6 s.ip).Nodup) :
    (liveGroups4 out.ip).Nodup ∧ (liveGroups6 out.ip).Nodup := by
  have groups : call.Groups s.ip out.ip joined := by cases receipt <;> assumption
  cases call with
  | join4 group | leave4 group =>
    obtain ⟨change, table, len⟩ := groups
    exact ⟨change.nodup distinct4, by unfold liveGroups6; rw [table, len]; exact distinct6⟩
  | join6 group | leave6 group =>
    obtain ⟨change, table, len⟩ := groups
    exact ⟨by unfold liveGroups4; rw [table, len]; exact distinct4, change.nodup distinct6⟩

/-- The MLDv2 source is `::` when no link-local address is held, and otherwise the first one. -/
theorem multicastSource6_cases (ip : StackDriven.IpState R MB) :
    (multicastSource6 ip = 0#u128 ∧ ∀ held ∈ liveAddrs6 ip,
        MulticastWire.v6IsLinkLocal held.address.bv.toNat = false) ∨
    ∃ before held after, liveAddrs6 ip = before ++ held :: after ∧
      multicastSource6 ip = held.address ∧
      MulticastWire.v6IsLinkLocal held.address.bv.toNat = true ∧
      ∀ e ∈ before, MulticastWire.v6IsLinkLocal e.address.bv.toNat = false :=
  linkLocalSource6_cases (liveAddrs6 ip)

end StackGlue.Poll
