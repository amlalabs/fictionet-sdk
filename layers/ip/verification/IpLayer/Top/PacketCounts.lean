import IpLayer.Top.Arrive.Answers
import IpLayer.Top.HostView
import IpLayer.Top.RefusedCounts
import RfcFormIpReading

/-! # What IP answers and counts for whole packets and held IPv6 datagrams

A whole IPv4 packet is never held for reassembly, any datagram handed up from a whole IPv4 or IPv6
packet is a prefix of that packet, and releasing a held IPv6 reassembly leaves the IPv4 error rate
limit unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

/-- IP holds a completed IPv6 reassembly awaiting `Holds::release`. -/
def HeldIpv6 (mem : Mem) (ip : IpState) : Prop :=
  IpLayerMoves.SlotOf mem ip.reasm.slots ip.reasm.holding.val .V6

/-- A whole IPv4 packet is never held for reassembly, and any datagram it hands up is a prefix of
the packet. -/
theorem arrive_ipv4_whole_answer {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {p : Slice U8} {cast : fictionet_interface_packets.LinkCast} {answer}
    (ran : (Takes mem).arrive ip now (.Packet (.Ipv4 p cast)) = ok (answer, next))
    (whole : Whole4 (RfcFormIpReading.ipWire p.val)) :
    answer ≠ .Held ∧ ∀ protocol d, answer = .Up (.Upward (.Transport protocol d)) → d.packet.val <+: p.val := by
  have notFrag : ¬ (v4MF (wire p.val) = true ∨ v4FragmentOffset (wire p.val) ≠ 0) := by
    rintro (more | later)
    · exact Bool.false_ne_true (whole.1.symm.trans more)
    · exact later whole.2
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv4 p cast)) = ok (answer, next) at ran
  have ans : IpLayerMoves.WholeAnswer p.val answer :=
    (arrive_answers laws ran).resolve_right notFrag
  refine ⟨?_, ?_⟩
  · intro held
    rw [held] at ans
    cases ans
  · intro protocol d up
    rw [up] at ans
    cases ans with
    | datagram begins => exact begins

/-- Any datagram handed up by `Takes::arrive` from an IPv6 packet is a prefix of that packet. -/
theorem arrive_ipv6_up_prefix {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {p : Slice U8} {group : Bool} {answer}
    (ran : (Takes mem).arrive ip now (.Packet (.Ipv6 p group)) = ok (answer, next)) :
    ∀ protocol d, answer = .Up (.Upward (.Transport protocol d)) → d.packet.val <+: p.val := by
  intro protocol d up
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv6 p group)) = ok (answer, next) at ran
  rcases arrive_answers laws ran with whole | frag
  · rw [up] at whole
    cases whole with
    | datagram begins => exact begins
  · rcases frag with done | ⟨held, _⟩
    · rw [up] at done; cases done
    · rw [up] at held; cases held

/-- When `Takes::arrive` holds an IPv6 packet, IP holds a completed IPv6 reassembly. -/
theorem arrive_ipv6_held {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {p : Slice U8} {group : Bool}
    (ran : (Takes mem).arrive ip now (.Packet (.Ipv6 p group)) = ok (.Held, next)) :
    HeldIpv6 mem next := by
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv6 p group)) = ok (.Held, next) at ran
  rcases arrive_answers laws ran with whole | frag
  · cases whole
  · rcases frag with done | ⟨_, six⟩
    · cases done
    · exact six

/-- A path-MTU lesson keeps a held IPv6 reassembly. -/
theorem path_too_big_held_ipv6 {mem : Mem} {ip next : IpState} {now : U64}
    {lesson : fictionet_interface_datagrams.TooBig}
    (ran : Ip.path_too_big mem ip now lesson = ok next) (six : HeldIpv6 mem ip) :
    HeldIpv6 mem next := by
  unfold HeldIpv6 at six ⊢
  rwa [path_too_big_reasm ran]

/-- Releasing a held IPv6 reassembly leaves the IPv4 error rate limit unchanged. -/
theorem release_held_ipv6_reads {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {why : Option (Option Refused)}
    (run : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release ip now why = ok next)
    (six : HeldIpv6 mem ip) :
    Keeps (fun view after => after.errors4 = view.errors4) mem ip next := by
  have limitEq : next.host.limit4 = ip.host.limit4 := by
    change Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now why = ok next at run
    unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at run
    obtain ⟨_, answered, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    split at answered
    · obtain ⟨slot, read, answered⟩ := Library.bind_ok_inv answered
      obtain ⟨_, -, answered⟩ := Library.bind_ok_inv answered
      rcases why with _ | _ | which
      · cases Library.ok_inj answered; rfl
      · cases Library.ok_inj answered; rfl
      · obtain ⟨_, _, tick⟩ := host_tick_val mem ip.host now
        obtain rfl := tick.host_eq
        dsimp only at answered
        rw [tick.run, bind_ok] at answered
        simp only [Std.uncurry_apply_pair] at answered
        split at answered
        · rename_i four
          exfalso
          obtain ⟨held, there, _, isSix⟩ := six
          unfold reasm.Reassembly.slot at read
          obtain ⟨_, taken, index⟩ := Library.bind_ok_inv read
          cases (IpLayerMoves.slot_read taken index).unique there
          rw [four] at isSix
          cases isSix
        · exact (v6_refused_keeps_limit4 answered :)
    · cases Library.ok_inj answered; rfl
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  refine ⟨after, read, ?_⟩
  dsimp only
  rw [read.errors4, reads.errors4, limitEq]

end IpLayerTop
