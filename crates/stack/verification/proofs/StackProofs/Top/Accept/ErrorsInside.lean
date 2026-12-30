import IpLayer.Top.Inside.ErrorHeard
import IpLayer.Top.Inside.HeardUnreachable
import IpLayer.Top.Runs.Routed
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Glue.FromInside

/-! # No hard ICMP error about a connection comes from inside the host

A hard error is a Destination Unreachable, and the host sends itself one only about a packet that a transport handed back. TCP hands
none back. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipReadErr4 ipReadErr6)
open StackHeadlineJoin (ipUpRouted)
open TcpProtoSpec hiding byteAt
open TcpProtoSpec.HostCalls
open TcpTop (CameFor)

set_option autoImplicit false

namespace StackAccept

variable {error : fictionet_interface_datagrams.Errored (Slice U8)}

/-- A hard error is a Destination Unreachable: type 3 in ICMPv4, 1 in ICMPv6. -/
private theorem hard_type {e : FictionetSpec.Ip.Host.Error} (hard : (tcpErroredOf error).hard = true)
    (reads : ipReadErr4 error e ∨ ipReadErr6 error e) : byteAt e.control.bytes 0 = if e.control.ipv6 then 1 else 3 := by
  have first {start length : Nat} {b : List UInt8} (some_ : 0 < length) : byteAt (slice b start length) 0 = byteAt b start := by
    simp [slice, byteAt, some_]
  rcases reads with ⟨-, long, ends, -, version, ipv6, -, -, -, -, -, -, bytes, -, -, -, -, -, kind, -, -, -, family⟩ |
      ⟨-, long, ends, -, version, ipv6, -, -, -, -, -, -, bytes, -, -, -, -, -, kind, -, -, -, family⟩ <;>
    rw [bytes, first (by omega), ← kind, ipv6] <;> split at family
  all_goals first
    | exact family.elim
    | exact absurd (version.symm.trans family.1) (by decide)
    | rename_i ends _; simp only [tcpErroredOf, TcpProtoSpec.IcmpError.hard, ends] at hard; simp at hard ⊢; exact hard.1

/-- **No event inside the host hands TCP a hard error**, while no packet of TCP was handed back. -/
theorem no_hard_error_inside {c₀ : fictionet_layer_ip.Config} {e4₀ g4 g6 six₀} {log : List IpNativeRoutedEv} {last : IpEvolvedState}
    {was : Turning} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log last) (crossed : StackGlue.Poll.Crossed c₀ log was)
    (kept : ∀ p link why, .handBack p link why ∈ log.flatMap (ipNativeRoutedAbove c₀) → ∃ protocol ≠ 6, NamesProtocol protocol p)
    {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {u : Whole.Up} {n : U8}
        {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}
    {K : TcpProtoSpec.Bytes → Prop} (there : .inHost now ev taken ∈ log) (up : u ∈ ipEvolvedUp c₀ (.normal ev))
    (reads : RfcFormIpReading.ipReading.up (.record (.Upward (.Error n error))) u)
    (tcp : ipUpRouted.protocol (.Upward (.Error n error)) = ok fictionet_layer_tcp.PROTOCOL)
    (hard : CameFor pair (tcpReading.below [] (.record (.Upward (.Error n error)))) K) : False := by
  obtain rfl := Library.ok_inj tcp
  cases u with
  | upward out => ?_
  | _ => exact reads.elim
  cases out with
  | error protocol e => ?_
  | _ => exact reads.elim
  obtain ⟨rfl, reads⟩ := reads
  rw [show fictionet_layer_tcp.PROTOCOL.val = 6 by unfold fictionet_layer_tcp.PROTOCOL; rfl] at up
  have type := hard_type hard reads
  obtain ⟨f, ⟨_, _, -, -, plain, told⟩, below⟩ := crossed.left_of_up there up rfl
  obtain ⟨_, _, rfl⟩ := List.append_of_mem there
  rw [List.append_cons] at runs
  obtain ⟨_, runs⟩ := runs_prefix runs
  obtain ⟨_, -, step⟩ := ipNativeRoutedRuns_snoc_inv runs
  obtain ⟨_, _, move, -⟩ := step.inside
  have about : UnreachableAbout 6 f.bytes := by
    obtain ⟨p, link, _, came, got⟩ | ⟨p, group, came, got⟩ := heard_error move.step below up <;>
      unfold arrivalOf at came <;> split at came <;> cases came
    · obtain ⟨accepted, -, _, -, -, _, -, rfl⟩ := id got
      exact .inl (heard_unreachable4 (plain.resolve_right fun ⟨_, six⟩ =>
        absurd (accepted.1.1.2.1.symm.trans six.formed.2.1) (by decide)) got type)
    · obtain ⟨_, accepted, -, -, _, _, -, -, -, -, -, _, -, rfl⟩ := id got
      obtain ⟨_, plain⟩ := plain.resolve_left fun four => absurd (four.formed.2.1.symm.trans accepted.1.2.1) (by decide)
      exact .inr (heard_unreachable6 plain got type)
  obtain ⟨p, link, why, back, names⟩ := told 6 about
  obtain ⟨_, other, named⟩ := kept p link why back
  exact other (names _ named)

end StackAccept
