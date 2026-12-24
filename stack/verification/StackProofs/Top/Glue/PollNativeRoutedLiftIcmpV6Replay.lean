import StackProofs.Top.Glue.PollNativeRoutedLiftV6SendReport
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Icmp
import StackProofs.Top.Glue.PollNativeV4Slot
import IpLayer.Top.Join.HostParts

/-! Replay actual native IPv6 control processing with the original IPv4 cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem icmpReplayBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

abbrev RoutedV6IcmpArrival :=
  fictionet_core.layer.Arrival
    (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken

abbrev withV4Slot (h : StackHost R MB) (v : V4Slot) : StackHost R MB :=
  { h with redirect4_set := v.set, redirect4_src := v.source, redirect4_dst := v.destination
           redirect4_tos := v.tos, redirect4_gw := v.gateway, last4 := v.last }

/-- `v6.send` neither reads nor writes the IPv4 Redirect or the last IPv4 route. -/
theorem v6_send_v4Slot (h : StackHost R MB) (ends : U128 × U128)
    (msg : fictionet_proto_ip.icmp.Message) (body : Std.Array (Slice U8) 3#usize) (room : Usize) (v : V4Slot) :
    v6.send (ipMem R MB) (withV4Slot h v) ends msg body room =
      Std.bind (v6.send (ipMem R MB) h ends msg body room) (fun r => ok (withV4Slot r v)) := by
  unfold v6.send; frame_steps

/-- Nor does `v6.echo`. -/
theorem v6_echo_v4Slot (h : StackHost R MB) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) (v : V4Slot) :
    v6.echo (ipMem R MB) (withV4Slot h v) header offset request p =
      Std.bind (v6.echo (ipMem R MB) h header offset request p) (fun r => ok (withV4Slot r v)) := by
  unfold v6.echo
  frame_steps [v6_send_v4Slot]

/-- Native Echo encodes and sends the same IPv6 reply with the actual original
IPv4 Redirect and last-route fields retained. -/
theorem v6_echo_clearV4
    (host next : StackHost R MB) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (run : v6.echo (ipMem R MB) (clearV4Host host) header offset request p = ok next) :
    v6.echo (ipMem R MB) host header offset request p = ok (restoreV4Host host next) := by
  have frame := v6_echo_v4Slot (clearV4Host host) header offset request p (v4SlotOf host)
  have kept := v6_echo_v4Slot (clearV4Host host) header offset request p (v4SlotOf (clearV4Host host))
  change v6.echo (ipMem R MB) (clearV4Host host) header offset request p = _ at kept
  rw [run, bind_ok] at frame kept
  have same : next = withV4Slot next (v4SlotOf (clearV4Host host)) := Library.ok_inj kept
  refine Eq.trans frame (congrArg ok ?_)
  rw [same]
  rfl

/-- Native ICMPv6 uses the same actual decoder, quotes and Echo response
after restoring the IPv4 Redirect and last-route fields. -/
theorem v6_icmp_clearV4
    (host next : StackHost R MB) (now : U64) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize) (arrived : RoutedV6IcmpArrival)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset)
    (run : v6.icmp (ipMem R MB) (clearV4Host host) now false p = ok (arrived, next)) :
    v6.icmp (ipMem R MB) host now false p = ok (arrived, restoreV4Host host next) := by
  let mem := ipMem R MB
  have getMessage : ∃ om, v6.message_of header offset p = ok om := by
    unfold v6.icmp at run
    rw [decode, bind_ok] at run
    dsimp only at run
    rw [tail] at run
    dsimp only at run
    obtain ⟨om, read, _⟩ := Library.bind_ok_inv run
    exact ⟨om, read⟩
  obtain ⟨om, read⟩ := getMessage
  rw [v6_icmp_dispatch_ev mem (clearV4Host host) now false p header offset om decode tail read] at run
  rw [v6_icmp_dispatch_ev mem host now false p header offset om decode tail read]
  have unchanged {a : RoutedV6IcmpArrival}
      (same : ok (a, clearV4Host host) = ok (arrived, next)) :
      ok (a, host) = ok (arrived, restoreV4Host host next) := by
    obtain ⟨arrival, finalHost⟩ := Prod.mk.inj (Library.ok_inj same)
    rw [← arrival, ← finalHost]
    rfl
  have quoted
      (quote : (do
        let value ← v6.quoted header offset false p
        match value with
        | none => ok (.Done, clearV4Host host)
        | some error => ok (.Up error, clearV4Host host)) = ok (arrived, next)) :
      (do
        let value ← v6.quoted header offset false p
        match value with
        | none => ok (.Done, host)
        | some error => ok (.Up error, host)) = ok (arrived, restoreV4Host host next) := by
    obtain ⟨value, parsed, exactUp⟩ := Library.bind_ok_inv quote
    refine icmpReplayBind parsed ?_
    cases value <;> exact unchanged exactUp
  cases om with
  | none => exact unchanged run
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      exact quoted run
    | V6PacketTooBig mtu =>
      dsimp only at run ⊢
      obtain ⟨size, cast, body⟩ := Library.bind_ok_inv run
      refine icmpReplayBind cast ?_
      by_cases small : size < v6.MTU_MIN
      · simp only [small, ↓reduceIte] at body ⊢
        exact unchanged body
      · simp only [small, ↓reduceIte] at body ⊢
        exact quoted body
    | V6EchoRequest _ request =>
      dsimp only at run ⊢
      obtain ⟨next0, echo, outcome⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj outcome)
      exact icmpReplayBind (v6_echo_clearV4 host next0 header offset request p echo) rfl
    | V6Unknown kind _ =>
      dsimp only at run ⊢
      by_cases oldError : kind < 128#u8
      · simp only [oldError, ↓reduceIte] at run ⊢
        exact quoted run
      · simp only [oldError, ↓reduceIte] at run ⊢
        exact unchanged run
    | _ => exact unchanged run

end StackGlue.Poll
