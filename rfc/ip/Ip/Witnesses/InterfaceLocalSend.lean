import Ip.Witnesses.Fixtures

/-! # Sending to an interface-local group (RFC 4291 2.7)

A packet to `ff01::1` goes out on a loopback interface and on no other. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.InterfaceLocalSendWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Witness
open FictionetSpec.Ip.AuditClaudeWitnesses

/-- `ff01::1`, all nodes of one interface. -/
def interfaceNodes : BitVec 128 := 0xff010000000000000000000000000001#128

/-- `ff02::1`, all nodes of one link. -/
def linkNodes : BitVec 128 := 0xff020000000000000000000000000001#128

/-- A node with the address `2001:db8::1`. `loopback` says whether its interface
is a loopback one. -/
def node (loopback : Prop) : Ipv6NodeAddresses :=
  { ownUnicast := (· = addr6 uni6), ownUnicastOnIface := (· = addr6 uni6),
    ownAnycast := fun _ => False, memberOf := fun _ => False, loopback }

/-- The header of a UDP packet from `2001:db8::1` to `dst`. -/
def header (dst : BitVec 128) : Ipv6Header :=
  { trafficClass := 0, flowLabel := 0, payloadLength := 8, nextHeader := 17, hopLimit := 1
    src := addr6 uni6, dst }

/-- Negative witness: on an ordinary link the packet to `ff01::1` may not go. -/
theorem interface_local_not_to_network :
    ¬ Ipv6NodeMaySend (node False) true (header interfaceNodes) := by
  unfold Ipv6NodeMaySend node header interfaceNodes uni6 addr6
  decide +kernel

/-- Positive witness: on a loopback interface it may. -/
theorem interface_local_to_loopback :
    Ipv6NodeMaySend (node True) true (header interfaceNodes) := by
  unfold Ipv6NodeMaySend node header interfaceNodes uni6 addr6
  decide +kernel

/-- Positive witness: a packet to the link-local group `ff02::1` may go on both. -/
theorem link_local_group_may_go (loopback : Prop) :
    Ipv6NodeMaySend (node loopback) true (header linkNodes) := by
  refine ⟨.inl rfl, by decide +kernel, by decide +kernel, by decide +kernel, fun _ =>
    ⟨by decide +kernel, by decide +kernel, fun scope => absurd scope (by decide +kernel)⟩⟩

/-- Negative witness: whatever else a send to `ff01::1` asks for, a host on an
ordinary link builds no packet for it. -/
theorem interface_local_not_built (cfg : HostConfig) (ordinary : cfg.loopback = false) (req : Send)
    (destination : addr6 req.destination = interfaceNodes) (f : StackBoundary.Frame) :
    ¬ Ipv6Built cfg req f := by
  rintro ⟨-, -, -, -, pk, off, -, maySend, -, -, -, -, dst, -⟩
  have loopback := (maySend.2.2.2.2 rfl).2.2
  rw [dst, destination] at loopback
  have : cfg.loopback = true := loopback (by decide +kernel)
  rw [ordinary] at this
  cases this

end FictionetSpec.Ip.InterfaceLocalSendWitnesses
