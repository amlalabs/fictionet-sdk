import StackProofs.Top.Accept.TcpSource
import StackProofs.Acceptance.Sent

/-! # The destination of a unicast datagram admitted to TCP is specified -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls TcpProtoSpec.HostCalls
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop IpLayerWire

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem all_zero {n a : Nat} (fits : a < 256 ^ n)
    (zeros : ∀ octet ∈ natBytes n a, octet = 0) : a = 0 := by
  apply natBytes_inj n _ _ fits (Nat.pow_pos (by decide))
  have empty : ∀ octet ∈ natBytes n 0, octet = 0 := by simp [natBytes]
  have left : natBytes n a = List.replicate n 0 :=
    List.eq_replicate_iff.mpr ⟨by simp [natBytes], zeros⟩
  have right : natBytes n 0 = List.replicate n 0 :=
    List.eq_replicate_iff.mpr ⟨by simp [natBytes], empty⟩
  exact left.trans right.symm

/-- All-zero octets are impossible for the destination of a unicast datagram handed to TCP. -/
theorem tcp_destination_nonzero {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m)
    (installs : ∀ change, .evolved (.commit change) ∈ m.ipLog →
      ∀ entry ∈ change.six.configured, entry.cidr.1 ≠ natBytes 16 0)
    {number : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) (delivery : dg.delivery = .Unicast) :
    ¬ ∀ octet ∈ wireOf (tcpDgDestination dg.endpoints), octet = 0 := by
  intro zeros
  obtain ⟨rfl, d, made, reads⟩ := tcp_received reached came
  obtain ⟨_, drawn⟩ := reached.ip.allowed
  have runs := ipNativeRoutedRfcIds4_allowed drawn
  have wire := RfcFormIpReading.ipReading_transport_wire dg 6#u8 _ reads
  unfold RfcFormIpReading.ipDatagramWire at wire
  rcases reads.2 with four | six
  · obtain ⟨_, to_, _, _, _, _, _, directed, _, _, _, _, ⟨src, dst, endpoints⟩, _, _⟩ := four
    rw [endpoints] at wire zeros
    have dest : d.destination = natBytes 4 dst.val := to_.trans wire.1.2.2.1.symm
    have zero : dst.val = 0 := all_zero (n := 4) (u32_lt dst) zeros
    have broadcast := ipNativeRoutedRuns_zero_destination_broadcast runs made (by decide)
      (by rw [dest, zero]; rfl)
    have native := wire.2.1
    rw [← directed, broadcast, delivery] at native
    generalize dg.link = link at native
    cases link <;> cases Library.ok_inj native
  · obtain ⟨_, to_, _, _, _, _, _, _, _, _, _, _, ⟨src, dst, endpoints⟩, _, _, _⟩ := six
    rw [endpoints] at wire zeros
    have dest : d.destination = natBytes 16 dst.val := to_.trans wire.1.2.2.1.symm
    have zero : dst.val = 0 := all_zero (n := 16) (u128_lt dst) zeros
    obtain ⟨change, logged, entry, member, is⟩ :=
      ipNativeRoutedRuns_zero_destination6 runs ⟨rfl, rfl⟩ made (by decide) (dest.trans (congrArg _ zero))
    exact installs change logged entry member is

/-- The all-zero octet string of a local OPEN denotes an unspecified address. -/
theorem open_wire_nonzero {addr : addresses.Address} (specified : ¬ Unspecified addr) :
    ¬ ∀ octet ∈ wireOf (tcpToAddr addr), octet = 0 := by
  intro zeros
  apply specified
  cases addr with
  | V4 a => exact all_zero (n := 4) (u32_lt (core.num.U32.from_be_bytes a)) zeros
  | V6 a => exact all_zero (n := 16) (u128_lt (core.num.U128.from_be_bytes a)) zeros

end StackAccept
