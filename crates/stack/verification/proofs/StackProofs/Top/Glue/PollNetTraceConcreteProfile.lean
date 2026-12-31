import StackProofs.Lemmas.TcpNotGrown
import StackProofs.Lemmas.UdpNotGrown
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge

/-! Public trace profiles for the concrete owned and borrowed storage of the sockets. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open alloc.vec (Vec)

set_option autoImplicit false

namespace StackGlue.Poll

theorem address_list_reads (addresses : UdpAddresses) :
    UdpEffect.ReadsAs udpAddressListInst addresses
      ⟨addresses.v4.to_slice, addresses.v6.to_slice, addresses.any_ip⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- The link's and the sockets' tables backed by owned vectors. The boot dictionary is the
one used by the constructor for this profile. -/
def PublicProfile.owned {D : Type} (im : IpMemory) (driver : device.Device D)
    (boot : fictionet_layer_udp.Bootstrap) : PublicProfile where
  ip := im
  link := .owned
  D := D
  TM := Unit
  UM := Unit
  TE := Vec sockets.TcpEntry
  UE := Vec sockets.UdpEntry
  B := Vec U8
  G := Vec fictionet_layer_tcp.assemble.Run
  C := Vec (fictionet_layer_tcp.conn.Conn (Vec U8) (Vec fictionet_layer_tcp.assemble.Run))
  O := Vec fictionet_layer_tcp.Owed
  U := Vec fictionet_layer_udp.Meta
  P := Vec U8
  Rows := Vec (fictionet_layer_udp.Socket (Vec fictionet_layer_udp.Meta) (Vec U8))
  Addr := UdpAddresses
  driver := driver
  tcp := vecTcpSocketsMemory
  udp := vecUdpSocketsMemory boot
  storage := {
    tcpLayer := vecTcpStorageLaws
    tcpEntries := vecTcpEntriesLawful
    tcpBuffers := vecBufferAsRefInjective
    tcpMemory := tcpMemoryLaws_refused vecTcpStorageLaws.rows rfl (fun _ _ => rfl) fun _ _ => rfl
    udpLayer := vecUdpStorageLaws boot
    udpEntries := vecUdpEntriesLawful boot
    udpMemory := udpMemoryLaws_refused (vecUdpStorageLaws boot).rows rfl (fun _ _ => rfl) fun _ _ => rfl
    setAddresses := by
      intro _ next addresses ran
      change ok next = ok addresses at ran
      cases Library.ok_inj ran
      exact address_list_reads next
  }

/-- The sockets' tables backed by caller-owned mutable slices, the link's by owned vectors. -/
def PublicProfile.borrowed {D : Type} (im : IpMemory) (driver : device.Device D)
    (boot : fictionet_layer_udp.Bootstrap) : PublicProfile where
  ip := im
  link := .owned
  D := D
  TM := Unit
  UM := Unit
  TE := Slice sockets.TcpEntry
  UE := Slice sockets.UdpEntry
  B := Slice U8
  G := Slice fictionet_layer_tcp.assemble.Run
  C := Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run))
  O := Slice fictionet_layer_tcp.Owed
  U := Slice fictionet_layer_udp.Meta
  P := Slice U8
  Rows := Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))
  Addr := UdpAddresses
  driver := driver
  tcp := borrowTcpSocketsMemory
  udp := borrowUdpSocketsMemory boot
  storage := {
    tcpLayer := borrowTcpStorageLaws
    tcpEntries := borrowTcpEntriesLawful
    tcpBuffers := borrowBufferAsRefInjective
    tcpMemory := tcpMemoryLaws_refused borrowTcpStorageLaws.rows rfl (fun _ _ => rfl) fun _ _ => rfl
    udpLayer := borrowUdpStorageLaws boot
    udpEntries := borrowUdpEntriesLawful boot
    udpMemory := udpMemoryLaws_refused (borrowUdpStorageLaws boot).rows rfl (fun _ _ => rfl) fun _ _ => rfl
    setAddresses := by
      intro _ next addresses ran
      change ok next = ok addresses at ran
      cases Library.ok_inj ran
      exact address_list_reads next
  }

#print axioms PublicProfile.owned
#print axioms PublicProfile.borrowed

end StackGlue.Poll
