import CoreProofs.Lemmas.StorageSliceVec
import FictionetStack
import StackProofs.Acceptance.OnMemory
import TcpLayer.Inv.TopInv.OfFrame
import UdpLayer.Top.AddressList
import UdpLayer.Top.RowsGrown
import UdpLayer.Top.UnboundRow

/-! # The network a public trace runs on

`PublicProfile` names the native types and instances of one `Net`: its device, the memory of its link, its
two socket tables, and the laws of their storage. It says nothing of a call: what
a call does is a law of its own (`PollNetTraceStep*`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect.StorageSliceVec

/-- All storage laws required of a UDP layer `memory.Memory` by
`udp_meets_rfc`, `HeadlineJoin`, and report-drain lemmas. -/
structure UdpStorageLaws
    {MU Meta Payload Rows Addresses : Type}
    (mem : fictionet_layer_udp.memory.Memory MU Meta Payload Rows Addresses) : Prop where
  metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst
  payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst
  rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Standard fixed-array UDP local address list used by both `BorrowUdp` and
`OwnedUdp` (`fictionet_layer_udp::Addresses`). -/
abbrev UdpAddresses :=
  fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize)

end StackEffect.StorageSliceVec

open StackEffect.StorageSliceVec

namespace StackGlue.Poll

variable {m : LinkMemory} {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- Each step keeps the actual device state, including the writeback when
the device lends no usable transmit buffer. -/
structure EgressState (m : LinkMemory) (im : IpMemory) (D TM UM TE UE B G C O U P Rows Addr : Type) where
  ifaceState : ifaceOn! m im
  dev : D
  sockets : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The generated functions return their state as a product. -/
def EgressState.toTuple (s : EgressState m im D TM UM TE UE B G C O U P Rows Addr) :
    ifaceOn! m im × D × sockets.SocketSet TM UM TE B G C O UE U P Rows Addr :=
  (s.ifaceState, s.dev, s.sockets)

/-- What `UdpMemory::grow` leaves of the rows and the entries, asked for one with queues of the sizes in `config`:
one more unbound row and one more empty entry when it answers `more`, and otherwise what there was. -/
structure UdpGrown {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (config : fictionet_layer_udp.memory.Config) (rows : Rows) (entries : UE) (more : Bool) (rows' : Rows) (entries' : UE) :
    Prop where
  rows : ∃ added, added.length = more.toNat ∧
    UdpLayerSim.RowsGrown udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst rows rows' added ∧
    ∀ row ∈ added, UdpLayerSim.UnboundRow udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst config row
  entries : ∀ old, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries = ok old →
    ∃ new, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries' = ok new ∧
      new.val = old.val ++ List.replicate more.toNat sockets.UdpEntry.EMPTY

/-- A table of UDP sockets may grow, or refuse to, at any request. -/
def UdpGrowLawful {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop :=
  ∀ config rows entries, ∃ more rows' entries', udp.grow rows entries config = ok (more, rows', entries') ∧
    UdpGrown udp config rows entries more rows' entries'

/-- What the storage of the two tables keeps. `setAddresses` is the native list of
addresses UDP reads, written by the interface. -/
structure PublicStorageLaws {TM UM TE UE B G C O U P Rows Addr : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop where
  tcpLayer : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst
  tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
  /-- A TCP buffer is its octets. -/
  tcpBuffers : ∀ {a b : B} {octets : Slice U8},
    tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref a = ok octets →
    tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref b = ok octets → a = b
  udpLayer : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst
  udpEntries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst
  udpGrow : UdpGrowLawful udp
  setAddresses : ∀ prev (next : StackEffect.StorageSliceVec.UdpAddresses) addrs, udp.set_addresses prev next = ok addrs →
    UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs ⟨next.v4.to_slice, next.v6.to_slice, next.any_ip⟩

structure PublicProfile where
  /-- The memory of its IP: `memory::OwnedIp`. -/
  ip : IpMemory
  /-- The memory of the link: `memory::OwnedLink` for every `Net` of a program. -/
  link : LinkMemory
  (D TM UM TE UE B G C O U P Rows Addr : Type)
  driver : device.Device D
  tcp : sockets.TcpMemory TM TE B G C O
  udp : sockets.UdpMemory UM UE U P Rows Addr
  storage : PublicStorageLaws tcp udp

namespace PublicProfile

variable (p : PublicProfile)

/-- The interface, the device and the two socket tables. -/
abbrev State : Type := EgressState p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr

abbrev Sockets : Type := sockets.SocketSet p.TM p.UM p.TE p.B p.G p.C p.O p.UE p.U p.P p.Rows p.Addr
abbrev Iface : Type := ifaceOn! p.link p.ip
abbrev TcpTable : Type := sockets.tcp.TcpSockets p.TM p.TE p.B p.G p.C p.O
abbrev UdpTable : Type := sockets.udp.UdpSockets p.UM p.UE p.U p.P p.Rows p.Addr

end PublicProfile

namespace EgressState

variable {m : LinkMemory} {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState m im D TM UM TE UE B G C O U P Rows Addr

/-! What a call leaves. Each names the part the call returned; the rest is the
state before it. -/

abbrev withIface (s : State) (next : ifaceOn! m im) : State := { s with ifaceState := next }
abbrev withStack (s : State) (next : stackOn! m im) : State :=
  { s with ifaceState := { s.ifaceState with stack := next } }
abbrev withSockets (s : State) (next : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) : State :=
  { s with sockets := next }
abbrev withTcp (s : State) (next : sockets.tcp.TcpSockets TM TE B G C O) : State :=
  { s with sockets := { s.sockets with tcp := next } }
abbrev withUdp (s : State) (next : sockets.udp.UdpSockets UM UE U P Rows Addr) : State :=
  { s with sockets := { s.sockets with udp := next } }

end EgressState

end StackGlue.Poll
