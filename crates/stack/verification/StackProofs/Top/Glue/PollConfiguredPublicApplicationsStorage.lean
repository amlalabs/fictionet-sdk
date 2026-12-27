import StackProofs.Top.Glue.PollConfiguredPublicApplicationsCore

/-! # Types of the two standard storage forms

The arenas, layers, socket set and state for borrowed `&mut [T]` slices and for owned `Vec<T>`
buffers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section StandardStorageApplications

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-- Borrowed `&mut [T]` TCP arena bundle. -/
abbrev AppBorrowTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

/-- Borrowed `&mut [T]` TCP host state. -/
abbrev AppBorrowTcpHost :=
  fictionet_layer_tcp.Tcp Unit (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

/-- Borrowed `&mut [T]` UDP arena bundle. -/
abbrev AppBorrowUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` UDP layer state. -/
abbrev AppBorrowUdpState :=
  fictionet_layer_udp.Udp Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` socket set. -/
abbrev AppBorrowSockets :=
  sockets.SocketSet Unit Unit (Slice sockets.TcpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed) (Slice sockets.UdpEntry)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` egress state. -/
abbrev AppBorrowState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (Slice sockets.TcpEntry) (Slice sockets.UdpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Owned `Vec<T>` TCP arena bundle. -/
abbrev AppVecTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

/-- Owned `Vec<T>` TCP host state. -/
abbrev AppVecTcpHost :=
  fictionet_layer_tcp.Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

/-- Owned `Vec<T>` UDP arena bundle. -/
abbrev AppVecUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (alloc.vec.Vec fictionet_layer_udp.Meta)
    (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` UDP layer state. -/
abbrev AppVecUdpState :=
  fictionet_layer_udp.Udp Unit (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` socket set. -/
abbrev AppVecSockets :=
  sockets.SocketSet Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` egress state. -/
abbrev AppVecState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

end StandardStorageApplications

end StackGlue.Poll
