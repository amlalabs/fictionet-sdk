import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! # A public UDP send from a source the caller names, on a row bound to every address

`Socket::source_of` answers `SourceCheck::Unchecked` for a nonzero local address
on a row bound to every address, whether or not the host holds that address.
So `UdpSockets.send_slice` queues the datagram unchecked, and `RetainedSendOf`
does not describe the entry. This file names the entry on its own:
- `ExplicitUdpOccurrence` is the datagram as the caller sent it;
- `ExplicitUdpAt` places it in its row's send queue, between the entries before
  and after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- A datagram queued from a nonzero local address its caller named. -/
structure ExplicitUdpOccurrence where
  slot : Usize
  source : addresses.Address
  remote : addresses.Address
  srcPort : U16
  dstPort : U16
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  payload : List U8
  nonzero : (toAddress source).zero = false
  sameFamily : same_family source remote = ok true
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16

/-- The queued entry `m` is `occ` with source check `sc`. -/
structure ExplicitUdpEntry (occ : ExplicitUdpOccurrence) (sc : SourceCheck)
    (pay : List U8) (m : Meta) : Prop where
  localEq : m.local = occ.source
  remoteEq : m.remote = occ.remote
  portEq : m.port = occ.dstPort
  entryEq : m.entry = .Outbound occ.srcPort sc 0#u8 occ.hop occ.df
  octetsEq : octetsOf pay m = occ.payload
  lenEq : m.len.val = occ.payload.length

section ExplicitUdpSend

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The row `occ.slot` of `s` is `sock`, and its send queue holds `before`, then
`occ`'s entry `m`, then `after`, oldest first. -/
structure ExplicitUdpAt (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (sock : Socket U P)
    (before : List Meta) (m : Meta) (after : List Meta) (met : Slice Meta) (pay : Slice U8) :
    Prop where
  rowAt : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows occ.slot = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (before ++ [m] ++ after) met pay
  entry : ExplicitUdpEntry occ sc pay.val m

end ExplicitUdpSend

end StackGlue.Poll
