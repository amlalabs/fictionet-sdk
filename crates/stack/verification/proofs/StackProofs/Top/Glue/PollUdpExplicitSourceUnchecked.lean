import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative
import StackProofs.Top.Glue.UdpOptionsFit

/-! # A UDP datagram from a source its caller named

`ExplicitUdpOccurrence` is the datagram as the caller sent it. `ExplicitUdpEntry` is its entry in the send queue. -/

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
  /-- `options` octets of IP options, and its data behind them. -/
  payload : List U8
  options : fictionet_interface_datagrams.Leading
  nonzero : (toAddress source).zero = false
  sameFamily : same_family source remote = ok true
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16
  fit : UdpOptionsFit remote options payload.length

/-- The queued entry `m` is `occ` with source check `sc`. -/
structure ExplicitUdpEntry (occ : ExplicitUdpOccurrence) (sc : SourceCheck)
    (pay : List U8) (m : Meta) : Prop where
  localEq : m.local = occ.source
  remoteEq : m.remote = occ.remote
  portEq : m.port = occ.dstPort
  entryEq : m.entry = .Outbound occ.srcPort sc 0#u8 occ.hop occ.df occ.options
  octetsEq : octetsOf pay m = occ.payload
  lenEq : m.len.val = occ.payload.length
  /-- It is no longer than the Length fields can say. -/
  allowed : LengthAllowed m.remote m.len

end StackGlue.Poll
