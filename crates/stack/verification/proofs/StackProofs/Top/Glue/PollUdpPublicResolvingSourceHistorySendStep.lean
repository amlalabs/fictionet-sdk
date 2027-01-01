import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! # Which accepted send a queued entry stands for -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The log's record of the send native code read as `row`, `entry`, `loc`, `sc`: `count` octets of options and
the data behind them. -/
def publicUdpSendOf {U P : Type} (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry)
    (to_ : sockets.udp.UdpTo) (octets : List U8) (count : fictionet_interface_datagrams.Leading)
    (loc : addresses.Address) (sc : SourceCheck) (fit : UdpOptionsFit to_.remote.address count octets.length) :
    PublicUdpSend :=
  ⟨slot, to_, row.port, octets, count, entry.hop_limit, entry.df_mode, loc, sc, fit⟩

/-- The wildcard `occ` is this send. -/
structure ColdWildcardOccurrence.Sends (occ : ColdWildcardOccurrence) (s : PublicUdpSend) : Prop where
  slot : occ.slot = s.slot
  source : coldWildcardZeroAddr occ.family = s.source
  remote : occ.remote = s.to_.remote.address
  srcPort : occ.srcPort = s.srcPort
  dstPort : occ.dstPort = s.to_.remote.port
  hop : occ.hop = s.hop
  df : occ.df = s.df
  payload : occ.payload = s.payload
  options : occ.options = s.count
  /-- It was not accepted under the permission to send from 0.0.0.0. -/
  check : s.check ≠ .Unspecified

/-- The datagram `occ` from a named source is this send. -/
structure ExplicitUdpOccurrence.Sends (occ : ExplicitUdpOccurrence) (s : PublicUdpSend) : Prop where
  slot : occ.slot = s.slot
  source : occ.source = s.source
  remote : occ.remote = s.to_.remote.address
  srcPort : occ.srcPort = s.srcPort
  dstPort : occ.dstPort = s.to_.remote.port
  hop : occ.hop = s.hop
  df : occ.df = s.df
  payload : occ.payload = s.payload
  options : occ.options = s.count
  /-- It was not accepted under the permission to send from 0.0.0.0. -/
  check : s.check ≠ .Unspecified

end StackGlue.Poll
