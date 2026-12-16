import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSend

/-! # The SEND of a queued entry outside the ordinary run

`PublicSourceEntry.Asked` says what native `prepare` asks IP for such an entry. A
wildcard goes from the source the host has in its family, a named one from the
source its caller gave. Every other field is the caller's, the DF mode included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicSourceEntry.remote : PublicSourceEntry → addresses.Address
  | .wildcard t => t.occ.remote
  | .named t => t.occ.remote

def PublicSourceEntry.srcPort : PublicSourceEntry → U16
  | .wildcard t => t.occ.srcPort
  | .named t => t.occ.srcPort

def PublicSourceEntry.dstPort : PublicSourceEntry → U16
  | .wildcard t => t.occ.dstPort
  | .named t => t.occ.dstPort

def PublicSourceEntry.hop : PublicSourceEntry → Option U8
  | .wildcard t => t.occ.hop
  | .named t => t.occ.hop

def PublicSourceEntry.df : PublicSourceEntry → fictionet_interface_datagrams.DfMode
  | .wildcard t => t.occ.df
  | .named t => t.occ.df

def PublicSourceEntry.payload : PublicSourceEntry → List U8
  | .wildcard t => t.occ.payload
  | .named t => t.occ.payload

def PublicSourceEntry.datagram (e : PublicSourceEntry) : Udp.Datagram :=
  ⟨e.srcPort.val, e.dstPort.val, octs e.payload⟩

/-- `prepare` gave the SEND of the entry to IP, from `source`. -/
def PublicSourceEntry.selectEvent (e : PublicSourceEntry) (source : addresses.Address) : PublicSourceEvent :=
  match e with
  | .wildcard t => .wildcard (.prepareSelectSource t.occ source)
  | .named t => .named (.select t.occ)

/-- `emit` wrote `wire` and the entry left. -/
def PublicSourceEntry.emitEvent (e : PublicSourceEntry) (source : addresses.Address) (wire : List U8) :
    PublicSourceEvent :=
  match e with
  | .wildcard t => .wildcard (.emitReachedSource t.occ source wire)
  | .named t => .named (.emit t.occ wire)

/-- IP or Link refused the SEND. The entry left and its report is owed, not
handed up. -/
def PublicSourceEntry.unsentEvent (e : PublicSourceEntry) (why : fictionet_interface_datagrams.SendRefusal) :
    PublicSourceEvent :=
  match e with
  | .wildcard t => .wildcard (.unsentRefusal t.occ why)
  | .named t => .named (.unsent t.occ why)

section Asked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The source native code sends the entry from at `u`. -/
def PublicSourceEntry.sendSource (e : PublicSourceEntry) (u : UdpState) : addresses.Address :=
  match e with
  | .wildcard t => coldWildcardSource t.occ u
  | .named t => t.occ.source

/-- `unit` is the SEND of the entry at `u`, whose host is `c`. -/
structure PublicSourceEntry.Asked (e : PublicSourceEntry) (c : Cfg) (u : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  len : unit.len.val = 8 + e.payload.length
  source : unit.requested.source = e.sendSource u
  /-- The host has that source now. -/
  held : toAddress (e.sendSource u) ∈ hostAddressesOf c
  destination : unit.requested.destination = e.remote
  protocol : unit.requested.protocol = PROTOCOL
  tos : unit.requested.tos = 0#u8
  hop : unit.requested.hop_limit = e.hop
  df : unit.requested.df_mode = e.df
  initializing : unit.requested.initializing = false

end Asked

end StackGlue.Poll
