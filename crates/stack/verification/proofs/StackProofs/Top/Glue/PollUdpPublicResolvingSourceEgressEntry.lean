import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import UdpLayer.Top.NamedSource
import UdpLayer.Top.PreparedHead

/-! # The SEND of a queued entry outside the ordinary run

`PublicSourceEntry.Asked` says what native `prepare` asks IP for such an entry. A
wildcard goes from the source the host has in its family, a named one from the
source its caller gave. Every other field is the caller's, the DF mode included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicSourceEntry.remote (e : PublicSourceEntry) : addresses.Address := e.occ.remote

def PublicSourceEntry.srcPort (e : PublicSourceEntry) : U16 := e.occ.srcPort

def PublicSourceEntry.dstPort (e : PublicSourceEntry) : U16 := e.occ.dstPort

def PublicSourceEntry.hop (e : PublicSourceEntry) : Option U8 := e.occ.hop

def PublicSourceEntry.df (e : PublicSourceEntry) : fictionet_interface_datagrams.DfMode := e.occ.df

def PublicSourceEntry.payload (e : PublicSourceEntry) : List U8 := e.occ.payload

def PublicSourceEntry.options (e : PublicSourceEntry) : fictionet_interface_datagrams.Leading := e.occ.options

def PublicSourceEntry.optionOctets (e : PublicSourceEntry) : Udp.Bytes := octs (e.payload.take e.options.len.val)

def PublicSourceEntry.datagram (e : PublicSourceEntry) : Udp.Datagram :=
  ⟨e.srcPort.val, e.dstPort.val, octs (e.payload.drop e.options.len.val)⟩

/-- `prepare` gave the SEND of the entry to IP, from `source`. -/
def PublicSourceEntry.selectEvent (e : PublicSourceEntry) (source : addresses.Address) : PublicSourceEvent :=
  match e.occ with
  | .wildcard occ => .wildcard (.prepareSelectSource occ source)
  | .named occ => .named (.select occ)
  | .bootstrap occ => .bootstrap (.select occ)

/-- `emit` wrote `wire` and the entry left. -/
def PublicSourceEntry.emitEvent (e : PublicSourceEntry) (source : addresses.Address) (wire : List U8) :
    PublicSourceEvent :=
  match e.occ with
  | .wildcard occ => .wildcard (.emitReachedSource occ source wire)
  | .named occ => .named (.emit occ wire)
  | .bootstrap occ => .bootstrap (.emit occ wire)

/-- IP or Link refused the SEND. The entry left and its report is owed, not
handed up. -/
def PublicSourceEntry.unsentEvent (e : PublicSourceEntry) (why : fictionet_interface_datagrams.SendRefusal) :
    PublicSourceEvent :=
  match e.occ with
  | .wildcard occ => .wildcard (.unsentRefusal occ why)
  | .named occ => .named (.unsent occ why)
  | .bootstrap occ => .bootstrap (.unsent occ why)

/-- What the host reports of that refusal: UDP says it of the datagram without its options. -/
def PublicSourceEntry.owes (e : PublicSourceEntry) (why : fictionet_interface_datagrams.SendRefusal) :
    fictionet_interface_datagrams.SendRefusal :=
  UdpLayerSim.behindOptions (UScalar.cast .Usize e.options.len) why

/-- `pull` dropped the entry and answered `why`: that is its one report. -/
def PublicSourceEntry.refuseEvent (e : PublicSourceEntry) (why : fictionet_interface_datagrams_with_ports.SendRefusal) :
    PublicSourceEvent :=
  match e.occ with
  | .wildcard occ => .refuseWildcard occ e.pos why
  | .named occ => .named (.refuse occ why)
  | .bootstrap occ => .bootstrap (.refuse occ why)

section Asked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The source native code sends the entry from at `u`. -/
def PublicSourceEntry.sendSource (e : PublicSourceEntry) (u : UdpState) : addresses.Address :=
  match e.occ with
  | .wildcard occ => coldWildcardResolvedAddr occ.family u.source4 u.source6
  | .named occ => occ.source
  | .bootstrap _ => bootstrapUdpZero

/-- Whether the check of the entry says that the host has its source. From 0.0.0.0 the
permission allows it. -/
def PublicSourceEntry.fromHost : PublicSourceEntry → Prop
  | .wildcard _ | .named _ => True
  | .bootstrap _ => False

/-- `unit` is the SEND of the entry at `u`, whose host is `c`. -/
structure PublicSourceEntry.Asked (e : PublicSourceEntry) (c : Cfg) (u : UdpState)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) : Prop where
  len : unit.len.val = 8 + e.payload.length
  source : unit.requested.source = e.sendSource u
  /-- The host has that source now, when the check of the entry says so. -/
  held : e.fromHost → toAddress (e.sendSource u) ∈ hostAddressesOf c
  destination : unit.requested.destination = e.remote
  protocol : unit.requested.protocol = PROTOCOL
  tos : unit.requested.tos = 0#u8
  hop : unit.requested.hop_limit = e.hop
  df : unit.requested.df_mode = e.df
  options : unit.requested.options = e.options
  initializing : unit.requested.initializing = e.occ.initializing

end Asked

end StackGlue.Poll
