import RfcFormTcpReading

/-! # TCP's log with the settlement of closed places and addressed report pulls

`net` gives a closed connection's place back with `Tcp::settle` and asks for the reports TCP owes
with a pull of its own. `TcpSettleEv` is a TCP log event (`CallsEv`), one of these settlements, or
such a pull; `project` is the log without them. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage
local notation "Bl" => fictionet_interface_datagrams.Up
  (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))
local notation "Ab" => fictionet_interface_streams.Notice
  fictionet_interface_streams.tcp.TcpRowReport fictionet_interface_streams.tcp.TcpError
local notation "Rf" => fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8))
local notation "Ur" => fictionet_interface_streams.tcp.TcpError
local notation "Rd" => fictionet_interface_datagrams.IpSend U32 Unit
local notation "Nr" => fictionet_interface_datagrams.SendRefusal

/-- An ordinary TCP host call, a closed-row settlement, or an addressed report pull. -/
abbrev TcpSettleCall :=
  Sum (fictionet_interface_streams.tcp.TcpHostCall × Slice U8) (Sum Usize Unit)

/-- The ordinary answer, the settlement result, or the report that was pulled. -/
abbrev TcpSettleAnswer :=
  Sum (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) (Sum Bool (layer.Pulled Ab))

/-- TCP boundary events with settlement and addressed report calls. -/
abbrev LayerEvSettle :=
  Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf TcpSettleCall TcpSettleAnswer Nr

inductive TcpSettleAbove where
  | base (a : HostForm.Above)
  | settle (slot : Nat)
  | pullReport

inductive TcpSettleUp where
  | base (u : HostForm.Up)
  | settled (did : Bool)
  | emptyReport (taken : Bool)

inductive TcpSettleEv where
  | base (e : CallsEv Msg)
  | settleNoop (slot : Nat)
  | settleClean (slot : Nat)
  | settleFlush (slot : Nat) (t : Nat) (nm : Nat)
  /-- The pull request and, when no record came up, its empty answer.
  The TCP report itself keeps its original event and timing. -/
  | pullReport (empty : Option Bool)

def TcpSettleEv.toBase : TcpSettleEv → List (CallsEv Msg)
  | .base e => [e]
  | .settleNoop _ | .settleClean _ | .pullReport _ => []
  | .settleFlush _ t nm => [.flushAbort t nm]

def project (l : List TcpSettleEv) : List (CallsEv Msg) :=
  l.flatMap TcpSettleEv.toBase

/-- Timestamp invariant ensuring every `.settleFlush` carries a timestamp at or
below the latest base timestamp seen before it. -/
def SettleFlushTimeOkFrom (seen : Nat) : List TcpSettleEv → Prop
  | [] => True
  | .base e :: rest => SettleFlushTimeOkFrom (max ((CallsEv.time e).getD 0) seen) rest
  | .settleNoop _ :: rest | .settleClean _ :: rest | .pullReport _ :: rest => SettleFlushTimeOkFrom seen rest
  | .settleFlush _ t _ :: rest => t ≤ seen ∧ SettleFlushTimeOkFrom seen rest

def SettleFlushTimeOk (l : List TcpSettleEv) : Prop := SettleFlushTimeOkFrom 0 l

/-- The slot a settlement cleared. -/
def TcpSettleEv.cleared : TcpSettleEv → Option Nat
  | .settleClean slot | .settleFlush slot _ _ => some slot
  | _ => none

/-- Before entry `i` of the base log of `l`, a settlement cleared the row of
the record `nm`: its caller gave the name up, with what the row still held. -/
def SettledBefore (l : List TcpSettleEv) (i nm : Nat) : Prop :=
  ∃ before e after, l = before ++ e :: after ∧ e.cleared = some (nameRow nm) ∧
    (project before).length ≤ i ∧ nm ∈ HostForm.names (toHostLog (project before))

end TcpLayerTopJoin
