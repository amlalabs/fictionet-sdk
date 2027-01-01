import RfcFormTcpReading
import RfcFormTcpRowPlaces

/-! # TCP's log with the settlement of closed places and addressed report pulls

`net` gives a closed connection's place back with `Tcp::settle`, or with `Tcp::refit`, which also puts other
memory in the place, and asks for the reports TCP owes with a pull of its own. `TcpSettleEv` is a TCP log event
(`CallsEv`), one of these settlements, or such a pull; `project` is the log without them. -/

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
local notation "Rd" => fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading
local notation "Nr" => fictionet_interface_datagrams.SendRefusal

/-- An ordinary TCP host call, the settlement of a place, or an addressed report pull. A settlement that names a size
is `Tcp::refit` with memory of that size, one that names none is `Tcp::settle`. -/
abbrev TcpSettleCall :=
  Sum (fictionet_interface_streams.tcp.TcpHostCall × Slice U8) (Sum (Usize × Option RowPlaces) Unit)

/-- The ordinary answer, the settlement result, or the report that was pulled. -/
abbrev TcpSettleAnswer :=
  Sum (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) (Sum Bool (layer.Pulled Ab))

/-- TCP boundary events with settlement and addressed report calls. -/
abbrev LayerEvSettle :=
  Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf TcpSettleCall TcpSettleAnswer Nr

inductive TcpSettleAbove where
  | base (a : HostForm.Above)
  | settle (slot : Nat) (sizes : Option RowPlaces)
  | pullReport

inductive TcpSettleUp where
  | base (u : HostForm.Up)
  | settled (did : Bool)
  | emptyReport (taken : Bool)

/-- `sizes` is the size of the memory that came with the call. After a `settleClean`, a `settleFlush` or a `settleWaits`
the place has it. A peer sees it: the receive buffer is what the next connection of the place offers as its window, and
what its window scale is chosen from. -/
inductive TcpSettleEv where
  | base (e : CallsEv Msg)
  | settleNoop (slot : Nat) (sizes : Option RowPlaces)
  | settleClean (slot : Nat) (sizes : Option RowPlaces)
  | settleFlush (slot : Nat) (t : Nat) (nm : Nat) (sizes : Option RowPlaces)
  /-- The place got memory for its next connection while its last one, which the program released, waits in TIME-WAIT.
  That connection goes on. -/
  | settleWaits (slot : Nat) (sizes : RowPlaces)
  /-- The pull request and, when no record came up, its empty answer.
  The TCP report itself keeps its original event and timing. -/
  | pullReport (empty : Option Bool)

def TcpSettleEv.toBase : TcpSettleEv → List (CallsEv Msg)
  | .base e => [e]
  | .settleNoop .. | .settleClean .. | .settleWaits .. | .pullReport _ => []
  | .settleFlush _ t nm _ => [.flushAbort t nm]

def project (l : List TcpSettleEv) : List (CallsEv Msg) :=
  l.flatMap TcpSettleEv.toBase

/-- Timestamp invariant ensuring every `.settleFlush` carries a timestamp at or
below the latest base timestamp seen before it. -/
def SettleFlushTimeOkFrom (seen : Nat) : List TcpSettleEv → Prop
  | [] => True
  | .base e :: rest => SettleFlushTimeOkFrom (max ((CallsEv.time e).getD 0) seen) rest
  | .settleNoop .. :: rest | .settleClean .. :: rest | .settleWaits .. :: rest | .pullReport _ :: rest =>
    SettleFlushTimeOkFrom seen rest
  | .settleFlush _ t _ _ :: rest => t ≤ seen ∧ SettleFlushTimeOkFrom seen rest

def SettleFlushTimeOk (l : List TcpSettleEv) : Prop := SettleFlushTimeOkFrom 0 l

/-- The slot a settlement cleared. -/
def TcpSettleEv.cleared : TcpSettleEv → Option Nat
  | .settleClean slot _ | .settleFlush slot _ _ _ => some slot
  | _ => none

/-- Before entry `i` of the base log of `l`, a settlement cleared the row of
the record `nm`: its caller gave the name up, with what the row still held. -/
def SettledBefore (l : List TcpSettleEv) (i nm : Nat) : Prop :=
  ∃ before e after, l = before ++ e :: after ∧ e.cleared = some (nameRow nm) ∧
    (project before).length ≤ i ∧ nm ∈ HostForm.names (toHostLog (project before))

/-- The size of the memory the entry gave the place `slot`, if it gave it any. -/
def TcpSettleEv.fitted (slot : Nat) : TcpSettleEv → Option RowPlaces
  | .settleClean at_ sizes | .settleFlush at_ _ _ sizes => if at_ = slot then sizes else none
  | .settleWaits at_ sizes => if at_ = slot then some sizes else none
  | _ => none

/-- The size of the memory of the connection `nm` after the log `l`: what the last settlement before the connection's
first event gave its place, or what the place started with (`places`). -/
def placesAfter (places : Nat → RowPlaces) (l : List TcpSettleEv) (nm : Nat) : RowPlaces :=
  let before := l.takeWhile fun e => nm ∉ HostForm.names (toHostLog e.toBase)
  ((before.filterMap (TcpSettleEv.fitted (nameRow nm))).getLast?).getD (places nm)

/-- What the host is configured with after the log `l`. -/
def _root_.TcpProtoSpec.HostCalls.TcpHostConfig.after (config : TcpHostConfig) (l : List TcpSettleEv) :
    TcpHostConfig :=
  { config with places := placesAfter config.places l }

end TcpLayerTopJoin
