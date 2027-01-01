import RfcFormTcpSettle.Events

/-! # The form of TCP's host calls with settlements, and its reading -/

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

/-- The form `calls l`, which may read the settlements of the log `l`, over logs with settlements and addressed report
pulls: which names they settled (`SettledBefore`) and what memory they gave (`placesAfter`). Inputs from below and
outputs down are those of `calls`. -/
def formWithSettle
    (calls : List TcpSettleEv →
      Rfc (CallsEv Msg) (CallsBelow Msg) HostForm.Up HostForm.Above HostForm.Down) :
    Rfc TcpSettleEv (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down :=
  let base := calls []
  { Allowed := fun l => (calls l).Allowed (project l) ∧ SettleFlushTimeOk l
    Finished := fun l => (calls l).Finished (project l) ∧ SettleFlushTimeOk l
    below := fun | .base e => base.below e | _ => []
    above := fun
      | .base e => (base.above e).map TcpSettleAbove.base
      | .settleNoop s sizes | .settleClean s sizes | .settleFlush s _ _ sizes => [.settle s sizes]
      | .settleWaits s sizes => [.settle s (some sizes)]
      | .pullReport _ => [.pullReport]
    up := fun
      | .base e => (base.up e).map TcpSettleUp.base
      | .settleNoop .. => [.settled false]
      | .settleClean .. | .settleFlush .. | .settleWaits .. => [.settled true]
      | .pullReport empty => empty.toList.map TcpSettleUp.emptyReport
    down := fun | .base e => base.down e | _ => []
    time := fun | .base e => base.time e | _ => none
    Due := fun l t => (calls l).Due (project l) t
    controlOnly := fun l b => (calls l).controlOnly (project l) b
    Defers := fun | .base e => base.Defers e | _ => False
    Waits := fun | .base d, .base e => base.Waits d e | _, _ => False }

/-- Extended `Reading` matching `tcpReading` identically on `below`, `waiting`,
`failed`, and `down`, while lifting `above` and `up` across `Sum`. -/
def tcpReadingWithSettle :
    Reading (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down
      (Took Bl Nr) (Told Ab TcpSettleAnswer Nr)
      (Asked fictionet_core.layer.NoUnit Ur TcpSettleCall) (Item Rd Rf) where
  below := tcpReading.below
  above := fun _ w =>
    match w with
    | .unit rq _ => nomatch rq | .request rq => nomatch rq
    | .call (.inl q) => .base (tcpReading.above [] (.call q))
    | .call (.inr (.inl (at_, sizes))) => .settle at_.val sizes
    | .call (.inr (.inr ())) => .pullReport
    | .refusal why => .base (tcpReading.above [] (.refusal why))
  up := fun t u =>
    match t, u with
    | .record r, .base u₀ => tcpReading.up (.record r) u₀
    | .answer (.inl a), .base u₀ => tcpReading.up (.answer a) u₀
    | .answer (.inr (.inl did)), .settled did' => did = did'
    | .answer (.inr (.inr (.Up record))), .base u₀ => tcpReading.up (.record record) u₀
    | .answer (.inr (.inr .Nothing)), .emptyReport taken => taken = false
    | .answer (.inr (.inr .Taken)), .emptyReport taken => taken = true
    | _, _ => False
  down := tcpReading.down
  waiting := tcpReading.waiting
  failed := tcpReading.failed

end TcpLayerTopJoin
