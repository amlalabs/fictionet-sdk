import TcpLayer.Inv.PathRetry.RowRetry

/-! # The path retry across a step that keeps the send record

The timer steps that send nothing (a calm tick, an ECN hold release, a
deferred segment) keep the flight table, the whole send record, the agreed
options and the state. `RowRetry` reads only those, so:

* `RowRetry.of_send`: against the same record;
* `RowRetry.of_send_silent`: while the last log grows by entries outside the
  protocol log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {Bf Rn : Type}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR eM}

/-- The frame of `RowRetry` for a step that keeps the flight table, the send
record, the agreed options and the state, against the same record. -/
theorem RowRetry.of_send {row row' : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (retry : RowRetry lwE row L) (tracked : row'.flight = row.flight)
    (send : row'.send = row.send) (agreed : row'.agreed = row.agreed)
    (state : row'.state = row.state) : RowRetry lwE row' L :=
  retry.of_kept tracked (congrArg (·.una) send) (congrArg (·.max) send)
    (congrArg (·.fin) send) (congrArg (·.send_mss) agreed)
    (fun four => by rwa [state] at four)

/-- The frame of `RowRetry` for a step that keeps the flight table, the send
record, the agreed options and the state, while the last log grows by
entries outside the protocol log. -/
theorem RowRetry.of_send_silent {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc])) (tracked : row'.flight = row.flight)
    (send : row'.send = row.send) (agreed : row'.agreed = row.agreed)
    (state : row'.state = row.state)
    (agreedInc : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE row' (init ++ [inc']) :=
  retry.of_silent tracked (congrArg (·.una) send) (congrArg (·.max) send)
    (congrArg (·.fin) send) (congrArg (·.send_mss) agreed)
    (fun four => by rwa [state] at four) agreedInc log silent

end TcpLayerPathRetry
