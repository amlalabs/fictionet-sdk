import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.ProbeTimeout
import TcpLayer.Effect.RowKept.Arrive.CloseRow
import TcpLayer.Effect.RowKept.Arrive.PassiveBackToListen

/-! # `output::Conn::probe_timeout` keeps its row (`RowKept`)

Read on a row that probes, through `probe_timeout_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.probe_timeout» {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat} {self r : conn.Conn B E} {now : U64} {ended : Bool}
    (h : output.Conn.probe_timeout iR iM eR eM self now = ok (ended, r))
    (probes : TcpEffect.probing self = true := by assumption) : RowKept eM seat r self := by
  obtain ⟨counted, count, rfl⟩ := (TcpEffect.probe_timeout_effect iR iM eR eM probes now ended r).mp h
  have kept : RowKept eM seat counted self := by
    cases count with
    | put_off => exact .same rfl rfl rfl
    | counts _ count => cases count <;> (kept_facts; kept_close)
  cases ended
  · exact kept.written rfl rfl rfl
  · exact kept

end TcpRowKept
