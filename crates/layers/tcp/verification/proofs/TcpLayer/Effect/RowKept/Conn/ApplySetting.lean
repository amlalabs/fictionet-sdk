import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.ApplySetting
import TcpLayer.Effect.RowKept.Alive.SetFinTimeout
import TcpLayer.Effect.RowKept.Alive.SetKeepAlive
import TcpLayer.Effect.RowKept.Alive.SetKeepAliveIntvl
import TcpLayer.Effect.RowKept.Alive.SetKeepAliveProbes
import TcpLayer.Effect.RowKept.Alive.SetUserTimeout
import TcpLayer.Effect.RowKept.Conn.SetChallengeAckInterval
import TcpLayer.Effect.RowKept.Conn.SetChallengeAckLimit
import TcpLayer.Effect.RowKept.Conn.SetCongestionControl
import TcpLayer.Effect.RowKept.Conn.SetEcn
import TcpLayer.Effect.RowKept.Conn.SetHopLimit
import TcpLayer.Effect.RowKept.Conn.SetR2
import TcpLayer.Effect.RowKept.Conn.SetReports
import TcpLayer.Effect.RowKept.Conn.SetTimestamps
import TcpLayer.Effect.RowKept.Conn.SetTos
import TcpLayer.Effect.RowKept.User.SetNagle

/-! # `conn::Conn::apply_setting` keeps its row (`RowKept`), unless it offers ECN

Read through `conn.Conn.apply_setting_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.conn.Conn.apply_setting»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.apply_setting coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self setting = ok r)
    (noEcn : setting ≠ .Ecn true := by assumption) : RowKept coreconvertAsMutESliceRunInst seat r self := by
  cases setting with
  | Ecn on =>
    cases on with
    | true => exact absurd rfl noEcn
    | false => rw [_root_.fictionet_layer_tcp.conn.Conn.apply_setting_eq] at h; exact «fictionet_layer_tcp.conn.Conn.set_ecn» h
  | _ => kept_read _root_.fictionet_layer_tcp.conn.Conn.apply_setting_effect

/-- Every setting keeps the send buffer's storage and the scoreboard's places. -/
theorem apply_setting_sizes {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self r : conn.Conn B E} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (h : conn.Conn.apply_setting iR iM eR eM self setting = ok r) :
    r.send_buffer.storage = self.send_buffer.storage ∧
      TcpEffect.runsPlaces eM r.sacked.rows = TcpEffect.runsPlaces eM self.sacked.rows := by
  by_cases ecn : setting = .Ecn true
  · subst ecn
    rw [conn.Conn.apply_setting_eq] at h
    exact set_ecn_sizes h
  · have kept := «fictionet_layer_tcp.conn.Conn.apply_setting» (seat := default) h ecn
    exact ⟨kept.storage, kept.runs⟩

end TcpRowKept
