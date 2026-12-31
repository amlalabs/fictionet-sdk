import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.ResetSettings

/-! # `user::Conn::reset_settings` keeps the send buffer's storage and what makes the row plain

It writes the type of service octet and leaves the mark, so it does not keep its row (`RowKept`). An OPEN calls it, on a
row that is not put off. Read through `reset_settings_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.reset_settings»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.reset_settings coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  kept_read _root_.TcpEffect.reset_settings_eq

/-- It leaves the scoreboard. -/
theorem reset_settings_sacked {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row next : conn.Conn B E}
    (h : user.Conn.reset_settings iR iM eR eM row = ok next) : next.sacked = row.sacked := by
  rw [_root_.TcpEffect.reset_settings_eq] at h
  exact Library.ok_inj h ▸ rfl

/-- It turns ECN off, and names no hop limit. -/
theorem reset_settings_plain {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row next : conn.Conn B E}
    (h : user.Conn.reset_settings iR iM eR eM row = ok next) : PlainKept next row := by
  rw [_root_.TcpEffect.reset_settings_eq] at h
  obtain rfl := Library.ok_inj h
  unfold _root_.TcpEffect.settingsReset conn.Settings.DEFAULT conn.EcnState.OFF
  exact fun plain => ⟨rfl, rfl, plain.agreed, nofun, rfl, plain.reset⟩

end TcpRowKept
