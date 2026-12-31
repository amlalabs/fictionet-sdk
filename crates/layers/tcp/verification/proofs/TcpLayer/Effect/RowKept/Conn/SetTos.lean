import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.Conn.ResetTos
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `conn::Conn::set_tos` keeps its row (`RowKept`)

The type of service octet changes, and with it maybe the next hop. So the row answered is not put off. Read through
`conn.Conn.set_tos_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- `unblocked` takes the mark off. -/
private theorem cleared_unmarked {B E : Type} {row : conn.Conn B E} : ¬ Marked (TcpEffect.clearDeferredRow row) := by
  unfold TcpEffect.clearDeferredRow
  split
  · exact fun marked => marked (TcpEffect.cold_clear _)
  · next free => exact fun marked => free (bne_iff_ne.mpr fun none_ => marked (by simpa using congrArg (·.val) none_))

private theorem listener_plain {B E : Type} {row : conn.Conn B E} {tos : U8} (was : PlainRow row) :
    (TcpEffect.listenerTos row tos).val % 4 = 0 := by
  unfold TcpEffect.listenerTos
  split <;> first | exact TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_mod4 tos | exact was.listener

theorem «fictionet_layer_tcp.conn.Conn.set_tos»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {tos : Std.U8}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self tos = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  rw [_root_.fictionet_layer_tcp.conn.Conn.set_tos_eq] at h
  obtain ⟨refreshed, refresh, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  have kept := «fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := seat) refresh
  obtain ⟨_, _, frame⟩ := TcpEffect.clearDeferredRow_frame refreshed
  exact ⟨frame ▸ kept.storage, fun marked => (cleared_unmarked marked).elim,
    .trans (.same (by rw [frame]; rfl)) (kept.plain.trans fun was => { was with listener := listener_plain was }),
    by rw [frame]; exact kept.runs,
    .trans (.same (by rw [frame]; rfl) (by rw [frame]; exact id) (by rw [frame]; exact id) (by rw [frame]; exact id)
      (by rw [frame]; exact fun _ => .inr le_rfl) (by rw [frame]; exact fun _ => .same)) (kept.number.trans (.same rfl))⟩

end TcpRowKept
