import Library
import FictionetLayerTcpCounted.conn_COLD_DEFERRED
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpWork.Keep.Shrinks

/-! # Refreshing the cold mask

`conn.Conn.refresh_cold_mask` sets the row's cold mask and nothing a plan
reads (`TcpLayerTier1.refresh_cold_mask_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_refresh_cold_mask {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.refresh_cold_mask i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq i1 i2 i3 i4 self
  rw [hm] at h
  obtain rfl := Library.ok_inj h
  exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem conn.Conn.refresh_cold_mask.keep {self out : conn.Conn B E} {c : Nat}
    (h : (conn.Conn.refresh_cold_mask i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_refresh_cold_mask ((conn.Conn.refresh_cold_mask.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
