import Library
import FictionetLayerTcpCounted.conn_Conn_clear_limited_transmit
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpWork.Keep.Shrinks

/-! # Clearing limited transmit

`conn.Conn.clear_limited_transmit` clears the limited-transmit marks and
nothing a plan reads (`conn.Conn.clear_limited_transmit_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_clear_limited_transmit {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.clear_limited_transmit i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [_root_.fictionet_layer_tcp.conn.Conn.clear_limited_transmit_eq] at h
  simp only [Std.lift, bind_ok] at h
  split at h
  · obtain rfl := Library.ok_inj h
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
  · obtain rfl := Library.ok_inj h
    exact Shrinks.refl _

theorem conn.Conn.clear_limited_transmit.keep {self out : conn.Conn B E} {c : Nat}
    (h : (conn.Conn.clear_limited_transmit i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_clear_limited_transmit
    ((conn.Conn.clear_limited_transmit.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
