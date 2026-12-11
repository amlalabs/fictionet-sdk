import FictionetLayerTcpCounted.arrive_Conn_listen_again
import TcpLayer.Effect.Arrive.ListenAgain
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpWork.Keep.Shrinks

/-! # Back to LISTEN

`arrive.Conn.listen_again` empties the row's queues and flight and puts it
in LISTEN (`TcpEffect.listen_again_eq`); `passive_back_to_listen` then
reports what it abandoned (`passive_back_to_listen_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_listen_again {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.listen_again i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rw [TcpEffect.listen_again_eq] at h
  obtain rfl := Library.ok_inj h
  exact Shrinks.of_listen (Nat.le_refl _) (by simp) (by simp) rfl

theorem shrinks_passive_back_to_listen {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.passive_back_to_listen i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  obtain ⟨hl⟩ :=
    (TcpLayerPassiveBackToListen.passive_back_to_listen_effect i1 i2 i3 i4 self out).mp h
  rw [TcpLayerPassiveBackToListen.abandon_eq_with_reports]
  exact (shrinks_listen_again hl).trans (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)

theorem arrive.Conn.listen_again.keep {self out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.listen_again i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out :=
  shrinks_listen_again ((arrive.Conn.listen_again.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

theorem arrive.Conn.passive_back_to_listen.keep {self out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.passive_back_to_listen i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_passive_back_to_listen
    ((arrive.Conn.passive_back_to_listen.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
