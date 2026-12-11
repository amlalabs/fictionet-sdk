import FictionetLayerTcpCounted.seat_syn_iss
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.Tcp.SeatSynIss
import TcpWork.Keep.Shrinks

/-! # Seating the ISS

`user.Conn.seat_iss` puts SND.UNA and SND.MAX at the ISS, so no octet is
outstanding after it, and keeps the tables (`TcpEffect.seat_iss_effect`);
so does `seat_syn_iss` (`TcpEffect.seat_syn_iss_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_seat_iss {self out : conn.Conn B E} {iss : Std.U32}
    (h : _root_.fictionet_layer_tcp.user.Conn.seat_iss i1 i2 i3 i4 self iss = ok out) :
    Shrinks self out := by
  cases (TcpEffect.seat_iss_effect i1 i2 i3 i4 self iss out).mp h <;>
    exact Shrinks.of_seated (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) rfl

theorem shrinks_seat_syn_iss {row out : conn.Conn B E} {key : Array Std.U8 32#usize}
    {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.seat_syn_iss i1 i2 i3 i4 row key now = ok out) :
    Shrinks row out := by
  rw [TcpEffect.seat_syn_iss_eq] at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hs, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  exact (shrinks_seat_iss hs).trans (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)

theorem user.Conn.seat_iss.keep {self out : conn.Conn B E} {iss : Std.U32} {c : Nat}
    (h : (user.Conn.seat_iss i1 i2 i3 i4 self iss).run = ok (out, c)) : Shrinks self out :=
  shrinks_seat_iss ((user.Conn.seat_iss.erase i1 i2 i3 i4 self iss out).mpr ⟨c, h⟩)

theorem seat_syn_iss.keep {row out : conn.Conn B E} {key : Array Std.U8 32#usize} {now : Std.U64}
    {c : Nat} (h : (seat_syn_iss i1 i2 i3 i4 row key now).run = ok (out, c)) :
    Shrinks row out :=
  shrinks_seat_syn_iss ((seat_syn_iss.erase i1 i2 i3 i4 row key now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
