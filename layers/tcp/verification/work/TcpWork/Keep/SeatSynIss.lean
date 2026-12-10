import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Keep.Shrinks

/-! # Seating the ISS

`user.Conn.seat_iss` puts SND.UNA and SND.MAX at the ISS, so no octet is
outstanding after it, and keeps the tables; so does `seat_syn_iss`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem user.Conn.seat_iss.keep {self out : conn.Conn B E} {iss : Std.U32} {c : Nat}
    (h : (user.Conn.seat_iss i1 i2 i3 i4 self iss).run = ok (out, c)) : Shrinks self out := by
  unfold user.Conn.seat_iss at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals
    unfold Shrinks openSpan
    try dsimp only
    rw [spanOf_same]
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.zero_le _⟩

theorem seat_syn_iss.keep {row out : conn.Conn B E} {key : Array Std.U8 32#usize} {now : Std.U64}
    {c : Nat} (h : (seat_syn_iss i1 i2 i3 i4 row key now).run = ok (out, c)) :
    Shrinks row out := by
  unfold seat_syn_iss at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted
