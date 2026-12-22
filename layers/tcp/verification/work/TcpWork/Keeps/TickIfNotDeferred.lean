import Library
import FictionetLayerTcpCounted.tick_if_not_deferred
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpWork.Keeps.OutputConnTick
import FictionetLayerTcpCounted.Tcp_offer
import FictionetLayerTcpCounted.Tcp_offer_after_tick

/-! # What `tick_if_not_deferred` keeps of the row

It leaves a deferred row as it is and ticks any other
(`TcpEffect.tick_if_not_deferred_eq`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_tick_if_not_deferred {row : conn.Conn B E} {now : Std.U64}
    {p : (Bool × Bool) × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.tick_if_not_deferred i1 i2 i3 i4 row now = ok p) :
    Shrinks row p.2 := by
  rw [TcpEffect.tick_if_not_deferred_eq] at h
  simp only [Std.lift, bind_ok] at h
  split at h
  · obtain rfl := Library.ok_inj h
    exact Shrinks.refl _
  · obtain ⟨_, ht, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    exact shrinks_tick ht

theorem tick_if_not_deferred.keeps {row : conn.Conn B E} {now : Std.U64}
    {p : (Bool × Bool) × conn.Conn B E} {c : Nat}
    (h : (tick_if_not_deferred i1 i2 i3 i4 row now).run = ok (p, c)) : Shrinks row p.2 :=
  shrinks_tick_if_not_deferred ((tick_if_not_deferred.erase i1 i2 i3 i4 row now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
