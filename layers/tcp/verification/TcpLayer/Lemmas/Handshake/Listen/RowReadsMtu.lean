import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.TimeWaitHandoff

/-! # A LISTEN row's arrival at the device MTU

`listener_row_reads_with_mtu`: on a LISTEN row with no timer due whose clock
is at most `clock`, `arrive_row_with_mtu … clock mtu` is `listen_with_mtu` on
the row at `clock` (at MTU 0, `listen`, which is `listen_with_mtu` at 0).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

theorem listener_row_reads_with_mtu {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network) (ce : Bool)
    (clock : U64) (mtu : U32) (ends : conn.Ends)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (listens : row.incarnation.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val) :
    arrive_row_with_mtu bR bM eR eM row key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg)
      clock mtu =
      TcpEffect.thenWaits (listen_with_mtu bR bM eR eM { row with now := clock } key decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg ends clock mtu) := by
  simp only [TcpEffect.arrive_row_with_mtu_eq]
  have bump : (if clock > row.now then (ok clock : Result U64) else ok row.now) = ok clock := by
    split
    · rfl
    · congr 1
      exact UScalar.eq_of_val_eq (Nat.le_antisymm rowClock (Nat.le_of_not_gt ‹_›))
  have wake : seq.reached row.incarnation.timers.wake clock = ok false := by
    rw [wakeFar]; exact TcpLayerTier1.reached_far _
  rw [bump, bind_ok, wake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, listens, readEnds]
  split
  · next zero => subst zero; rfl
  · rfl

end TcpLayerListenMtu
