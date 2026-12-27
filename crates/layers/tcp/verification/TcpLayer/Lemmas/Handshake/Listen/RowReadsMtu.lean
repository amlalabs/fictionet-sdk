import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Seq.Reached

/-! # An arrival on a LISTEN row

On a LISTEN row with no timer due whose clock is at most `clock`, an arrival answers as `listen` does on the row at
`clock`, when the row that `listen` leaves has nothing to send: then nothing starts to wait.
`listener_row_reads_with_mtu` says so at the device MTU, `listener_row_reads` at none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
  (row : conn.Conn B E) (key : Array U8 32#usize) {micros : U64} (decoded : fictionet_proto_tcp.segment.Decoded)
  (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network) (ce : Bool)
  (clock : U64)

theorem listener_row_reads_with_mtu (mtu : U32) (ends : conn.Ends)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (listens : row.incarnation.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val)
    {reply : arrive.Reply} {next : conn.Conn B E}
    (still : next.send_buffer.len = 0#usize ∧ next.incarnation.send.fin = .None)
    (listened : listen_with_mtu bR bM eR eM { row with now := clock } key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock mtu = ok (reply, next)) :
    arrive_row_with_mtu bR bM eR eM row key micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg)
      clock mtu = ok (reply, next) := by
  have bump : (if clock > row.now then (ok clock : Result U64) else ok row.now) = ok clock := by
    split
    · rfl
    · congr 1
      exact UScalar.eq_of_val_eq (Nat.le_antisymm rowClock (Nat.le_of_not_gt ‹_›))
  have wake : seq.reached row.incarnation.timers.wake clock = ok false := by
    rw [wakeFar]; exact TcpLayerTier1.reached_far _
  rw [← TcpEffect.waitedRow_idle still.1 (TcpEffect.finUnsent_none next still.2), ← TcpEffect.thenWaits_ok,
    ← listened, TcpEffect.arrive_row_with_mtu_eq, bump, bind_ok, wake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, listens, readEnds]
  split
  · next zero => subst zero; rfl
  · rfl

/-- `listener_row_reads_with_mtu` with no device MTU. -/
theorem listener_row_reads (ends : conn.Ends)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (listens : row.incarnation.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val)
    {reply : arrive.Reply} {next : conn.Conn B E}
    (still : next.send_buffer.len = 0#usize ∧ next.incarnation.send.fin = .None)
    (listened : listen bR bM eR eM { row with now := clock } key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock = ok (reply, next)) :
    arrive_row_with bR bM eR eM row key micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock =
      ok (reply, next) :=
  listener_row_reads_with_mtu bR bM eR eM row key decoded seg bytes net ce clock 0#u32 ends readEnds listens
    wakeFar rowClock still listened

end TcpLayerListenMtu
