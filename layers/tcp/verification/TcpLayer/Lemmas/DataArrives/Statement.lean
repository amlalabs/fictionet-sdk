import TcpLayer.Effect.Output.StartWait
import TcpLayer.Lemmas.PureAck.Statement
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.Arrive.RecordWindow

/-! # A segment with text that header prediction reads: the row after it, in its own fields

This is a lemma of TCP's. `DataTaken` is the row TCP writes back for an in-order segment with
text, ACK of SND.UNA and no options, on an ESTABLISHED row: only the fields it names change. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The row `b` at the segment's clock with the send window of `a`, its persist timer started if something waits
(`start_wait`): the row whose delayed-ACK timer `text_taken` moves. -/
def started (b a : conn.Conn Bf Rn) (clock : U64) : conn.Conn Bf Rn :=
  TcpEffect.waitedRow { b with now := rowTime b clock, incarnation.send := a.incarnation.send }

/-- The row TCP writes back after taking `text` at RCV.NXT with the window `window`, its clock
at `clock`. -/
structure DataTaken (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (text : List U8)
    (window : U16) (clock : U64) (a : conn.Conn Bf Rn) : Prop where
  frame : a = { b with
    now := a.now, recovery_exit := a.recovery_exit, changed := a.changed, owes := a.owes,
    recv_buffer := a.recv_buffer,
    incarnation := { b.incarnation with
      has_rx_ack_window := a.incarnation.has_rx_ack_window,
      last_rx_ack_window := a.incarnation.last_rx_ack_window,
      ack_owed := a.incarnation.ack_owed, timers := a.incarnation.timers,
      send := { b.incarnation.send with
        max_window := a.incarnation.send.max_window, window := a.incarnation.send.window,
        wl1 := a.incarnation.send.wl1, wl2 := a.incarnation.send.wl2,
        taken := a.incarnation.send.taken, edge := a.incarnation.send.edge },
      recv := { b.incarnation.recv with
        next := a.incarnation.recv.next, unacknowledged := a.incarnation.recv.unacknowledged } } }
  now : a.now = rowTime b clock
  changed : a.changed = true
  next : a.recv.next.val = b.recv.next.val + text.length
  bytes : ringBytes (bufLaw laws) a.recv_buffer = ringBytes (bufLaw laws) b.recv_buffer ++ text
  ring : RingWf (bufLaw laws) a.recv_buffer
  storage : ((bufLaw laws).view a.recv_buffer.storage).length =
    ((bufLaw laws).view b.recv_buffer.storage).length
  newer : TcpEffect.updateWindowNewer b b.recv.next b.send.una = true →
    a.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
      a.send.wl1 = b.recv.next ∧ a.send.wl2 = b.send.una
  older : TcpEffect.updateWindowNewer b b.recv.next b.send.una = false →
    a.send.window = b.send.window ∧ a.send.wl1 = b.send.wl1 ∧ a.send.wl2 = b.send.wl2
  acked : a.incarnation.ack_owed = (TcpEffect.textTaken (started b a clock)).incarnation.ack_owed ∧
    a.incarnation.timers = (TcpEffect.textTaken (started b a clock)).incarnation.timers ∧
    a.incarnation.recv.unacknowledged = TcpEffect.textTakenUnacked b

end TcpLayerDataArrives
