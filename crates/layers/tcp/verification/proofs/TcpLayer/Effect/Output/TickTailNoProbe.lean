import TcpLayer.Effect.Output.Tick
import TcpLayer.Effect.Output.Probing

/-! # The tail of `Conn::tick` on a row that does not probe

`TickTailRun.of_no_probe` builds the run of the tail (delayed ACK, persist timer, settle) when the
persist timer has not run out or the row does not probe a closed window: the persist timer keeps
its time, or stops when nothing waits for it (`tickPersistTimer`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The tail of `tick` when no probe comes due. -/
theorem TickTailRun.of_no_probe {self2 : conn.Conn B E} {now : U64} {ackDue persistDue : Bool}
    {unsent : U64} {settled : conn.Timers}
    (ack_due_ok : seq.reached self2.incarnation.timers.ack now = ok ackDue)
    (persist_due_ok : seq.reached self2.incarnation.timers.persist now = ok persistDue)
    (noProbe : persistDue = true → TcpEffect.probing self2 = false)
    (unsent_ok : conn.Conn.unsent iR iM eR eM (tickAcked self2 ackDue) = ok unsent)
    (settle_ok : conn.Timers.settle
      { self2.incarnation.timers with
        persist := tickPersistTimer self2 persistDue unsent,
        ack := tickAckTimer self2 ackDue } = ok settled) :
    TickTailRun iR iM eR eM self2 now (tickTailRow self2 ackDue settled) := by
  cases persistDue with
  | false => exact .not_due ack_due_ok persist_due_ok settle_ok
  | true =>
    exact .persist_due ack_due_ok persist_due_ok ((probing_frame rfl rfl).trans (noProbe rfl)) unsent_ok settle_ok

end TcpEffect
