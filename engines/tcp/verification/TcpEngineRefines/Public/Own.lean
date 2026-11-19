import TcpEngineRefines.Trunk.Own
import TcpEngineRefines.Finalize
import TcpEngineRefines.Receive.Deliver
import TcpEngineRefines.Send.Dispatch
import TcpEngineRefines.Send.Retransmit
import TcpEngineRefines.Send.RenderAll
import TcpEngineRefines.Timers.PollCore

/-! # The engine's own events: public step theorems

The settle and the clock run three events of the engine's own: a delivery,
a send and a poll (`Trunk/Own.lean`). Each is its core's contract through
its wrapper, with the finalizer's contract from `finalize_of`. The cores:

- `deliver_of` (Receive/Deliver.lean);
- `dispatch_of` over `render_of` (Send/Dispatch.lean, Send/RenderAll.lean);
- `poll_of` over `timeout_of` (Send/Retransmit.lean), `zero_window_probe_of`
  and `dispatch_of` (Timers/PollCore.lean).

Each core's counting words come from the room test the machine runs
before its own work (`Engine.near_of_live`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 sections 3.10.3 and 3.10.7.4: the translated delivery to the
application is the machine's step for it. -/
theorem deliver_event (W : World B S) :
    DeliverEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  deliver_event_of_core W (finalize_of W) (deliver_of W)

/-- RFC 9293 sections 3.8.6.2.1 and 3.10.4: the translated send of queued
text or the FIN with the engine's count is the machine's step for it. -/
theorem dispatch_event (W : World B S) :
    DispatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  dispatch_event_of_core W (finalize_of W) (dispatch_of W (render_of W))

/-- RFC 9293 sections 3.8.3 and 3.10.8, RFC 6298 section 5: the translated
poll at a target is the machine's step for it. -/
theorem poll_event (W : World B S) :
    PollEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  poll_event_of_core W (finalize_of W)
    (poll_of W (timeout_of W) (zero_window_probe_of W (render_of W))
      (dispatch_of W (render_of W)))

#print axioms deliver_event
#print axioms dispatch_event
#print axioms poll_event

end TcpEngineRefines
