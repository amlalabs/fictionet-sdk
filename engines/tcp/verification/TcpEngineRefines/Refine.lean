import TcpEngineRefines.StepLoop

/-! # The engine refines the machine, given its events (`refines_of_events`)

Step 7 of the TCP completion plan, its last statement. `layer W` is the
translated `TcpConnection` as core's two-way machine (`Machines.Layer`): its two
steps, its two outputs, its two rooms, what it holds and its wake.
`refines_of_events` is core's `Machines.Refines (layer W) (machine W start)
(RelOver W)` from `Events W` alone: seven of its nine parts read or pull
and need nothing (Reads.lean, Wake.lean), and the two steps are
`below_spec` and `above_spec` (StepLoop.lean).

What remains for the top theorem is `Events W` itself: each event from its
core through the trunk (`finalize_spec`), and each core in the forks.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The translated engine as core's two-way machine. -/
def layer (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Machines.Layer (TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (types.Below B)
      (types.Notice B) (types.Command B) (types.IpOutput B) where
  below := TcpConnection.Insts.Fictionet_coreSMUpBelow SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
    W.asRef W.asMut W.clone W.services
  above := TcpConnection.Insts.Fictionet_coreSMDownCommand SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
    DEFER W.asRef W.asMut W.clone W.services
  up := TcpConnection.Insts.Fictionet_coreSourceUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
    DEFER W.asRef W.asMut W.clone W.services
  down := TcpConnection.Insts.Fictionet_coreSourceDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ
    USERQ DEFER W.asRef W.asMut W.clone W.services
  roomBelow := TcpConnection.Insts.Fictionet_coreRoomUpBelow SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
    DEFER W.asRef W.asMut W.clone W.services
  roomAbove := TcpConnection.Insts.Fictionet_coreRoomDownCommand SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ
    USERQ DEFER W.asRef W.asMut W.clone W.services
  holdsUp := TcpConnection.Insts.Fictionet_coreHoldsUpNotice SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ
    DEFER W.asRef W.asMut W.clone W.services
  holdsDown := TcpConnection.Insts.Fictionet_coreHoldsDownIpOutput SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ
    USERQ DEFER W.asRef W.asMut W.clone W.services
  wake := TcpConnection.Insts.Fictionet_coreWake SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
    W.asRef W.asMut W.clone W.services

/-- The translated engine refines the TCP machine started at any `start`,
under `RelOver W`, given its events. -/
theorem refines_of_events (W : World B S)
    (ev : Events W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (start : TcpSpec.Shell) :
    Machines.Refines (layer W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
      (machine W start) (RelOver W) where
  below := below_spec W ev start
  above := above_spec W ev start
  up := up W start
  down := down W start
  roomBelow := room_below_spec W start
  roomAbove := room_above_spec W start
  holdsUp := holds_up W start
  holdsDown := holds_down W start
  wake := wake_spec W start

#print axioms refines_of_events

end TcpEngineRefines
