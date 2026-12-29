import FictionetLayerTcp.Groups.output_Conn_first_untimed
import FictionetLayerTcp.Groups.output_Conn_first_waits
import TcpLayer.Effect.Conn.Probe
import TcpLayer.Effect.Output.Shut
import TcpLayer.Effect.Output.Waits

/-! # `Conn::first_untimed` and `Conn::first_waits`, the one place proofs read them

Nothing is in flight, and a first segment or a probe that is put off now starts its timer or its count
(`firstUntimed`). This is the only file that unfolds the two functions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerRetransmitTimeout (zeroWindow)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A connection that is open or being opened, and not in TIME-WAIT. -/
def liveState (state : conn.State) : Bool :=
  match state with
  | .Closed | .Listen | .TimeWait => false
  | _ => true

/-- No timer and no count runs for what waits to go for the first time. -/
def firstUntimed (row : conn.Conn B E) : Bool :=
  decide (row.incarnation.send.max = row.incarnation.send.una) && liveState row.incarnation.state &&
    match row.incarnation.retrans.first_handoff with
    | .None => decide (row.incarnation.timers.retransmit = seq.FAR) &&
      (decide (row.incarnation.retrans.probe_ms = 0#u64) ||
        decide (row.incarnation.retrans.probe_owed = .Owed) && decide (row.incarnation.retrans.probe_since = seq.FAR))
    | .Deferred => zeroWindow row && decide (row.incarnation.retrans.probe_since = seq.FAR)

theorem first_untimed_eq (row : conn.Conn B E) :
    output.Conn.first_untimed iR iM eR eM row = ok (firstUntimed row) := by
  unfold output.Conn.first_untimed firstUntimed
  by_cases empty : row.incarnation.send.max = row.incarnation.send.una
  swap
  · simp [empty]
  cases state : row.incarnation.state <;> cases handoff : row.incarnation.retrans.first_handoff <;>
    cases owed : row.incarnation.retrans.probe_owed <;> simp [empty, liveState, shut_eq] <;> rfl

theorem first_waits_eq (row : conn.Conn B E) : output.Conn.first_waits iR iM eR eM row = ok (firstUntimed row &&
    (decide (row.incarnation.send.una = row.incarnation.send.iss) || waitsWith row (unsentOf row))) := by
  unfold output.Conn.first_waits
  rw [first_untimed_eq, bind_ok, waits_eq]
  cases firstUntimed row <;> simp
  split <;> simp_all

end TcpEffect
