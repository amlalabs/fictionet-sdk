import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Lemmas.Timers.Chosen

/-! # What `Layer::deferred` puts in the log, named from the run

The layer below did not take what `prepare` chose. The host that chose it says what is logged: which
row's segment it is, or that it is the first owed reset (`Tcp::prepared`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopTimersChosen (canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

/-- A segment of the row `at_` put off at `t`: the deferral of its connection and, when the segment
opens an idle send queue, the start of its first timeout (`Conn::arm_deferred_first`). -/
def deferredRowSteps {Bf Rn : Type} (at_ : Usize) (row : conn.Conn Bf Rn) (plan : output.Plan) (t : U64) :
    List (CallsEv Msg) :=
  .deferred t.val (slotRecordId at_ row) ::
    if canArmDeferredFirst row plan then [firstDeferredEvent at_ row plan t] else []

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {now : U64}

/-- The steps of `deferred` at `now` on the host `s` that `prepare` left. An owed reset stays owed and
logs nothing, but at the last two times of the clock, where no later one comes to wait for, it is
dropped. -/
def deferredSteps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) : List (CallsEv Msg) :=
  match s.prepared with
  | .Nothing => []
  | .Row at_ => match rowAt mem s at_ with
    | none => []
    | some row => deferredRowSteps at_ row s.built.plan (effNow s now)
  | .Reset => if (effNow s now).val < seq.FAR.val - 1 then [] else [.droppedReply (effNow s now).val]

theorem deferredSteps_row {at_ : Usize} {row : conn.Conn Bf Rn} (selected : s.prepared = .Row at_)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    deferredSteps mem s now = deferredRowSteps at_ row s.built.plan (effNow s now) := by
  simp only [deferredSteps, selected, rowAt_of_read read]

theorem deferredSteps_waits (selected : s.prepared = .Reset) (below : (effNow s now).val < seq.FAR.val - 1) :
    deferredSteps mem s now = [] := by
  simp only [deferredSteps, selected, below, ↓reduceIte]

theorem deferredSteps_dropped (selected : s.prepared = .Reset)
    (ceiling : ¬ (effNow s now).val < seq.FAR.val - 1) :
    deferredSteps mem s now = [.droppedReply (effNow s now).val] := by
  simp only [deferredSteps, selected, ceiling, ↓reduceIte]

end TcpLayerTopRowsInvPlusPrepare
