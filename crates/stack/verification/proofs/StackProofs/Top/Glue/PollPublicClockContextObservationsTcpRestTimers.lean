import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRestPrepare
import TcpLayer.Top.Calls.RunTimersNoneDue

/-! # TCP's timers leave a resting host at rest: it has nothing to send, and no row of it is due -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem TcpHostIdle.run_timers (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64}
    (idle : TcpHostIdle mem host) (low : now.val < seq.FAR.val / 2) (run : Tcp.run_timers mem host now = ok next) :
    TcpHostIdle mem next := by
  obtain ⟨tick, ready, time, ready_, rest⟩ := TcpTop.run_timers_none_due law run idle
    (fun idle ran => idle.prepare law low ran)
    (fun _ idle => { rest := { idle.rest with }, sound := { idle.sound with }, untimed := idle.untimed })
    fun idle ran => idle.unblocked law ran
  rw [call_time_low low] at time
  obtain ⟨high, below⟩ := tcp_clock_step low (.inl time) ready_.sound.clock
  obtain ⟨same, agree⟩ := rest fun count i row counted inside read => by
    refine ⟨?_, Bool.eq_false_iff.mpr fun over =>
      have ⟨half, timed, _, waits, _⟩ := (TcpEffect.halfOpenOver_iff row tick).mp over
      timed (ready_.untimed count i row counted inside read ((TcpEffect.halfOpenPassive_iff row).mp half).1 waits)⟩
    rw [(ready_.rest.rows count i row counted inside read).1.wake]
    exact below
  rw [same]
  exact ready_.of_rows mem (.of_agree mem agree) rfl rfl id high below

end StackGlue.Poll
