import TcpLayer.Top.Calls.RunTimersNoneDue
import TcpLayer.Top.Wake.NeverPrepare

/-! # The timers leave alone a host that never asks to be woken: it has nothing to send, and no row of it is due -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_tcp Machines.Storage

set_option autoImplicit false

namespace TcpTop

variable {TM B G C O : Type} {mem : memory.Memory TM B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "wake" => Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem

theorem never_wakes_run_timers (law : RowsLawful rowOps) {host next : Tcp TM B G C O} {now : U64}
    (idle : TcpHostSound mem host ∧ wake host = ok core.num.U64.MAX)
    (low : now.val < seq.FAR.val / 2) (run : Tcp.run_timers mem host now = ok next) :
    TcpHostSound mem next ∧ wake next = ok core.num.U64.MAX := by
  obtain ⟨tick, ready, time, ready_, rest⟩ := run_timers_none_due law run idle
    (fun idle ran => never_wakes_prepare law idle low ran)
    (fun _ idle => never_wakes_same law idle rfl rfl rfl rfl rfl)
    fun idle ran => never_wakes_unblocked law idle ran
  rw [callTime_low low] at time
  obtain ⟨high, below⟩ := tcp_clock_step low (.inl time) ready_.1.clock
  obtain ⟨same, agree⟩ := rest fun count i row counted inside read => by
    refine ⟨?_, Bool.eq_false_iff.mpr fun over =>
      have ⟨half, timed, _, waits, _⟩ := (TcpEffect.halfOpenOver_iff row tick).mp over
      timed (never_wakes_untimed law ready_ counted inside read ((TcpEffect.halfOpenPassive_iff row).mp half).1 waits)⟩
    rw [((never_wakes_rest law ready_).rows count i row counted inside read).1.wake]
    exact below
  rw [same]
  exact never_wakes_of_rows law ready_ (.of_agree mem agree) rfl rfl id high below

end TcpTop
