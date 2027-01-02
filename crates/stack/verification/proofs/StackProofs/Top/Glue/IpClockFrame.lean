import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # A call that only moves IP's clock

It leaves the messages owed and the reports. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {before after : StackHost im} {now : U64}

/-- The same messages and reports, at a clock short of the last instant if it was. -/
structure ClockMoved (before after : StackHost im) : Prop where
  ring : after.icmp = before.icmp
  reports : after.reports = before.reports
  clock : before.now.val < U64.max → after.now.val < U64.max

theorem set_now_moves_clock (ran : Host.set_now (ipMem im) before now = ok after) : ClockMoved before after := by
  unfold Host.set_now at ran
  rw [Machines.call_time_eq, bind_ok] at ran
  have called : (Machines.callNow now).val < U64.max := by rw [Machines.callNow_val]; scalar_tac
  split_ifs at ran <;>
    (simp only [bind_ok] at ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, fun short => by first | exact called | exact short⟩)

theorem mtu_clock_moves_clock (ran : Host.path_mtu_clock (ipMem im) before now = ok after) : ClockMoved before after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, ticked, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val (ipMem im) before now
    cases (Library.ok_pair_inj (tick.run.symm.trans ticked)).2
    rw [tick.host_eq]
    exact ⟨rfl, rfl, fun short => by rw [tick.eff_val]; omega⟩
  · cases Library.ok_inj ran
    exact ⟨rfl, rfl, id⟩

end StackGlue.Poll
