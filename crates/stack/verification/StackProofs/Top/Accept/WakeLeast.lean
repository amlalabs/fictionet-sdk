import StackProofs.Top.Accept.WakesForDeadlines

/-! # The wake both calls answer from is no later than Link's and IP's own

The stack selects the least of the layers' wakes (`PublicWakeSelected`). So what a layer's own wake
comes before, the answer of `poll_at` and `poll_delay` comes before too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- The selected wake is at most Link's and at most IP's. -/
theorem selected_le_lower {p : PublicProfile} {state : p.State} {wake link ip : U64}
    (selected : PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake)
    (linkRun : StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok link)
    (ipRun : (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake state.ifaceState.stack.ip = ok ip) :
    wake.val ≤ link.val ∧ wake.val ≤ ip.val := by
  obtain ⟨lower, _, _, _, lowerRun, -, -, -, -, value⟩ := selected
  have linkRead : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake _
      state.ifaceState.stack.link = ok link := linkRun
  have ipRead : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 p.R p.MB)
      state.ifaceState.stack.ip = ok ip := ipRun
  have run : Stack.lower_wake state.ifaceState.stack = ok (if link < ip then link else ip) := by
    rw [StackEffect.lower_wake_eq, linkRead, Std.bind_ok, ipRead, Std.bind_ok]
    split <;> rfl
  have same := Library.ok_inj (lowerRun.symm.trans run)
  have least := wake_min_val link ip
  rw [same] at value
  omega

variable {last wake : U64} {asked : time.Instant} {due : Option time.Instant} {delay : Option time.Duration}

/-- The answer read from a wake no later than `w` is before every time `w` is before. -/
theorem before_under (read : PublicWakeAnswer last asked wake due delay) {w : U64} (le : wake.val ≤ w.val)
    {t : Nat} (early : w.val ≠ U64.max ∧ w.val < t) :
    Before (readMicros last asked) (due.map (·.micros.val)) t := by
  have less : wake.val < t := Nat.lt_of_le_of_lt le early.2
  have bound : w.val ≤ U64.max := by scalar_tac
  have small : instantMicros wake ≤ (wake.val : Int) * 1000 := min_le_left _ _
  cases read with
  | never isMax =>
    have top : wake.val = U64.max := by rw [isMax]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    omega
  | @dueNow at_ _ _ _ same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩
  | @future at_ _ _ later same _ => exact ⟨at_.micros.val, rfl, by split <;> omega⟩

end StackAcceptJoin
