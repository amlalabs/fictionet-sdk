import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollEntryLinkClockSpec
import StackProofs.Top.Glue.PollClosingSweep
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.ReportPullReadback
import LayerJoin.ChainIdle
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # What the pulls of a poll entry leave of the joined layers

An arrival at Link that answers the same gives the same joined arrival. `Stack.drain_link_up` keeps every layer when Link has nothing to pull. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (networkTakes transportsTakes)
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section NativePrefix

variable {im : IpMemory} {TM UM TE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Layers" => Joined lm im TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Replacing the initial Link state leaves the native drain return intact
when the first pull has the same result. -/
theorem drain_link_up_of_first_pull_eq {S : Type} {upper : Upper S}
    {stack next : stackOn! lm im} {before after : S} {shifted : lm.State}
    (pull : StackEffect.linkPull stack.link stack.last_now = StackEffect.linkPull shifted stack.last_now)
    (native : Stack.drain_link_up lm.mem im.mem upper stack before = ok (next, after)) :
    Stack.drain_link_up lm.mem im.mem upper { stack with link := shifted } before = ok (next, after) := by
  unfold Stack.drain_link_up at native ⊢
  obtain ⟨⟨link1, ip1, middle1⟩, hLoop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, hSync, native⟩ := Library.bind_ok_inv native
  obtain ⟨hNextEq, hAfterEq⟩ := Library.ok_pair_inj native
  have hRun := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip
    before stack.last_now (link1, ip1, middle1)).1 hLoop
  have hRunT : StackEffect.DrainRun upper stack.last_now
      shifted stack.ip
      before (link1, ip1, middle1) := by
    cases hRun with
    | stop hRead => exact .stop (pull.symm.trans hRead)
    | taken hRead hUnb hRest => exact .taken (pull.symm.trans hRead) hUnb hRest
    | up hRead hDel hFail hHand hUnb hRest =>
      exact .up (pull.symm.trans hRead) hDel hFail hHand hUnb hRest
  have hLoopT := (StackEffect.drain_link_up_loop_iff upper
    shifted stack.ip
    before stack.last_now (link1, ip1, middle1)).2 hRunT
  simp only [hLoopT, Std.bind_ok, uncurry_apply_pair, hSync, hNextEq, hAfterEq]

/-- An idle first pull that leaves Link untouched only updates the due cache. -/
theorem drain_link_up_idle_keeps_layers {S : Type} {upper : Upper S}
    {stack next : stackOn! lm im} {before after : S}
    (pull : StackEffect.linkPull stack.link stack.last_now = ok (.Nothing, stack.link))
    (native : Stack.drain_link_up lm.mem im.mem upper stack before = ok (next, after)) :
    next.link = stack.link ∧ next.ip = stack.ip ∧ next.turn = stack.turn ∧ after = before := by
  unfold Stack.drain_link_up at native
  obtain ⟨⟨link, ip, middle⟩, loop, native⟩ := Library.bind_ok_inv native
  obtain ⟨_, sync, native⟩ := Library.bind_ok_inv native
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj native
  have run := (StackEffect.drain_link_up_loop_iff upper stack.link stack.ip before
    stack.last_now (link, ip, middle)).1 loop
  cases run with
  | stop read =>
    have same := (Library.ok_pair_inj (read.symm.trans pull)).2
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> (cases Library.ok_inj sync; exact ⟨same, rfl, rfl, rfl⟩)
  | taken read _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1
  | up read _ _ _ _ _ => cases (Library.ok_pair_inj (read.symm.trans pull)).1

end NativePrefix

end StackGlue.Poll
