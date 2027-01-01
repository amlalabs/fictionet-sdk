import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Accept.ListenerStepKeeps
import StackProofs.Top.Glue.PollTcpNewEntry
import StackProofs.Top.Glue.PollTcpSlotFrameSteps
import TcpLayer.Top.Join.OwedGrows

/-! # A call on a listener takes no reset out of the queue

`ListenerStep.owed_grows`: none of its steps makes a segment, so the resets that TCP owes stay (`TcpTop.OwedGrows`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {at_ : Usize}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem owedGrows_steps (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp) :
    TcpStepsKeep tcp at_ fun before after => TcpTop.OwedGrows laws before.host after.host where
  refl _ := .of_same rfl
  trans := .trans
  pulled {s _ _ _} run := (StackEffect.reports_taken_keep (I := TcpTop.OwedGrows laws s.host)
    (fun held pull => held.trans (TcpTop.pull_owed_grows laws pull)) (StackEffect.tcpSockets_pull_reports_taken run)
    (.of_same rfl)).1
  asked step _ _ := by
    cases step with
    | called row ran => exact TcpTop.host_call_owed_grows row ran
    | aborted ran => exact TcpTop.abort_at_owed_grows ran
    | settled ran => exact ran.keep memory (fun held _ run => held.trans (TcpTop.settle_owed_grows laws run)) (.of_same rfl)
    | gaveBack ran => exact ran.keep memory (fun held _ run => held.trans (TcpTop.settle_owed_grows laws run)) (.of_same rfl)
  wrote _ _ host _ := host ▸ .of_same rfl

theorem _root_.StackGlue.Poll.ListenerStep.owed_grows {known : sockets.TcpHandle → Prop}
    {ss last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp)
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (sized : StackEffect.TcpTableSized tcp ss.tcp) (step : ListenerStep tcp udp known ss last) :
    TcpTop.OwedGrows laws ss.tcp.host last.tcp.host := by
  obtain ⟨_, _, run⟩ | kept := step.keeps (owedGrows_steps laws memory) laws
  · obtain ⟨_, _, _, _, grown, given, is, -⟩ := public_tcp_add_entries laws memory entries sized run
    rw [is]
    have same : TcpTop.OwedGrows laws ss.tcp.host _ :=
      .of_same (congrArg (fun t => (t.host.owed, t.host.owed_len, t.host.generation)) grown.fields)
    cases given with
    | kept | full => exact same
    | fitted _ _ _ fit =>
      exact same.trans (tcpRowFitted_keep (H := TcpTop.OwedGrows laws) memory .trans (fun _ => .of_same rfl)
        (TcpTop.refit_owed_grows laws) fit)
  · exact kept

end StackAccept
