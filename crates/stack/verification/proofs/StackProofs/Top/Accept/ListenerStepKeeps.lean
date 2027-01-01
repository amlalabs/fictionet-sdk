import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpRowSteps
import TcpLayer.Top.Join.RowsWritten

/-! # What a step of a call on a listener keeps

Each step but `add_tcp` is made of steps on one socket (`ListenerStep.keeps`). None of them asks the storage for memory: they
write rows, and settle one with memory of no place. So they keep a part of the rows that both of these keep, as what a heap
was asked for (`rows_kept_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {at_ : Usize}

theorem rows_kept_steps (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) {X : Type} {part : C → X}
    (writes : ∀ x, TcpTop.WritesKeep tcp.fictionet_layer_tcpmemoryMemoryInst (part · = x))
    (nothing : tcp.AT_OPEN = ok true → ∀ {rows given after}, tcp.row_memory rows .NONE = ok (given, after) →
      part after = part rows) :
    TcpStepsKeep tcp at_ fun before after => part after.host.rows = part before.host.rows where
  refl _ := rfl
  trans first second := second.trans first
  pulled {s _ _ _} run := (StackEffect.reports_taken_keep (I := fun host => part host.rows = part s.host.rows)
    (fun held pull => TcpTop.pull_rows (writes _) held pull) (StackEffect.tcpSockets_pull_reports_taken run) rfl).1
  asked {s _} step _ _ := by
    have back {next} (ran : StackEffect.TcpGaveBack tcp s.host at_ next) : part next.rows = part s.host.rows := by
      cases ran with
      | keeps | bare => rfl
      | offers gives _ fitted =>
        cases fitted with
        | refused asked => exact nothing gives asked
        | fits asked refit => exact TcpTop.refit_rows (writes _) (nothing gives asked) laws refit
    cases step with
    | called row ran => exact TcpTop.host_call_rows (writes _) rfl row ran
    | aborted ran => exact TcpTop.abort_at_rows (writes _) rfl ran
    | settled ran => obtain ⟨gave, settle⟩ := ran; exact TcpTop.settle_rows (writes _) (back gave) settle
    | gaveBack ran => exact back ran
  wrote _ _ host _ := host ▸ rfl

theorem ListenerStep.keeps {R : sockets.tcp.TcpSockets TM TE B G C O → sockets.tcp.TcpSockets TM TE B G C O → Prop}
    (steps : ∀ {at_}, TcpStepsKeep tcp at_ R) (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {known : sockets.TcpHandle → Prop} {ss last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : ListenerStep tcp udp known ss last) :
    (∃ buffers answer, sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, last)) ∨ R ss.tcp last.tcp := by
  have refl := (steps (at_ := 0#usize)).refl ss.tcp
  cases step with
  | add run => exact .inl ⟨_, _, run⟩
  | next _ run =>
    right
    have wrote_ := set_next_only run
    rcases tcpSockets_set_next_written run with same | ⟨_, _, _, lent, wrote, -⟩
    · rw [wrote_, same]; exact refl
    · exact steps.wrote lent wrote (wrote_ ▸ rfl) (wrote_ ▸ ⟨rfl, rfl, id⟩)
  | setOptions _ run => exact .inr (tcpSockets_set_options_keeps refl (fun _ _ => steps) run)
  | listen _ run => exact .inr (tcpSockets_listen_keeps refl (fun _ _ => steps) laws run)
  | release _ run =>
    rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, released, _, rfl⟩
    · exact .inr refl
    · exact .inr (steps.release released)
  | remove _ run =>
    rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨_, _, _, removed, _, rfl⟩
    · exact .inr refl
    · exact .inr (steps.remove removed)

end StackGlue.Poll
