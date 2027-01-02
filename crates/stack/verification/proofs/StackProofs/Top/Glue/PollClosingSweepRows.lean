import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import TcpLayer.Top.Calls.Pull
import StackProofs.Lemmas.TcpSettleAsked
import FictionetStack.Groups.sockets_tcp_TcpSockets_sweep_leaving_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_settle_pending

/-! What `settle_pending` keeps and leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

section TcpSocketsSweep

variable {TM Entries B G C O : Type}
variable {tcp : sockets.TcpMemory TM Entries B G C O}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "TS" => sockets.tcp.TcpSockets TM Entries B G C O

/-- The walk changes the host and the entries alone. -/
private theorem swept_frame {s out : TS} {rows at_ : Usize} (walk : StackEffect.Swept tcp rows at_ s out) :
    out = { s with host := out.host, entries := out.entries } := by
  induction walk with
  | over => rfl
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ _ _ ih | frees _ _ _ _ _ _ ih => rw [ih]

/-- `settle_pending` keeps the count, the clock and the marks but its own. Where it takes its mark down no entry leaves,
and with no socket named TCP has no deadline. -/
theorem tcp_settle_pending_frame {s out : TS} {told : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (told, out)) :
    out.count = s.count ∧ out.now = s.now ∧ out.touched = s.touched ∧ out.called = s.called ∧
      out.reported = s.reported ∧
      (out.pending = false →
        sockets.tcp.TcpSockets.any_leaving tcp out = ok false ∧
        (out.count = 0#usize →
          Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake Tcp out.host =
            ok core.num.U64.MAX)) := by
  obtain ⟨s1, anyLv, sweep, any, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  have kept : s1.count = s.count ∧ s1.now = s.now ∧ s1.touched = s.touched ∧ s1.called = s.called ∧
      s1.reported = s.reported := by
    rw [swept_frame walk, StackEffect.reports_taken_frame (StackEffect.tcpSockets_pull_reports_taken pull)]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- Whether an entry is leaving does not depend on the mark.
  have marks : ∀ (pending : Bool), anyLv = false →
      sockets.tcp.TcpSockets.any_leaving tcp { s1 with pending } = ok false := by
    rintro _ rfl
    obtain ⟨rows, count, asked⟩ := StackEffect.tcpSockets_any_leaving_iff.mp any
    rw [StackEffect.tcpSockets_rows_eq] at count
    exact StackEffect.tcpSockets_any_leaving_iff.mpr
      ⟨rows, (StackEffect.tcpSockets_rows_eq _).trans count, asked⟩
  obtain ⟨count, now, touched, called, reported⟩ := kept
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases marked with ⟨_, rfl⟩ | ⟨none_, _, w, wake, rfl⟩ | ⟨none_, some_, rfl⟩ <;> try assumption
  · exact nofun
  · intro quiet
    obtain rfl : w = core.num.U64.MAX := by simpa [bne_eq_false_iff_eq] using quiet
    exact ⟨marks _ none_, fun _ => wake⟩
  · exact fun _ => ⟨marks _ none_, fun zero => absurd zero some_⟩

/-- After `settle_pending` TCP has no report: it was asked until it answered so, and settling a row gives none. -/
theorem tcp_settle_pending_none (laws : TcpLayerTopInv.TcpStorageLaws Tcp) (memory : TcpMemoryLaws tcp)
    {s out : TS} {told : Bool} (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (told, out)) :
    ∃ now, TcpTop.pull Tcp out.host now = ok (.Nothing, out.host) := by
  obtain ⟨swept, _, sweep, _, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨_, mid, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  obtain ⟨_, last⟩ := StackEffect.reports_taken_last (StackEffect.tcpSockets_pull_reports_taken pull)
  have none_ := TcpTop.pull_nothing_again laws.rows last
  refine ⟨s.now, ?_⟩
  suffices TcpTop.pull Tcp swept.host s.now = ok (.Nothing, swept.host) by
    rcases marked with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact this
  clear * - laws memory none_ walk
  generalize 0#usize = at_ at walk
  induction walk with
  | over => exact none_
  | stays _ _ _ _ ih => exact ih none_
  | owes _ _ _ settle _ ih | frees _ _ _ settle _ _ ih =>
    exact ih (settle.keep memory (fun none_ _ run => TcpTop.settle_keeps_none laws none_ run) none_)

#print axioms tcp_settle_pending_none

end TcpSocketsSweep

end StackGlue.Poll
