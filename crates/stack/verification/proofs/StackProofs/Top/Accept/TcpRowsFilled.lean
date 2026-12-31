import StackProofs.Top.Accept.TcpRowMemory
import StackProofs.Top.Glue.ListenerStepCall
import StackProofs.Top.Glue.PollNetTraceCallSaw
import StackProofs.Top.Glue.PollNetStartMemory
import StackProofs.Top.Glue.PollNetTraceStartReached
import TcpLayer.Top.Calls.NewCountInstalled

/-! # Where the rows of TCP keep the memory they came with, each has some

No call brings such a row other memory, and none comes or goes.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpLayerTopInv (SlotSome)
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p}

def TcpRowsFilled (p : PublicProfile) (table : p.TcpTable) : Prop :=
  p.tcp.AT_OPEN = ok false → ∀ (i : Usize) row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host i row →
    (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host.rows i.val).HasMemory

theorem TcpRowsFilled.step (filled : TcpRowsFilled p before.sockets.tcp) {call : PublicCall p before after}
    {seen : List (PublicObservation p)} (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (there : PublicReached p after next) (table : PublicTcpTableKept p before.sockets.tcp)
    (seated : TcpSeated p.tcp after.sockets.tcp) : TcpRowsFilled p after.sockets.tcp := by
  intro keeps i row slot
  have kept := table.seated
  obtain ⟨_, was, _, read, length, -⟩ := kept.sized
  obtain ⟨_, now, counted, readNow, lengthNow, -⟩ := seated.sized
  have same := (call.tcp_entries_from table read readNow).2 keeps
  have inside : i.val < was.length := by
    cases Library.ok_inj (counted.symm.trans slot.choose_spec.1)
    exact slot.choose_spec.2.1.trans_eq (lengthNow.symm.trans same)
  obtain ⟨old, there_⟩ := kept.row was read i _ ((slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem inside))
  rw [saw.tcp_memory_kept reached follows there table there_ fun gives => nomatch Library.ok_inj (keeps.symm.trans gives)]
  exact filled keeps i old there_

theorem _root_.StackGlue.Poll.PublicNetStart.tcpRowsFilled (start : PublicNetStart p before)
    (initial : p.InitialModel start m) (reached : PublicReached p before m) : TcpRowsFilled p before.sockets.tcp := by
  intro keeps i row slot
  have rel := reached.tcp.1
  rw [initial.tcpLog, initial.tcpCfg] at rel
  obtain ⟨rows, given, counted, -⟩ := TcpTop.new_rows_count_installed p.storage.tcpLayer.rows start.tcpNew start.installed
  have same := (socket_set_new_fields start.socketsNew).tcpHostEq
  obtain ⟨_, counts, inside, read⟩ := slot
  rw [show rowPlaces _ before.sockets.tcp.host.rows i.val = _ from TcpTop.row_places_unnumbered rel read]
  rw [same] at counts
  rw [Library.ok_inj (counts.symm.trans counted)] at inside
  have here : (rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpArenas.rows i.val).HasMemory :=
    start.tcpEachHas keeps rows given i.val inside
  simpa [TcpProtoSpec.HostCalls.tcpHostConfig, TcpProtoSpec.HostCalls.nameRow, TcpProtoSpec.HostCalls.tcpNameId] using here

/-- Every public call keeps it. -/
theorem TcpRowsFilled.call (call : PublicCall p before after) (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (filled : TcpRowsFilled p before.sockets.tcp) :
    TcpRowsFilled p after.sockets.tcp := by
  have one {a b : p.State} {m : PublicModel p} (call : PublicCall p a b) (one : call.onListener = false)
      (reached : PublicReached p a m) (kept : PublicTcpTableKept p a.sockets.tcp) (filled : TcpRowsFilled p a.sockets.tcp) :
      ∃ m', PublicReached p b m' ∧ TcpRowsFilled p b.sockets.tcp :=
    have ⟨_, _, _, _, saw, ordered, there⟩ := public_call_saw reached call one
    ⟨_, there, filled.step saw reached ordered.valid.follows there kept (reached.tcpTableKept kept call).seated⟩
  cases on : call.onListener with
  | false => exact (one call on reached kept filled).choose_spec.2
  | true =>
    exact (call.along_listener (I := fun state _ => TcpRowsFilled p state.sockets.tcp) on reached kept
      (fun _ _ ran filled => by rw [set_next_only ran]; exact filled) one filled).choose_spec.2

/-- After any sequence of public calls. -/
theorem _root_.StackGlue.Poll.PublicTrace.tcpRowsFilled (calls : PublicTrace p before after)
    (reached : PublicReached p before m) (kept : PublicTcpTableKept p before.sockets.tcp)
    (filled : TcpRowsFilled p before.sockets.tcp) : TcpRowsFilled p after.sockets.tcp := by
  induction calls generalizing m with
  | nil => exact filled
  | cons call _ ih =>
    obtain ⟨_, _, _, there⟩ := public_call_steps call reached
    exact ih there (reached.tcpTableKept kept call) (filled.call call reached kept)

theorem public_net_tcp_rows_filled (start : PublicNetStart p before) (calls : PublicTrace p before after) :
    TcpRowsFilled p after.sockets.tcp :=
  have ⟨_, initial, reached⟩ := public_net_constructed_reached start
  calls.tcpRowsFilled reached (start.tcpTableKept reached) (start.tcpRowsFilled initial reached)

end StackAccept
