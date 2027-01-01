import StackProofs.Lemmas.TcpSettledRows
import StackProofs.Top.Glue.PollTcpLeavingKept
import StackProofs.Top.Glue.PollTcpPullNumbers
import StackProofs.Top.Glue.PollTcpRowSame
import TcpLayer.Top.Calls.GivenUp

/-! # What `remove_tcp` and `release_tcp` leave of the rows that sockets left

`TcpLeft`: no program holds the row of the socket that went, and where a row takes its memory at an open, it has none in
TIME-WAIT. Another row that leaves left before, and is as it was but for its reports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (PlaceRests slotSome_of_read)
open TcpProtoSpec.HostCalls (rowPlaces)
open TcpTop (GivenUp)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O} {slot at_ : Usize} {handle : sockets.TcpHandle}
  {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

structure TcpLeft (tcp : sockets.TcpMemory TM TE B G C O) (at_ : Usize) (one two : sockets.tcp.TcpSockets TM TE B G C O) :
    Prop where
  others : ∀ i row, i ≠ at_ → sockets.tcp.TcpSockets.leaving tcp two i = ok true →
    SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host i row → sockets.tcp.TcpSockets.leaving tcp one i = ok true ∧
      ∃ old, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst one.host i old ∧ row = { old with reports := row.reports }
  given : ∀ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host at_ row → GivenUp row
  bare : tcp.AT_OPEN = ok true → sockets.tcp.TcpSockets.leaving tcp two at_ = ok true →
    ∀ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host at_ row →
      PlaceRests tcp.fictionet_layer_tcpmemoryMemoryInst two.host at_ →
        ¬ (rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst two.host.rows at_.val).HasMemory

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- Each step of a call on another socket makes the entry at `slot` no leaving one. -/
private theorem leaving_steps (other : slot ≠ at_) : TcpStepsKeep tcp at_ fun one two =>
    sockets.tcp.TcpSockets.leaving tcp two slot = ok true → sockets.tcp.TcpSockets.leaving tcp one slot = ok true where
  refl _ := id
  trans first second := first ∘ second
  pulled run := leaving_of_meta tcpEntries (tcpSockets_pull_reports_metaEq tcpEntries run).2.2
  asked _ same _ := leaving_of_meta tcpEntries (.of_entries same)
  wrote lent stored _ _ leaves := by
    obtain ⟨_, e, again, here, left⟩ := leaving_entry.mp leaves
    obtain ⟨_, read, now, same⟩ := tcp_entry_elsewhere tcpEntries lent stored other
    cases Library.ok_inj (now.symm.trans again)
    exact leaving_entry.mpr ⟨_, e, read, same.symm.trans here, left⟩

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
include laws memory

/-- The other rows, by what each step does to them. -/
private theorem others_left (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count one.host.rows = ok n)
    (steps : ∀ {R}, TcpStepsKeep tcp at_ R → R one two) (i : Usize) (row) (other : i ≠ at_)
    (left : sockets.tcp.TcpSockets.leaving tcp two i = ok true) (slot : SlotSome Mem two.host i row) :
    sockets.tcp.TcpSockets.leaving tcp one i = ok true ∧
      ∃ old, SlotSome Mem one.host i old ∧ row = { old with reports := row.reports } := by
  obtain ⟨_, _, was, now⟩ := (steps (tcpRowSame_steps laws memory tcpEntries other)).row.row counted.choose_spec
  obtain ⟨old, rfl, rfl⟩ := Option.map_eq_some_iff.mp (Library.ok_inj (now.symm.trans slot.choose_spec.2.2))
  exact ⟨steps (leaving_steps tcpEntries other) left, old, slotSome_of_read laws counted was, rfl⟩

private theorem remove_left (run : sockets.tcp.TcpSockets.remove tcp one at_ = ok two)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count one.host.rows = ok n) : TcpLeft tcp at_ one two := by
  obtain ⟨_, host, mid, abort, leave, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  obtain ⟨_, _, _, _, pull, settled, ends⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp freed
  have left : mid.host = host := tcp_leave_host leave
  have given := settled.keep memory (fun held _ run => TcpTop.settle_given_up laws held run) fun row slot =>
    have ⟨_, prior, same⟩ := (tcp_pull_reports_numbered laws pull).holders.back at_ row slot
    (TcpTop.abort_at_given_up laws abort (left ▸ prior)).held_as same
  refine ⟨others_left tcpEntries laws memory counted (·.remove run), ?_, fun gives left _ slot rests => ?_⟩
  · rcases ends with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ <;> exact given
  · rcases ends with ⟨rfl, rfl⟩ | ⟨-, _, _, lent, rfl⟩
    · exact settled.rests_bare laws memory gives (slot.imp fun _ => And.left) rests
    · exact ((leaving_freed tcpEntries lent rfl left).1 rfl).elim

theorem remove_tcp_left {answer} (run : sockets.SocketSet.remove_tcp tcp udp before handle = ok (answer, after))
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.tcp.host.rows = ok n) :
    after = before ∨ ∃ at_, TcpLeft tcp at_ before.tcp after.tcp := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, _, removed, _, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨at_, remove_left tcpEntries laws memory removed counted⟩

theorem release_tcp_left {answer} (run : sockets.SocketSet.release_tcp tcp udp before handle = ok (answer, after))
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.tcp.host.rows = ok n) :
    after = before ∨ ∃ at_, TcpLeft tcp at_ before.tcp after.tcp := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, _, released, _, rfl⟩
  · exact .inl rfl
  refine .inr ⟨at_, ?_⟩
  have others := others_left tcpEntries laws memory counted (·.release released)
  rcases StackEffect.tcpSockets_release_iff.mp released with
    ⟨_, removed⟩ | ⟨_, _, host, named, called, ⟨rfl, left, _, leave, back, rfl⟩ | ⟨_, removed⟩⟩
  · exact remove_left tcpEntries laws memory removed counted
  · cases StackEffect.tcpSockets_name_at_row named
    have same : left.host = host := tcp_leave_host leave
    exact ⟨others, back.keep memory (fun held _ run => TcpTop.settle_given_up laws held run) fun row slot =>
        TcpTop.release_given_up laws counted called (same ▸ slot),
      fun gives _ _ slot => back.rests_bare laws memory gives (slot.imp fun _ => And.left)⟩
  · have count := (TcpTop.host_call_others (call := .Release _) laws (congrArg some (StackEffect.tcpSockets_name_at_row named)) called).count
    exact { remove_left tcpEntries laws memory removed (counted.imp fun _ => count.trans) with others }

end StackGlue.Poll
