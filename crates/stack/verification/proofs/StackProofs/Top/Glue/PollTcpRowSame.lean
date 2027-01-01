import StackProofs.Top.Glue.PollTcpFreeUnnamed
import StackProofs.Top.Glue.PollTcpNewEntry
import StackProofs.Top.Glue.PollTcpSlotFrameSteps
import TcpLayer.Top.Calls.SameButReports

/-! # A call on one socket leaves the place of another as it is

`TcpRowSame`: only the reports go on, from TCP's row to the entry. It stands over each step of a call on one socket
(`tcpRowSame_steps`), and over `add_tcp` for a place in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpTop (SameButReports)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {slot at_ : Usize}

local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The entry at `slot` is as it was but for the reports it was told, and TCP's row but for those it owes. -/
structure TcpRowSame (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (before after : Table) : Prop where
  entry : ∀ {es e}, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok es → es[slot]? = some e →
    ∃ es' icmp abandoned, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok es' ∧
      es'[slot]? = some { e with icmp, abandoned }
  row : SameButReports tcp.fictionet_layer_tcpmemoryMemoryInst slot before.host after.host

namespace TcpRowSame

variable {before after last : sockets.tcp.TcpSockets TM TE B G C O}

theorem of_host (row : SameButReports Mem slot before.host after.host) (same : after.entries = before.entries) :
    TcpRowSame tcp slot before after :=
  ⟨fun {es e} read here => ⟨es, e.icmp, e.abandoned, same ▸ read, here⟩, row⟩

theorem trans (first : TcpRowSame tcp slot before after) (second : TcpRowSame tcp slot after last) :
    TcpRowSame tcp slot before last where
  entry read here := by
    obtain ⟨_, _, _, read, here⟩ := first.entry read here
    have same := second.entry read here
    exact same
  row := first.row.trans second.row

/-- A place that is the same keeps what a room rests on. -/
theorem frame (same : TcpRowSame tcp slot before after) (sized : StackEffect.TcpTableSized tcp before)
    (marks : TcpMarksOn before after) : TcpSlotFrame tcp slot before after := by
  obtain ⟨_, _, counted, -⟩ := sized
  refine ⟨⟨fun _ _ read here => ?_, marks.epoch, marks.given.trans, marks.touched⟩, fun row read => ?_⟩
  · obtain ⟨es, _, _, read, here⟩ := same.entry read here
    exact ⟨es, _, read, here, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, was, now⟩ := same.row.row counted
    cases Library.ok_inj (read.symm.trans was)
    exact ⟨_, now, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem refl (table : Table) : TcpRowSame tcp slot table table :=
  of_host (.of_row laws (fun counted => ⟨_, counted⟩) rfl) rfl

theorem keep_report (law : SliceLawful EntriesRef EntriesMut) {who report}
    (run : sockets.tcp.TcpSockets.keep_report tcp before who report = ok after) : TcpRowSame tcp slot before after := by
  obtain ⟨es, back, lent, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp run
  refine ⟨fun {_ e} read here => ?_, (refl laws before).row⟩
  obtain ⟨es', back', read', lent', kept⟩ := law before.entries
  cases Library.ok_pair_inj (lent.symm.trans lent') |>.1
  cases Library.ok_pair_inj (lent.symm.trans lent') |>.2
  cases Library.ok_inj (read.symm.trans read')
  have now := kept (es.set_opt who.row (es[who.row]?.map fun e => StackEffect.entryReported e who report))
    (by simp [Slice.length])
  by_cases own : slot = who.row
  · subst own
    obtain ⟨icmp, abandoned, told⟩ :
        ∃ icmp abandoned, StackEffect.entryReported e who report = { e with icmp, abandoned } := by
      unfold StackEffect.entryReported
      split
      · cases report <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    refine ⟨_, icmp, abandoned, now, ?_⟩
    rw [here, Option.map_some, told]
    exact slice_set_opt_some_getElem?_self _ _ _
      (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val ..).symm.trans here)).1
  · obtain ⟨_, again, now', same⟩ := tcp_entry_elsewhere law lent rfl own
    exact ⟨_, e.icmp, e.abandoned, now', same.trans here⟩

theorem pull_reports (law : SliceLawful EntriesRef EntriesMut) {now more}
    (run : sockets.tcp.TcpSockets.pull_reports tcp before now = ok (more, after)) : TcpRowSame tcp slot before after := by
  have one {a b : Table} {more} (run : sockets.tcp.TcpSockets.pull_one tcp a now = ok (more, b)) :
      TcpRowSame tcp slot a b := by
    obtain ⟨pulled, host, pull, told⟩ := StackEffect.tcpSockets_pull_one_iff.mp run
    have first : TcpRowSame tcp slot a { a with host } := of_host (.of_pull laws pull) rfl
    split at told
    · exact told.2 ▸ first
    · exact told.2 ▸ first
    · exact told.2 ▸ first
    · exact told.2 ▸ first
    · exact first.trans (keep_report laws law told.2)
  have taken := StackEffect.tcpSockets_pull_reports_taken run
  clear run
  induction taken with
  | last run => exact one run
  | more run _ ih => exact (one run).trans ih

end TcpRowSame

/-- What the storage does to give memory leaves every row. -/
private theorem agree_same (laws : TcpStorageLaws Mem) {host : fictionet_layer_tcp.Tcp TM B G C O} {rows}
    (agree : RowsAgree (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows host.rows) :
    SameButReports Mem slot host { host with rows } :=
  .of_row laws (fun counted => ⟨_, agree.count.trans counted⟩) (agree.row slot)

/-- `TcpRowSame` of another place stands over each step. -/
theorem tcpRowSame_steps (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp) (law : SliceLawful EntriesRef EntriesMut)
    (other : slot ≠ at_) : TcpStepsKeep tcp at_ (TcpRowSame tcp slot) where
  refl := .refl laws
  trans := .trans
  pulled := .pull_reports laws law
  asked step same _ := by
    refine .of_host ?_ same
    cases step with
    | called row ran => exact .of_others laws (TcpTop.host_call_others laws row ran) other
    | aborted ran => exact .of_others laws (TcpTop.call_at_others laws (.inr (.inr ⟨_, ran⟩))) other
    | settled ran =>
      exact tcpSettled_keep memory .trans (agree_same laws)
        (fun run => .of_others laws (TcpTop.refit_others laws run) other)
        (fun run => .of_others laws (TcpTop.settle_others (memoryOf := fun _ => none) (sizes := none) laws run) other) ran
  wrote lent stored host _ := by
    refine ⟨fun {_ e} read here => ?_, host ▸ (TcpRowSame.refl laws _).row⟩
    obtain ⟨es, read', now, same⟩ := tcp_entry_elsewhere law lent stored other
    cases Library.ok_inj (read.symm.trans read')
    exact ⟨es, e.icmp, e.abandoned, now, same.trans here⟩

/-- `add_tcp` leaves a place in use as it was, whatever it answers. -/
theorem socketSet_add_tcp_same (laws : TcpStorageLaws Mem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut) {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (sized : StackEffect.TcpTableSized tcp ss.tcp) (used : TcpEntryInUse tcp ss.tcp slot) {buffers answer}
    (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) : TcpRowSame tcp slot ss.tcp after.tcp := by
  obtain ⟨_, larger, _, fitted, grown, given, is, -⟩ := public_tcp_add_entries laws memory law sized ran
  obtain ⟨rows, es, counted, read, length, -⟩ := id sized
  obtain ⟨e, here, inUse⟩ := used es read
  refine ⟨fun {_ _} read' here' => ?_, ?_⟩
  · cases Library.ok_inj (read.symm.trans read')
    cases here.symm.trans here'
    obtain ⟨final, now, same⟩ := StackEffect.add_tcp_keeps_used laws memory law sized inUse ran read here
    exact ⟨final, e.icmp, e.abandoned, now, same⟩
  · rw [is]
    rw [slice_getElem?_eq_val] at here
    have inside := (List.getElem?_eq_some_iff.mp here).1
    have larger_ : SameButReports Mem slot ss.tcp.host larger.host := by
      obtain ⟨_, -, longer, -⟩ := grown.storage.rows
      obtain ⟨_, now, -, reads⟩ := longer rows counted
      refine .of_row laws (fun _ => ⟨_, now⟩) ((reads slot).trans (ite_eq_left ?_))
      exact length ▸ inside
    cases given with
    | kept | full => exact larger_
    | @fitted at_ _ _ _ _ free _ fit =>
      have other : slot ≠ at_ := by
        rintro rfl
        obtain ⟨now, readNow, whole⟩ := grown.storage.entries _ read
        obtain ⟨_, again, whether⟩ := StackEffect.tcpSockets_free_iff (at_ := slot) readNow
        obtain ⟨_, there, isFree, -⟩ := whether.mp (Library.ok_inj (again.symm.trans free))
        rw [slice_getElem?_eq_val, whole, List.getElem?_append_left inside, here] at there
        cases there
        exact inUse isFree
      exact larger_.trans (tcpRowFitted_keep memory .trans (agree_same laws)
        (fun run => .of_others laws (TcpTop.refit_others laws run) other) fit)

end StackGlue.Poll
