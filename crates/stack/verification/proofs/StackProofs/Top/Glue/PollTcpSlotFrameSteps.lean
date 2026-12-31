import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable
import StackProofs.Top.Glue.PollTcpRowSteps

/-! # A call on one socket keeps what a room of another rests on

Each step keeps the entry of another place, its marks and its row to SEND (`tcpSlotFrame_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {slot at_ : Usize}

local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- One entry was lent and written. -/
theorem tcp_entry_lent_written (law : SliceLawful EntriesRef EntriesMut) {before after : TE} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {next : Option sockets.TcpEntry}
    (lent : (EntriesMut).as_mut before = ok (es, back)) (wrote : after = back (es.set_opt at_ next)) :
    (EntriesRef).as_ref before = ok es ∧ (EntriesRef).as_ref after = ok (es.set_opt at_ next) := by
  obtain ⟨_, _, read, lent', kept⟩ := law before
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
  exact ⟨read, wrote ▸ kept _ (by simp [Slice.length])⟩

/-- A write of one entry leaves the entry of another place. -/
theorem tcp_entry_elsewhere (law : SliceLawful EntriesRef EntriesMut) {before after : TE} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {next : Option sockets.TcpEntry}
    (lent : (EntriesMut).as_mut before = ok (es, back))
    (wrote : after = back (es.set_opt at_ next)) (other : slot ≠ at_) :
    ∃ es', (EntriesRef).as_ref before = ok es ∧ (EntriesRef).as_ref after = ok es' ∧ es'[slot]? = es[slot]? := by
  have ⟨read, now⟩ := tcp_entry_lent_written law lent wrote
  refine ⟨_, read, now, ?_⟩
  cases next with
  | none => exact slice_set_opt_none_getElem? ..
  | some e => exact slice_set_opt_some_getElem?_ne es at_ slot e other.symm

section

variable {H : Tcp TM B G C O → Tcp TM B G C O → Prop} {host next : Tcp TM B G C O} (memory : TcpMemoryLaws tcp)
  (trans : ∀ {a b c}, H a b → H b c → H a c)
  (agree : ∀ {host : Tcp TM B G C O} {rows},
    RowsAgree tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows host.rows →
      H host { host with rows })
  (refitted : ∀ {a b did replacement}, Tcp.refit tcp.fictionet_layer_tcpmemoryMemoryInst a at_ replacement = ok (did, b) →
    H a b)
include memory trans agree refitted

/-- A row that gets memory: the storage gives it and leaves the rows, then TCP takes it. -/
theorem tcpRowFitted_keep {places found} (fit : StackEffect.TcpRowFitted tcp host at_ places found next) : H host next := by
  obtain ⟨_, _, brought, same, -⟩ := memory.rowMemory host.rows places
  cases fit with
  | refused refused => cases Library.ok_pair_inj (refused.symm.trans brought) |>.2; exact agree same
  | fits given refit => cases Library.ok_pair_inj (given.symm.trans brought) |>.2; exact trans (agree same) (refitted refit)

/-- A row that is settled: with memory of no place where a row takes its memory at an open. -/
theorem tcpSettled_keep (settled : ∀ {a b did}, Tcp.settle TcpMem a at_ = ok (did, b) → H a b) {did}
    (ran : StackEffect.TcpSettled tcp host at_ did next) : H host next := by
  obtain ⟨_, _, brought, same, -⟩ := memory.rowMemory host.rows .NONE
  cases ran with
  | keeps _ settle => exact settled settle
  | refused _ refused settle =>
    cases Library.ok_pair_inj (refused.symm.trans brought) |>.2; exact trans (agree same) (settled settle)
  | gives _ given refit =>
    cases Library.ok_pair_inj (given.symm.trans brought) |>.2; exact trans (agree same) (refitted refit)

end

/-- `TcpSlotFrame` of another place stands over each step. -/
theorem tcpSlotFrame_steps (laws : TcpStorageLaws TcpMem) (memory : TcpMemoryLaws tcp)
    (law : SliceLawful EntriesRef EntriesMut) (other : slot ≠ at_) :
    TcpStepsKeep tcp at_ fun before after => TcpSlotFrame tcp slot before after where
  refl := .refl slot
  trans := .trans
  pulled := tcpSockets_pull_reports_frame laws law slot
  asked step same marks := by
    refine .of_host ?_ same marks.epoch marks.given.trans marks.touched
    cases step with
    | @called _ call _ row ran => cases call <;> cases row <;> exact tcpHostCall_other laws (by exact other) ran
    | aborted ran => exact tcpAbortAt_other laws other ran
    | settled ran =>
      exact tcpSettled_keep (H := fun a b => TcpRowSendKept TcpMem slot a b) memory .trans .of_agree (tcpRefit_other laws other)
        (tcpSettle_other laws other) ran
  wrote lent stored host marks := by
    refine ⟨⟨fun _ e read here => ?_, marks.epoch, marks.given.trans, marks.touched⟩, .of_rows (congrArg (·.rows) host)⟩
    obtain ⟨es, read', now, same⟩ := tcp_entry_elsewhere law lent stored other
    cases Library.ok_inj (read.symm.trans read')
    exact ⟨es, e, now, same.trans here, rfl, rfl, rfl, rfl⟩

end StackGlue.Poll
