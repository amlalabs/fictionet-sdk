import StackProofs.Top.Glue.PollEntrySocketArrivalRows
import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Top.Join.SameRowsTake
import TcpLayer.Effect.Tcp.ConnectionLoop
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Effect.Tcp.TakesArrive

/-! TCP ingress facts shared by ICMP reports and transport arrivals. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "Host" => Tcp TM B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem tcp_connection_loop_rows {native other : C} {ends : conn.Ends}
    {count start : Usize} {answer : Option Usize}
    (same : RowsAgree TcpRows native other)
    (run : Tcp.connection_loop Mem native ends count start = ok answer) :
    Tcp.connection_loop Mem other ends count start = ok answer := by
  have skip {i : Usize} (step : TcpEffect.ConnectionSkip Mem native ends i) :
      TcpEffect.ConnectionSkip Mem other ends i := by
    cases step with
    | empty row => exact .empty ((same.row i).symm.trans row)
    | other row found different => exact .other ((same.row i).symm.trans row) found different
  apply (TcpEffect.connection_loop_effect Mem other ends count start answer).2
  have scan := (TcpEffect.connection_loop_effect Mem native ends count start answer).1 run
  cases scan with
  | hit fromStart below before matched =>
    cases matched with
    | found row matchRow =>
      exact .hit fromStart below (fun j fromBound prior => skip (before j fromBound prior))
        (.found ((same.row _).symm.trans row) matchRow)
  | none all => exact .none (fun j fromBound below => skip (all j fromBound below))

/-- The ICMP report looks up the same connection in both row views. -/
theorem tcp_connection_rows {native : Host} {other : C} {ends : conn.Ends} {answer : Option Usize}
    (same : RowsAgree TcpRows native.rows other)
    (run : Tcp.connection Mem native ends = ok answer) :
    Tcp.connection Mem { native with rows := other } ends = ok answer := by
  unfold Tcp.connection at run ⊢
  obtain ⟨_, counted, run⟩ := Library.bind_ok_inv run
  have counted' := same.count.symm.trans counted
  simp only [counted', Std.bind_ok]
  exact tcp_connection_loop_rows same run

/-- Stepping TCP's clock retains both physical row tables. -/
theorem tcp_ingress_clock_rows {native next : Host} {other : C} {now effective : U64}
    (same : RowsAgree TcpRows native.rows other)
    (run : Tcp.step_clock Mem native now = ok (effective, next)) :
    Tcp.step_clock Mem { native with rows := other } now = ok (effective, { next with rows := other }) ∧
      RowsAgree TcpRows next.rows other := by
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at run ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨rfl, same⟩

set_option hygiene false in
/-- Both views run the same row-independent part of parsing an ICMP quote. -/
local macro "replay_quote_read" : tactic => `(tactic|
  (obtain ⟨_, quoteRead, run⟩ := Library.bind_ok_inv run
   rw [quoteRead]
   first
   | rw [Std.bind_ok]
   | simp only [Bool.false_eq_true, ↓reduceIte]
     rw [Std.bind_ok]
   try simp only [uncurry_apply_pair] at run ⊢))

set_option hygiene false in
local macro "report_without_row" : tactic => `(tactic|
  (cases Library.ok_inj run
   exact ⟨other, rfl, same⟩))

/-- The same ICMP quote selects the same connection and produces the same
notice, with the updated row written back through each table's own borrow. -/
theorem tcp_report_ingress_rows (law : RowsLawful TcpRows) {native next : Host} {other : C} {error}
    (same : RowsAgree TcpRows native.rows other)
    (run : Tcp.report Mem native error = ok next) :
    ∃ written, Tcp.report Mem { native with rows := other } error = ok { next with rows := written } ∧
      RowsAgree TcpRows next.rows written := by
  rw [TcpEffect.Tcp.report_eq] at run ⊢
  split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
  · report_without_row
  · replay_quote_read
    split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
    · report_without_row
    · replay_quote_read
      split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
      · report_without_row
      · replay_quote_read
        replay_quote_read
        replay_quote_read
        split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
        · report_without_row
        · replay_quote_read
          split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
          · report_without_row
          · obtain ⟨⟨_, _⟩, quoteLength, run⟩ := Library.bind_ok_inv run
            rw [quoteLength, Std.bind_ok, uncurry_apply_pair]
            repeat replay_quote_read
            obtain ⟨index, looked, run⟩ := Library.bind_ok_inv run
            have looked' := tcp_connection_rows (native := { native with too_big := none }) same looked
            rw [looked', Std.bind_ok]
            cases index with
            | none => report_without_row
            | some index =>
              dsimp only at run ⊢
              replay_quote_read
              obtain ⟨⟨value, write⟩, borrowed, run⟩ := Library.bind_ok_inv run
              obtain ⟨_, _, writeOther, read, readOther, writes⟩ := same.borrow law index
              cases Library.ok_inj (borrowed.symm.trans read)
              rw [readOther, Std.bind_ok, uncurry_apply_pair]
              cases value with
              | none =>
                cases Library.ok_inj run
                exact ⟨_, rfl, writes⟩
              | some _ =>
                dsimp only at run ⊢
                replay_quote_read
                replay_quote_read
                replay_quote_read
                obtain ⟨⟨_, _⟩, errorEffect, run⟩ := Library.bind_ok_inv run
                rw [errorEffect, Std.bind_ok, uncurry_apply_pair]
                repeat replay_quote_read
                split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte] <;> (cases Library.ok_inj run; exact ⟨_, rfl, writes _⟩)

/-- Row congruence for the TCP transport segment entry with the run's MTU. -/
def TcpTakeRows (memory : sockets.TcpMemory TM TE B G C O) : Prop :=
  let mem := memory.fictionet_layer_tcpmemoryMemoryInst
  let rowOps := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  ∀ {native next : Host} {other : C} {network bytes syns ce now mtu answer},
    RowsAgree rowOps native.rows other →
    Tcp.take_with_mtu mem native network bytes syns ce now mtu = ok (answer, next) →
    ∃ written, Tcp.take_with_mtu mem { native with rows := other } network bytes syns ce now mtu =
      ok (answer, { next with rows := written }) ∧ RowsAgree rowOps next.rows written

set_option hygiene false in
local macro "replay_arrival_clock" : tactic => `(tactic|
  (obtain ⟨⟨_, _⟩, stepped, run⟩ := Library.bind_ok_inv run
   obtain ⟨stepped', kept⟩ := tcp_ingress_clock_rows same stepped
   rw [stepped', Std.bind_ok, uncurry_apply_pair]))

/-- Reassemble TCP ingress from its transport input, error report, and clock steps. -/
theorem tcp_arrival_rows_of_take (law : RowsLawful TcpRows) (take : TcpTakeRows tcp) : TcpArrivalRows tcp := by
  intro native next other answer now record same run
  cases record with
  | ProbeDue =>
    rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at run ⊢
    dsimp only at run ⊢
    replay_arrival_clock
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, kept⟩
  | Upward record =>
    cases record with
    | Error =>
      rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at run ⊢
      dsimp only at run ⊢
      replay_arrival_clock
      obtain ⟨_, reported, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨written, reported', kept⟩ := tcp_report_ingress_rows law kept reported
      exact ⟨written, by rw [reported', Std.bind_ok], kept⟩
    | Transport protocol packet =>
      change (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Mem).arrive
        native now (.Upward (.Transport protocol packet)) = _ at run
      change ∃ written, (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple Mem).arrive
        { native with rows := other } now (.Upward (.Transport protocol packet)) = _ ∧ _
      rw [TcpEffect.Tcp.takes_arrive_transport_eq] at run ⊢
      cases delivery : packet.delivery with
      | Broadcast | Multicast =>
        rw [delivery] at run
        dsimp only at run ⊢
        replay_arrival_clock
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact ⟨other, rfl, kept⟩
      | Unicast =>
        rw [delivery] at run
        dsimp only at run ⊢
        replay_quote_read
        split at run <;> rename_i branch <;> simp only [branch, ↓reduceIte]
        · replay_arrival_clock
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact ⟨other, rfl, kept⟩
        · repeat replay_quote_read
          obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          obtain ⟨written, taken', kept⟩ := take same taken
          exact ⟨written, by rw [taken', Std.bind_ok, uncurry_apply_pair]; simp only [Bool.false_eq_true, ↓reduceIte], kept⟩

/-- The native TCP arrival entry preserves row agreement for every record. -/
theorem tcp_arrival_rows_with_storage (law : RowsLawful TcpRows) : TcpArrivalRows tcp :=
  tcp_arrival_rows_of_take law (fun same run => TcpLayerTopJoin.tcp_take_same_rows law same run)

#print axioms tcp_connection_rows
#print axioms tcp_ingress_clock_rows
#print axioms tcp_report_ingress_rows
#print axioms tcp_arrival_rows_of_take
#print axioms tcp_arrival_rows_with_storage

end StackGlue.Poll
