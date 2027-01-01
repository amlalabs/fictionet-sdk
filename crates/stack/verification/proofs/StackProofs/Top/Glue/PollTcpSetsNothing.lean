import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The calls on a TCP socket that set no option

`close`, `abort`, `remove`, `release`, the calls on the data, and a refused `set_options` make no SET. Of these only `remove`
and `release` bring a row memory: that of the socket gets memory without a place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

/-- The call is no SET, and memory that it brings has no place and is for one of the rows `settles`. -/
def PlainCall (settles : Usize → Prop) : TcpSettleCall → Prop
  | .inl (.Set _ _, _) => False
  | .inr (.inl (at_, some memory)) => settles at_ ∧ ¬ memory.HasMemory
  | _ => True

/-- Every host call of the run is plain. -/
def PlainCalls (settles : Usize → Prop) (run : Result HostCalls) : Prop :=
  ∀ calls, run = ok calls → ∀ c ∈ calls, PlainCall settles c.1

/-- No host call of the run is a SET. -/
def SetsNothing (run : Result HostCalls) : Prop :=
  ∀ calls, run = ok calls → ∀ c ∈ calls, ∀ nm setting data, c.1 ≠ .inl (.Set nm setting, data)

theorem PlainCalls.sets_nothing {settles : Usize → Prop} {run : Result HostCalls} (plain : PlainCalls settles run) :
    SetsNothing run := fun calls ran c mem nm setting data is => by
  have := plain calls ran c mem
  rwa [is] at this

private theorem PlainCalls.bind {settles : Usize → Prop} {α : Type} {first : Result α} {next : α → Result HostCalls}
    (each : ∀ a, first = ok a → PlainCalls settles (next a)) : PlainCalls settles (first >>= next) := fun calls run =>
  let ⟨a, ran, run⟩ := Library.bind_ok_inv run
  each a ran calls run

private theorem PlainCalls.done {settles : Usize → Prop} {calls : HostCalls} (plain : ∀ c ∈ calls, PlainCall settles c.1) :
    PlainCalls settles (ok calls) := fun _ same => Library.ok_inj same ▸ plain

/-- Follows every path of the run, and reads the calls at its end. -/
local macro "each_path" : tactic => `(tactic|
  (repeat' first
    | refine .bind fun _ _ => ?_
    | refine .done ?_
    | split
   all_goals simp [PlainCall]))

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {ts : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} {slot count : Usize} {data : Slice U8}
  {settles : Usize → Prop}

private theorem TcpClearCall.plain (settled : tcp.AT_OPEN = ok true → settles slot) {c : TcpSettleCall × TcpSettleAnswer}
    (clear : TcpClearCall tcp slot c) : PlainCall settles c.1 := by
  cases clear with
  | pull => trivial
  | back gives => exact ⟨settled gives, StackEffect.noPlaces_bare⟩

private theorem tcpAbortAtCall_plain {call : TcpSettleCall × TcpSettleAnswer}
    (asked : tcpAbortAtCall tcp ts.host ts.now slot = ok call) : PlainCall settles call.1 := by
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  cases Library.ok_inj asked
  trivial

theorem tcpAbortCalls_plain : PlainCalls settles (tcpAbortCalls tcp ts handle) := by
  unfold tcpAbortCalls
  refine .bind fun _ _ => ?_
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  · refine .bind fun _ _ => ?_
    refine .bind fun _ asked => ?_
    exact .done fun _ mem => List.mem_singleton.mp mem ▸ tcpAbortAtCall_plain asked

theorem tcpCloseCalls_plain : PlainCalls settles (tcpCloseCalls tcp ts handle) := by
  unfold tcpCloseCalls
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  · refine .bind fun _ _ => ?_
    refine .bind fun _ asked => .done fun _ mem => ?_
    obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
    obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
    cases Library.ok_inj asked
    cases List.mem_singleton.mp mem
    trivial

theorem tcpConsumeCalls_plain : PlainCalls settles (tcpConsumeCalls tcp ts handle count) := by
  unfold tcpConsumeCalls
  each_path

theorem tcpRecvSliceCalls_plain : PlainCalls settles (tcpRecvSliceCalls tcp laws ts handle data) := by
  unfold tcpRecvSliceCalls tcpReadIntoCalls
  each_path

theorem tcpSendSliceCalls_plain : PlainCalls settles (tcpSendSliceCalls tcp ts handle data) := by
  unfold tcpSendSliceCalls tcpWriteCalls
  each_path

theorem tcpSendWrittenCalls_plain : PlainCalls settles (tcpSendWrittenCalls tcp laws ts handle count) := by
  unfold tcpSendWrittenCalls
  each_path

variable (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entries

private theorem tcpRemoveCalls_plain (settled : tcp.AT_OPEN = ok true → settles slot) :
    PlainCalls settles (tcpRemoveCalls tcp ts slot) := by
  unfold tcpRemoveCalls tcpFreeIfSettledCalls
  refine .bind fun _ asked => .bind fun _ _ => .bind fun left _ => .bind fun rest freed => .done ?_
  obtain ⟨pulls, named, freed⟩ := Library.bind_ok_inv freed
  obtain ⟨_, pulled, freed⟩ := Library.bind_ok_inv freed
  obtain ⟨_, gave, freed⟩ := Library.bind_ok_inv freed
  obtain ⟨_, _, freed⟩ := Library.bind_ok_inv freed
  cases Library.ok_inj freed
  obtain ⟨_, _, read, _⟩ := entries left.entries
  have pull := (tcp_pull_reports_entries entries pulled named read).2.2.2.2.1
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  rintro c (rfl | mem | mem | rfl)
  · exact tcpAbortAtCall_plain asked
  · obtain ⟨_, rfl⟩ := pull c mem
    trivial
  · exact (tcpGiveBackCalls_clear gave c mem).1.plain settled
  · trivial

omit entries in
/-- The row that a call goes on with is the one of its handle. -/
private theorem row_continues {found : core.result.Result Usize sockets.InvalidHandle}
    (goes : core.result.Result.Insts.CoreOpsTry.branch found = ok (.Continue slot)) : found = .Ok slot := by
  cases found with
  | Ok _ => cases Library.ok_inj goes; rfl
  | Err _ => cases Library.ok_inj goes

theorem tcpRemoveTcpCalls_plain : PlainCalls (fun at_ => tcp.AT_OPEN = ok true ∧
    sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_)) (tcpRemoveTcpCalls tcp ts handle) := by
  unfold tcpRemoveTcpCalls
  refine .bind fun _ row => ?_
  refine .bind fun _ goes => ?_
  split
  · exact .done (by simp)
  · exact tcpRemoveCalls_plain entries fun gives => ⟨gives, row_continues goes ▸ row⟩

theorem tcpReleaseTcpCalls_plain : PlainCalls (fun at_ => tcp.AT_OPEN = ok true ∧
    sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok at_)) (tcpReleaseTcpCalls tcp ts handle) := by
  unfold tcpReleaseTcpCalls tcpReleaseCalls
  refine .bind fun _ row => ?_
  refine .bind fun _ goes => ?_
  split
  · exact .done (by simp)
  have settled (gives : tcp.AT_OPEN = ok true) := And.intro gives (row_continues goes ▸ row)
  refine .bind fun _ _ => ?_
  split
  · exact tcpRemoveCalls_plain entries settled
  refine .bind fun _ _ => ?_
  split
  · refine .bind fun _ gave => .done fun c mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · trivial
    · exact (tcpGiveBackCalls_clear gave c mem).1.plain settled
  refine .bind fun rest removed => .done fun c mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · trivial
  · exact tcpRemoveCalls_plain entries settled rest removed c mem

/-- `set_options` refused by the table made no host call. -/
theorem tcpSetOptionsCalls_refused {options : sockets.tcp.TcpOptions} {e : sockets.tcp.OptionsError}
    {next : sockets.tcp.TcpSockets TM TE B G C O}
    (ran : sockets.tcp.TcpSockets.set_options tcp ts handle options = ok (.Err e, next)) :
    tcpSetOptionsCalls tcp ts handle options = ok [] := by
  rcases tcpEntryAt_or_refused entries ts handle with refused | ⟨_, _, at_⟩
  · simp only [tcpSetOptionsCalls, refused, Std.bind_ok]
  · rcases tcpSockets_set_options_err_spec ran with ⟨-, refused⟩ | ⟨-, zero⟩
    · simp only [tcpSetOptionsCalls, refused, Std.bind_ok]
    · simp only [tcpSetOptionsCalls, at_.selected, zero, Std.bind_ok, ↓reduceIte]

end StackGlue.Poll
