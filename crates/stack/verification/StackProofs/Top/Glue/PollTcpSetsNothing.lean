import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicTcpReportReads
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanConsume
import StackProofs.Top.Glue.PollTcpTableRanRecvSlice
import StackProofs.Top.Glue.PollTcpTableRanSendSlice
import StackProofs.Top.Glue.PollTcpTableRanSendWritten
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The calls on a TCP socket that set no option

`close`, `abort`, `remove`, `release`, the calls on the data, and a refused `set_options` make no SET. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

/-- No host call of the run is a SET. -/
def SetsNothing (run : Result HostCalls) : Prop :=
  ∀ calls, run = ok calls → ∀ c ∈ calls, ∀ nm setting data, c.1 ≠ .inl (.Set nm setting, data)

private theorem SetsNothing.bind {α : Type} {first : Result α} {next : α → Result HostCalls}
    (each : ∀ a, first = ok a → SetsNothing (next a)) : SetsNothing (first >>= next) := fun calls run =>
  let ⟨a, ran, run⟩ := Library.bind_ok_inv run
  each a ran calls run

private theorem SetsNothing.done {calls : HostCalls}
    (none_ : ∀ c ∈ calls, ∀ nm setting data, c.1 ≠ .inl (.Set nm setting, data)) : SetsNothing (ok calls) :=
  fun _ same => Library.ok_inj same ▸ none_

/-- Follows every path of the run, and reads the calls at its end. -/
local macro "each_path" : tactic => `(tactic|
  (repeat' first
    | refine .bind fun _ _ => ?_
    | refine .done ?_
    | split
   all_goals simp))

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {ts : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle} {slot count : Usize} {data : Slice U8}

private theorem tcpAbortAtCall_not_set {call : TcpSettleCall × TcpSettleAnswer}
    (asked : tcpAbortAtCall tcp ts.host ts.now slot = ok call) (nm setting data) :
    call.1 ≠ .inl (.Set nm setting, data) := by
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
  cases Library.ok_inj asked
  exact nofun

theorem tcpAbortCalls_set_nothing : SetsNothing (tcpAbortCalls tcp ts handle) := by
  unfold tcpAbortCalls
  refine .bind fun _ _ => ?_
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  · refine .bind fun _ _ => ?_
    refine .bind fun _ asked => ?_
    exact .done fun _ mem => List.mem_singleton.mp mem ▸ tcpAbortAtCall_not_set asked

theorem tcpCloseCalls_set_nothing : SetsNothing (tcpCloseCalls tcp ts handle) := by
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
    exact nofun

theorem tcpConsumeCalls_set_nothing : SetsNothing (tcpConsumeCalls tcp ts handle count) := by
  unfold tcpConsumeCalls
  each_path

theorem tcpRecvSliceCalls_set_nothing : SetsNothing (tcpRecvSliceCalls tcp laws ts handle data) := by
  unfold tcpRecvSliceCalls tcpReadIntoCalls
  each_path

theorem tcpSendSliceCalls_set_nothing : SetsNothing (tcpSendSliceCalls tcp ts handle data) := by
  unfold tcpSendSliceCalls tcpWriteCalls
  each_path

theorem tcpSendWrittenCalls_set_nothing : SetsNothing (tcpSendWrittenCalls tcp laws ts handle count) := by
  unfold tcpSendWrittenCalls
  each_path

variable (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entries

private theorem tcpRemoveCalls_set_nothing : SetsNothing (tcpRemoveCalls tcp ts slot) := by
  unfold tcpRemoveCalls tcpFreeIfSettledCalls
  refine .bind fun _ asked => .bind fun _ _ => .bind fun left _ => .bind fun rest freed => .done ?_
  obtain ⟨pulls, named, freed⟩ := Library.bind_ok_inv freed
  obtain ⟨_, pulled, freed⟩ := Library.bind_ok_inv freed
  obtain ⟨_, _, freed⟩ := Library.bind_ok_inv freed
  cases Library.ok_inj freed
  obtain ⟨_, _, read, _⟩ := entries left.entries
  have pull := (tcp_pull_reports_entries entries pulled named read).2.2.2.2.1
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  rintro c (rfl | mem | rfl)
  · exact tcpAbortAtCall_not_set asked
  · obtain ⟨_, rfl⟩ := pull c mem
    exact nofun
  · exact nofun

theorem tcpRemoveTcpCalls_set_nothing : SetsNothing (tcpRemoveTcpCalls tcp ts handle) := by
  unfold tcpRemoveTcpCalls
  refine .bind fun _ _ => ?_
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  · exact tcpRemoveCalls_set_nothing entries

theorem tcpReleaseTcpCalls_set_nothing : SetsNothing (tcpReleaseTcpCalls tcp ts handle) := by
  unfold tcpReleaseTcpCalls tcpReleaseCalls
  refine .bind fun _ _ => ?_
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  refine .bind fun _ _ => ?_
  split
  · exact tcpRemoveCalls_set_nothing entries
  refine .bind fun _ _ => ?_
  split
  · exact .done (by simp)
  refine .bind fun rest removed => .done fun c mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact nofun
  · exact tcpRemoveCalls_set_nothing entries rest removed c mem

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
