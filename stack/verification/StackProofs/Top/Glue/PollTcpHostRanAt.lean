import StackProofs.Top.Glue.PollTcpHostRanRelated
import LayerOnTime

/-! # The host calls of one step of a poll, at the time of the poll

`TcpHostRanAt` is `TcpHostRan` with the time of every call named: each is made at `T`. A settlement of a
closed place takes no time, so it is a call at `T` like any other. `rows` and `room` are native write
backs, as in `TcpHostRan`. TCP is read through its release
theorem alone (`tcp_meets_open_resolution_with_settle`): the clause of a host call says its events are at
the clock of the call and miss no deadline, so the log after the calls is the log before them grown on
the clock at `T` (`Stamped`). -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle OpensWithin tcpHostApiWithSettleOn)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {TM B G C O : Type}

/-- Host calls at the time `T`, in order, with what TCP answered. `rows` is a native write back that
reads the same. -/
inductive TcpHostRanAt (mem : fictionet_layer_tcp.memory.Memory TM B G C O)
    (laws : TcpLayerTopInv.TcpStorageLaws mem) (deviceMtu : U32) (opens : Usize → Prop) (T : U64) :
    fictionet_layer_tcp.Tcp TM B G C O → List (TcpSettleCall × TcpSettleAnswer) →
      fictionet_layer_tcp.Tcp TM B G C O → Prop where
  | nil (host : fictionet_layer_tcp.Tcp TM B G C O) : TcpHostRanAt mem laws deviceMtu opens T host [] host
  | call {host next last : fictionet_layer_tcp.Tcp TM B G C O} {question : TcpSettleCall}
      {answer : TcpSettleAnswer} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (admitted : (tcpHostApiWithSettleOn mem deviceMtu).admits host question)
      (within : OpensWithin opens question)
      (ran : (tcpHostApiWithSettleOn mem deviceMtu).call host T question = ok (answer, next))
      (rest : TcpHostRanAt mem laws deviceMtu opens T next more last) :
      TcpHostRanAt mem laws deviceMtu opens T host ((question, answer) :: more) last
  | rows {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows host.rows)
      (rest : TcpHostRanAt mem laws deviceMtu opens T { host with rows } more last) :
      TcpHostRanAt mem laws deviceMtu opens T host more last
  | room {host last : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {more : List (TcpSettleCall × TcpSettleAnswer)}
      (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws host rows)
      (rest : TcpHostRanAt mem laws deviceMtu opens T { host with rows } more last) :
      TcpHostRanAt mem laws deviceMtu opens T host more last

variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem}
  {deviceMtu : U32} {opens : Usize → Prop} {T : U64}

/-- They are host calls. -/
theorem TcpHostRanAt.ran {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (at_ : TcpHostRanAt mem laws deviceMtu opens T host calls last) : TcpHostRan mem laws deviceMtu opens host calls last := by
  induction at_ with
  | nil host => exact .nil host
  | call admitted within ran _ ih => exact .call admitted within ran ih
  | rows same _ ih => exact .rows same ih
  | room held _ ih => exact .room held ih

theorem TcpHostRanAt.trans {host middle last : fictionet_layer_tcp.Tcp TM B G C O}
    {one two : List (TcpSettleCall × TcpSettleAnswer)} (first : TcpHostRanAt mem laws deviceMtu opens T host one middle)
    (then_ : TcpHostRanAt mem laws deviceMtu opens T middle two last) :
    TcpHostRanAt mem laws deviceMtu opens T host (one ++ two) last := by
  induction first with
  | nil _ => exact then_
  | call admitted within ran _ ih => exact .call admitted within ran (ih then_)
  | rows same _ ih => exact .rows same (ih then_)
  | room held _ ih => exact .room held (ih then_)

/-- The relation after the calls, with a log that went on from `from_` on the clock at `T`. -/
theorem TcpHostRanAt.related {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {host last : fictionet_layer_tcp.Tcp TM B G C O}
    {calls : List (TcpSettleCall × TcpSettleAnswer)} (ran : TcpHostRanAt mem laws deviceMtu opens T host calls last)
    {from_ log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events)
    (so_far : Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ T log) :
    ∃ steps, TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu last (log ++ steps)
        (events ++ tcpHostEvents calls) ∧
      Stamped (TcpLayerTopJoin.openResolutionFormWithSettle config deviceMtu key cookieKey) from_ T (log ++ steps) := by
  induction ran generalizing log events with
  | nil host => exact ⟨[], by simpa [tcpHostEvents] using live, by simpa using so_far⟩
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, es, native, after, timed, kept⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call T _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    obtain ⟨steps, done, stamped⟩ := ih after (so_far.grow timed kept)
    exact ⟨es ++ steps, by simpa [tcpHostEvents, List.append_assoc] using done,
      by simpa only [List.append_assoc] using stamped⟩
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live) so_far
  | room held _ ih => exact ih (live.of_rowsHeld held) so_far

#print axioms TcpHostRanAt.related

end StackGlue.Poll
