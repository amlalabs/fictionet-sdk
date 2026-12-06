import FictionetLayerTcp.Groups.user_Conn_receive_read
import TcpLayer.Effect.Stream.CallsSet
import TcpLayer.Effect.Stream.NamedMut
import Library

/-! A call advances the clock and acts on the currently named row.
`calls_call_effect` is the only proof that unfolds the translated call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open fictionet_interface_streams (Call Called)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

/-- The command on a row whose clock has already advanced. -/
def streamCommand (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn)
    (call : Call Unit) : Result (conn.Conn Bf Rn × core.result.Result Unit user.CallError) :=
  match call with
  | .Send count _ => do
    let size ← lift (UScalar.cast .Usize count)
    let (reply, updated) ← user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row size false
    ok (updated, reply)
  | .Receive count => do
    let available ← lift (UScalar.cast .U64 row.recv_buffer.len)
    if count > available then ok (row, .Err .InsufficientResources) else
      let size ← lift (UScalar.cast .Usize count)
      let (reply, updated) ← user.Conn.receive_read
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row size
      ok (updated, reply)
  | .Close => do
    let (reply, updated) ← user.Conn.close
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    ok (updated, reply)
  | .Abort => do
    let (reply, updated) ← user.Conn.abort
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    ok (updated, reply)

def streamCallAnswer (reply : core.result.Result Unit user.CallError) : Called (Call Unit) user.CallError :=
  match reply with
  | .Ok _ => .Taken
  | .Err reason => .Refused reason

def streamCallHost (pending : Bool) (s : Tcp M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow :=
  if pending then { s with reports_owed := true } else s

private theorem stream_call_host_eq (pending : Bool) (s : Tcp M Bf Rn Rw Ow) :
    (if pending then ok { s with reports_owed := true } else ok s) = ok (streamCallHost pending s) := by
  cases pending <;> rfl

inductive CallsCallRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : fictionet_core.Time) (slot : fictionet_interface_streams.tcp.TcpName) (call : Call Unit) :
    Called (Call Unit) user.CallError → Tcp M Bf Rn Rw Ow → Prop
  | gone {clock working restore} (time : Tcp.step_clock mem s now = ok (clock, working))
      (named : stream.Tcp.named_mut mem working slot = ok (none, restore)) :
      CallsCallRun mem s now slot call (.Gone .ConnectionDoesNotExist) (restore none)
  | handled {clock working row restore updated reply}
      (time : Tcp.step_clock mem s now = ok (clock, working))
      (named : stream.Tcp.named_mut mem working slot = ok (some row, restore))
      (command : streamCommand mem (clockedStreamRow clock row) call = ok (updated, reply)) :
      CallsCallRun mem s now slot call (streamCallAnswer reply)
        (streamCallHost updated.reports.pending (restore (some updated)))

theorem calls_call_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : fictionet_core.Time) (slot : fictionet_interface_streams.tcp.TcpName) (call : Call Unit)
    (answer : Called (Call Unit) user.CallError) (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.call
      mem s now slot call = ok (answer, s') ↔ CallsCallRun mem s now slot call answer s' := by
  unfold Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.call
  constructor
  · intro run
    obtain ⟨⟨clock, working⟩, time, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨found, restore⟩, named, run⟩ := Library.bind_ok_inv run
    dsimp only at run
    cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .gone (time := time) (named := named)
    | some row =>
      have live := (named_mut_live named).left
      cases state : row.incarnation.state
      case Closed => exact False.elim (live state)
      all_goals
        simp only [state, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
        rw [← state, clocked_stream_now, bind_ok] at run
        obtain ⟨⟨updated, reply⟩, command, final⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair, stream_call_host_eq, bind_ok] at final
        cases reply <;>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj final <;>
          exact .handled (time := time) (named := named) (command := command)
  · intro run
    match run with
    | .gone (restore := _) (time := time) (named := named) => simp only [time, named, bind_ok, uncurry_apply_pair]
    | .handled (clock := clock) (row := row) (restore := restore) (updated := _) (reply := reply)
        (time := time) (named := named) (command := command) =>
      have live := (named_mut_live named).left
      simp only [time, named, bind_ok, uncurry_apply_pair]
      cases state : row.incarnation.state
      case Closed => exact False.elim (live state)
      all_goals
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [← state, clocked_stream_now, bind_ok]
        change (do
          let (updated, outcome) ← streamCommand mem (clockedStreamRow clock row) call
          let after ← (if updated.reports.pending then
              ok { restore (some updated) with reports_owed := true }
            else ok (restore (some updated)))
          match outcome with
          | .Ok _ => ok ((Called.Taken : Called (Call Unit) user.CallError), after)
          | .Err reason => ok ((Called.Refused reason : Called (Call Unit) user.CallError), after)) = _
        simp only [command, stream_call_host_eq]
        cases reply <;> simp only [Std.bind_tc_ok, streamCallAnswer]

end TcpEffect
