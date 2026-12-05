module

public import ByteStreamProofs.Lemmas.PipeKept
public import SourceRefines

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_codec.machine
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

theorem command_room_total {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Ends B N) (endpoint : Bool)
    (storage : Storage view limits pipe) :
    ∃ room, Ends.command_room inst pipe endpoint = ok room := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  cases endpoint
  · obtain ⟨room, call, _⟩ := BuffersProofs.room_spec inst firstRep
    simp [Ends.command_room, Ends.room, from_bool, cast_false, lift, ways, pair_index_first, call]
  · obtain ⟨room, call, _⟩ := BuffersProofs.room_spec inst secondRep
    simp [Ends.command_room, Ends.room, from_bool, cast_true, lift, ways, pair_index_second, call]

/-- Select one of the two translated loops. First and Second are erased
newtypes in the translation; the endpoint still chooses its actual body. -/
def commandBody {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (source : Source I (Command B))
    (endpoint : Bool) (pipe : Ends B N) (input : I) (did : Bool) (remaining : Usize) :=
  if endpoint then Ends.command_second_loop.body
    inst source pipe input did remaining
  else Ends.command_first_loop.body
    inst source pipe input did remaining

def commandLoop {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (source : Source I (Command B))
    (endpoint : Bool) (pipe : Ends B N) (input : I) (did : Bool) (remaining : Usize) :=
  if endpoint then Ends.command_second_loop
    inst source pipe input did remaining
  else Ends.command_first_loop
    inst source pipe input did remaining

theorem command_loop_done {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (source : Source I (Command B))
    (endpoint : Bool) (pipe next : Ends B N) (input nextInput : I)
    (did nextDid : Bool) (remaining : Usize)
    (body : commandBody inst source endpoint pipe input did remaining =
      ok (.done (next, nextInput, nextDid))) :
    commandLoop inst source endpoint pipe input did remaining = ok (next, nextInput, nextDid) := by
  cases endpoint
  · simp only [commandLoop, commandBody, Bool.false_eq_true, ite_false] at *
    unfold Ends.command_first_loop
    rw [Std.loop]
    dsimp only
    rw [body, bind_ok]
  · simp only [commandLoop, commandBody, ite_true] at *
    unfold Ends.command_second_loop
    rw [Std.loop]
    dsimp only
    rw [body, bind_ok]

theorem command_loop_next {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (source : Source I (Command B))
    (endpoint : Bool) (pipe next : Ends B N) (input nextInput : I)
    (did nextDid : Bool) (remaining rest : Usize)
    (body : commandBody inst source endpoint pipe input did remaining =
      ok (.cont (next, nextInput, nextDid, rest))) :
    commandLoop inst source endpoint pipe input did remaining =
      commandLoop inst source endpoint next nextInput nextDid rest := by
  cases endpoint
  · simp only [commandLoop, commandBody, Bool.false_eq_true, ite_false] at *
    unfold Ends.command_first_loop
    rw [Std.loop]
    dsimp only
    rw [body, bind_ok]
  · simp only [commandLoop, commandBody, ite_true] at *
    unfold Ends.command_second_loop
    rw [Std.loop]
    dsimp only
    rw [body, bind_ok]

/-- One command iteration, including the visible invalid-input failure
path, returns normally and consumes exactly one unit of the batch. -/
theorem command_body_take {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (source : Source I (Command B))
    {limits : ByteStream.Ownership.Limits} (endpoint : Bool) (pipe : Ends B N)
    (input nextInput : I) (did : Bool) (remaining rest : Usize) (command : Command B)
    (storage : Storage view limits pipe) (positive : remaining > 0#usize)
    (subtract : remaining - 1#usize = ok rest)
    (room : Ends.command_room inst pipe endpoint = ok true)
    (pulled : source.next input = ok (some command, nextInput)) :
    ∃ next, commandBody inst source endpoint pipe input did remaining =
      ok (.cont (next, nextInput, true, rest)) ∧ Storage view limits next := by
  obtain ⟨result, middle, taken, bounded⟩ := take_storage inst view law pipe endpoint command storage
  cases result with
  | Ok value =>
    refine ⟨middle, ?_, bounded⟩
    cases endpoint <;> simp [commandBody,
      Ends.command_first_loop.body,
      Ends.command_second_loop.body,
      positive, room, pulled, taken, subtract]
  | Err returned =>
    obtain ⟨next, failed, finalBound⟩ := fail_storage inst view { middle with invalid_input := true } ⟨3#u64⟩ bounded
    refine ⟨next, ?_, finalBound⟩
    cases endpoint <;> simp [commandBody,
      Ends.command_first_loop.body,
      Ends.command_second_loop.body,
      positive, room, pulled, taken, failed, subtract]

/-- The real loop returns for every lawful source, consumes an ordered
prefix of at most the remaining batch, and preserves its storage limits.
The busy flag records consumption, including rejected late or oversized
commands which caused the explicit failure path. -/
theorem command_loop_storage {B I X : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (source : Source I (Command B))
    (outlet : Machines.Outlet X (Command B)) (related : I → X → Prop)
    (sourceLaw : Machines.SourceRefines source outlet related)
    {limits : ByteStream.Ownership.Limits} (endpoint : Bool) :
    ∀ n (remaining : Usize), remaining.val = n →
      ∀ (pipe : Ends B N) (input : I) (abstract : X) (did : Bool),
      Storage view limits pipe → related input abstract →
      ∃ next nextInput nextAbstract nextDid commands,
        commandLoop inst source endpoint pipe input did remaining = ok (next, nextInput, nextDid) ∧
        Storage view limits next ∧ related nextInput nextAbstract ∧
        Machines.Gives outlet.give abstract commands nextAbstract ∧ commands.length ≤ n ∧
        (nextDid = true ↔ did = true ∨ commands ≠ []) ∧
        (0 < n → Ends.command_room inst pipe endpoint = ok true →
          outlet.holds abstract → commands ≠ []) := by
  intro n
  induction n with
  | zero =>
    intro remaining value pipe input abstract did storage sourceState
    have zero : remaining = 0#usize := by scalar_tac
    subst remaining
    refine ⟨pipe, input, abstract, did, [], ?_, storage, sourceState, .nil _, by simp, by simp, by simp⟩
    apply command_loop_done
    cases endpoint <;> simp [commandBody,
      Ends.command_first_loop.body,
      Ends.command_second_loop.body]
  | succ n ih =>
    intro remaining value pipe input abstract did storage sourceState
    have positive : remaining > 0#usize := by scalar_tac
    obtain ⟨room, roomCall⟩ := command_room_total inst view pipe endpoint storage
    cases room with
    | false =>
      refine ⟨pipe, input, abstract, did, [], ?_, storage, sourceState, .nil _, by simp, by simp, ?_⟩
      · apply command_loop_done
        cases endpoint <;> simp [commandBody,
          Ends.command_first_loop.body,
          Ends.command_second_loop.body, positive, roomCall]
      · intro _ roomTrue _
        rw [roomCall] at roomTrue
        simp at roomTrue
    | true =>
      obtain ⟨offered, inputAfter, abstractAfter, pulled, given, sourceAfter⟩ :=
        sourceLaw.next input abstract sourceState
      cases offered with
      | none =>
        refine ⟨pipe, inputAfter, abstractAfter, did, [], ?_, storage, sourceAfter,
          .none given (.nil _), by simp, by simp, ?_⟩
        · apply command_loop_done
          cases endpoint <;> simp [commandBody,
            Ends.command_first_loop.body,
            Ends.command_second_loop.body, positive, roomCall, pulled]
        · intro _ _ held
          exact False.elim ((outlet.none_same given).1 held)
      | some command =>
        obtain ⟨rest, sub, restValue⟩ := TableProofs.ok_of_spec
          (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have restCount : rest.val = n := by scalar_tac
        obtain ⟨middle, body, middleStorage⟩ := command_body_take inst view law source endpoint
          pipe input inputAfter did remaining rest command storage positive sub roomCall pulled
        obtain ⟨next, nextInput, nextAbstract, nextDid, commands, call, bounded,
            sourceFinal, gives, count, busy, _⟩ :=
          ih rest restCount middle inputAfter abstractAfter true middleStorage sourceAfter
        refine ⟨next, nextInput, nextAbstract, nextDid, command :: commands, ?_, bounded,
          sourceFinal, .some given gives, by simpa using Nat.succ_le_succ count, ?_, by simp⟩
        · rw [command_loop_next inst source endpoint pipe middle input inputAfter did true remaining rest body]
          exact call
        · simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, or_true, iff_true]
          exact busy.mpr (Or.inl rfl)

#print axioms command_loop_storage

def commandStep {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I (Command B)) (endpoint : Bool) (pipe : Pipe B N) (now : Time) (input : I) :=
  if endpoint then Pipe.Insts.Fictionet_codecMachineSMDownSecondCommand.step inst clone source pipe now input
  else Pipe.Insts.Fictionet_codecMachineSMDownFirstCommand.step inst clone source pipe now input

/-- The public command step terminates, preserves memory bounds and
consumes a bounded source prefix. Its immediate wake is exactly the
consumption flag, and Room together with Holds guarantees consumption. -/
theorem command_step_storage {B I X : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (cloneLaw : CloneLaw clone) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (source : Source I (Command B))
    (outlet : Machines.Outlet X (Command B)) (related : I → X → Prop)
    (sourceLaw : Machines.SourceRefines source outlet related)
    {limits : ByteStream.Ownership.Limits} (endpoint : Bool)
    (pipe : Pipe B N) (now : Time) (input : I) (abstract : X)
    (storage : Kept inst clone view limits pipe) (sourceState : related input abstract) :
    ∃ wake next nextInput nextAbstract commands,
      commandStep inst clone source endpoint pipe now input = ok (wake, next, nextInput) ∧
      Kept inst clone view limits next ∧ related nextInput nextAbstract ∧
      Machines.Gives outlet.give abstract commands nextAbstract ∧ commands.length ≤ N.val ∧
      wake = (if commands = [] then none else some now) ∧
      (Pipe.command_room inst clone pipe endpoint = ok true → outlet.holds abstract →
        commands ≠ []) := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ends.ways
  obtain ⟨⟨xs, firstRep, _⟩, _⟩ := (storage_pair ways).mp storage.1
  have positive : 0 < N.val := firstRep.valid.1
  obtain ⟨next, nextInput, nextAbstract, did, commands, loop, bounded, sourceFinal,
      gives, count, busy, consumes⟩ := command_loop_storage inst view law source outlet related
    sourceLaw endpoint N.val N rfl pipe.ends input abstract false storage.1 sourceState
  obtain ⟨refreshed, call, _, kept⟩ :=
    refresh_spec inst cloneLaw view { pipe with ends := next } bounded
  refine ⟨if did then some now else none, refreshed, nextInput, nextAbstract, commands,
    ?_, kept, sourceFinal, gives, count, ?_, ?_⟩
  · cases endpoint
    · simp only [commandLoop, Bool.false_eq_true, ite_false] at loop
      cases did <;> simp [commandStep, Pipe.Insts.Fictionet_codecMachineSMDownFirstCommand.step,
        Ends.command_first, loop, call]
    · simp only [commandLoop, ite_true] at loop
      cases did <;> simp [commandStep, Pipe.Insts.Fictionet_codecMachineSMDownSecondCommand.step,
        Ends.command_second, loop, call]
  · simp only [Bool.false_eq_true, false_or] at busy
    cases did <;> simp_all
  · rw [pipe_command_room]
    exact consumes positive

#print axioms command_step_storage

def controlStep {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I Control) (endpoint : Bool) (pipe : Pipe B N) (now : Time) (input : I) :=
  if endpoint then Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step inst clone source pipe now input
  else Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step inst clone source pipe now input

/-- Terminal control uses its separate lane even when data Room is false.
It consumes at most one control, and consumes one whenever the source holds. -/
theorem control_step_storage {B I X : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (cloneLaw : CloneLaw clone) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (source : Source I Control)
    (outlet : Machines.Outlet X Control) (related : I → X → Prop)
    (sourceLaw : Machines.SourceRefines source outlet related)
    {limits : ByteStream.Ownership.Limits} (endpoint : Bool)
    (pipe : Pipe B N) (now : Time) (input : I) (abstract : X)
    (storage : Kept inst clone view limits pipe) (sourceState : related input abstract) :
    ∃ wake next nextInput nextAbstract controls,
      controlStep inst clone source endpoint pipe now input = ok (wake, next, nextInput) ∧
      Kept inst clone view limits next ∧ related nextInput nextAbstract ∧
      Machines.Gives outlet.give abstract controls nextAbstract ∧ controls.length ≤ 1 ∧
      wake = (if controls = [] then none else some now) ∧
      (outlet.holds abstract → controls ≠ []) := by
  obtain ⟨offered, nextInput, nextAbstract, pulled, given, sourceFinal⟩ :=
    sourceLaw.next input abstract sourceState
  cases offered with
  | none =>
    refine ⟨none, pipe, nextInput, nextAbstract, [], ?_, storage, sourceFinal,
      .none given (.nil _), by simp, by simp, ?_⟩
    · cases endpoint <;> simp [controlStep,
        Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step,
        Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step, pulled]
    · intro held
      exact False.elim ((outlet.none_same given).1 held)
  | some control =>
    obtain ⟨next, taken, _, bounded⟩ :=
      pipe_control inst cloneLaw view law pipe endpoint control storage
    refine ⟨some now, next, nextInput, nextAbstract, [control], ?_, bounded, sourceFinal,
      .some given (.nil _), by simp, by simp, by simp⟩
    cases endpoint <;> simp [controlStep,
      Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step,
      Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step, pulled, taken]

#print axioms control_step_storage

end PipeProofs
