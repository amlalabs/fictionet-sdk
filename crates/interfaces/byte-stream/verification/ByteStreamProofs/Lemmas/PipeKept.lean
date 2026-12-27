module

public import ByteStreamProofs.Lemmas.PipeMemory
import all FictionetInterfaceByteStream.Groups.pipe_Ends_command
import all FictionetInterfaceByteStream.Groups.pipe_Ends_command_room
import all FictionetInterfaceByteStream.Groups.pipe_Ends_room
import all FictionetInterfaceByteStream.Groups.pipe_Pipe
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_command
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_command_room
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_control
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_fail
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_give
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_holds
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_take

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

/-! The pipe as its users see it: the state of both ends (`Ends`, proved in
the files this one imports). Every public call of `Pipe` is the same call
of its ends. -/

/-- The world's buffer handle: a clone is a second owner of the same
octets, so in the model it is the same value. -/
def CloneLaw {B : Type} (clone : core.clone.Clone B) : Prop :=
  ∀ b, clone.clone b = ok b

/-- A valid pipe: its ends keep the storage limits. -/
def Kept {B : Type} {N : Usize} (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (pipe : Pipe B N) : Prop :=
  Storage view limits pipe.ends

theorem pipe_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (endpoint : Bool) (kept : Kept view limits pipe) :
    ∃ result next, Pipe.give inst clone pipe endpoint = ok (result, next) ∧
      Ends.give inst pipe.ends endpoint = ok (result, next.ends) ∧
      Kept view limits next := by
  obtain ⟨result, ends, call, bounded⟩ := give_storage inst view pipe.ends endpoint kept
  exact ⟨result, { ends }, by simp [Pipe.give, call], call, bounded⟩

theorem pipe_take {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) (bufferLaw : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (command : Command B) (kept : Kept view limits pipe) :
    ∃ result next, Pipe.take inst clone pipe endpoint command = ok (result, next) ∧
      Ends.take inst pipe.ends endpoint command = ok (result, next.ends) ∧
      Kept view limits next := by
  obtain ⟨result, ends, call, bounded⟩ :=
    take_storage inst view bufferLaw pipe.ends endpoint command kept
  exact ⟨result, { ends }, by simp [Pipe.take, call], call, bounded⟩

theorem pipe_fail {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (cause : Failure) (kept : Kept view limits pipe) :
    ∃ next, Pipe.fail inst clone pipe cause = ok next ∧
      Ends.fail inst pipe.ends cause = ok next.ends ∧ Kept view limits next := by
  obtain ⟨ends, call, bounded⟩ := fail_storage inst view pipe.ends cause kept
  exact ⟨{ ends }, by simp [Pipe.fail, call], call, bounded⟩

theorem pipe_control {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) (bufferLaw : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (control : Control) (kept : Kept view limits pipe) :
    ∃ next, Pipe.control inst clone pipe endpoint control = ok next ∧
      Ends.control inst pipe.ends endpoint control = ok next.ends ∧
      Kept view limits next := by
  obtain ⟨ends, call, bounded⟩ :=
    control_storage inst view bufferLaw pipe.ends endpoint control kept
  exact ⟨{ ends }, by simp [Pipe.control, call], call, bounded⟩

/-- One command, including the visible invalid-input failure path,
returns normally and keeps the storage limits. -/
theorem command_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (endpoint : Bool) (pipe : Ends B N)
    (command : Command B) (storage : Storage view limits pipe) :
    ∃ next, Ends.command inst pipe endpoint command = ok next ∧ Storage view limits next := by
  obtain ⟨result, middle, taken, bounded⟩ := take_storage inst view law pipe endpoint command storage
  cases result with
  | Ok value => exact ⟨middle, by simp [Ends.command, taken], bounded⟩
  | Err returned =>
    obtain ⟨next, failed, finalBound⟩ :=
      fail_storage inst view { middle with invalid_input := true } ⟨3#u64⟩ bounded
    exact ⟨next, by simp [Ends.command, taken, failed], finalBound⟩

#print axioms command_storage

theorem pipe_command {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) (bufferLaw : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (command : Command B) (kept : Kept view limits pipe) :
    ∃ next, Pipe.command inst clone pipe endpoint command = ok next ∧
      Ends.command inst pipe.ends endpoint command = ok next.ends ∧
      Kept view limits next := by
  obtain ⟨ends, call, bounded⟩ := command_storage inst view bufferLaw endpoint pipe.ends command kept
  exact ⟨{ ends }, by simp [Pipe.command, call], call, bounded⟩

theorem pipe_new {B : Type} (N : Usize)
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) (capacity segment backing : Usize) :
    ∃ result, Pipe.new N inst clone capacity segment backing = ok result ∧
      match result with
      | none => ¬ (ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val).Valid
      | some pipe => Kept view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  obtain ⟨result, created, bounded⟩ := new_storage N inst view capacity segment backing
  cases result with
  | none => exact ⟨none, by simp [Pipe.new, created], bounded⟩
  | some ends => exact ⟨some { ends }, by simp [Pipe.new, created], bounded⟩

theorem pipe_holds {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (pipe : Pipe B N) (endpoint : Bool) :
    Pipe.holds inst clone pipe endpoint = Ends.holds inst pipe.ends endpoint := by
  simp [Pipe.holds]

theorem pipe_command_room {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (pipe : Pipe B N) (endpoint : Bool) :
    Pipe.command_room inst clone pipe endpoint = Ends.command_room inst pipe.ends endpoint := by
  simp [Pipe.command_room]

#print axioms pipe_give
#print axioms pipe_take
#print axioms pipe_new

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

#print axioms command_room_total

/-- The public room query returns normally while the pipe keeps its storage limits. -/
theorem pipe_command_room_total {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (endpoint : Bool) (kept : Kept view limits pipe) :
    ∃ room, Pipe.command_room inst clone pipe endpoint = ok room := by
  rw [pipe_command_room inst clone pipe endpoint]
  exact command_room_total inst view pipe.ends endpoint kept

/-- A call trace of the native pipe. There is no bound on trace length,
input range sizes or the order of failures and terminal commands. -/
inductive Reachable {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (capacity segment backing : Usize) : Pipe B N → Prop
  | initial {pipe} : Pipe.new N inst clone capacity segment backing = ok (some pipe) →
      Reachable inst clone capacity segment backing pipe
  | take {pipe next endpoint command result} : Reachable inst clone capacity segment backing pipe →
      Pipe.take inst clone pipe endpoint command = ok (result, next) →
      Reachable inst clone capacity segment backing next
  | give {pipe next endpoint result} : Reachable inst clone capacity segment backing pipe →
      Pipe.give inst clone pipe endpoint = ok (result, next) →
      Reachable inst clone capacity segment backing next
  | fail {pipe next cause} : Reachable inst clone capacity segment backing pipe →
      Pipe.fail inst clone pipe cause = ok next → Reachable inst clone capacity segment backing next
  | control {pipe next endpoint control} : Reachable inst clone capacity segment backing pipe →
      Pipe.control inst clone pipe endpoint control = ok next →
      Reachable inst clone capacity segment backing next
  | command {pipe next endpoint command} : Reachable inst clone capacity segment backing pipe →
      Pipe.command inst clone pipe endpoint command = ok next →
      Reachable inst clone capacity segment backing next

theorem reachable_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {capacity segment backing : Usize} {pipe : Pipe B N}
    (run : Reachable inst clone capacity segment backing pipe) :
    Kept view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  induction run with
  | initial created =>
    obtain ⟨result, call, bounded⟩ := pipe_new N inst clone view capacity segment backing
    rw [created] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | take _ taken ih =>
    obtain ⟨result, next, call, _, bounded⟩ := pipe_take inst clone view law _ _ _ ih
    rw [taken] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | give _ given ih =>
    obtain ⟨result, next, call, _, bounded⟩ := pipe_give inst clone view _ _ ih
    rw [given] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | fail _ failed ih =>
    obtain ⟨next, call, _, bounded⟩ := pipe_fail inst clone view _ _ ih
    rw [failed] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | control _ controlled ih =>
    obtain ⟨next, call, _, bounded⟩ := pipe_control inst clone view law _ _ _ ih
    rw [controlled] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | command _ commanded ih =>
    obtain ⟨next, call, _, bounded⟩ := pipe_command inst clone view law _ _ _ ih
    rw [commanded] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded

/-- Both queues together retain at most twice the configured slots,
visible bytes and per-slot backing charge. Fixed inline queue storage and
the fixed pipe flags are additional. The buffer world's AsRef/storage
contract must justify that its exposed length accounts for its allocation. -/
theorem reachable_memory {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {capacity segment backing : Usize} {pipe : Pipe B N}
    (run : Reachable inst clone capacity segment backing pipe) :
    ∃ first second xs ys,
      pipe.ends.ways = pair first second ∧
      BuffersProofs.Represents view first.writes xs ∧
      BuffersProofs.Represents view second.writes ys ∧
      xs.length + ys.length ≤ 2 * N.val ∧
      ByteStream.Ownership.visible (xs.map (BuffersProofs.footprint view)) +
        ByteStream.Ownership.visible (ys.map (BuffersProofs.footprint view)) ≤ 2 * capacity.val ∧
      ByteStream.Ownership.pinned (xs.map (BuffersProofs.footprint view)) +
        ByteStream.Ownership.pinned (ys.map (BuffersProofs.footprint view)) ≤ 2 * (N.val * backing.val) := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ends.ways
  obtain ⟨⟨xs, firstRep, firstLimits⟩, ⟨ys, secondRep, secondLimits⟩⟩ :=
    (storage_pair ways).mp (reachable_storage inst view law run)
  have firstBound := ByteStream.Ownership.memory firstRep.fits
  have secondBound := ByteStream.Ownership.memory secondRep.fits
  rw [firstLimits] at firstBound
  rw [secondLimits] at secondBound
  simp only [List.length_map] at firstBound secondBound
  exact ⟨first, second, xs, ys, ways, firstRep, secondRep, by omega, by omega, by omega⟩

#print axioms reachable_storage
#print axioms reachable_memory

end PipeProofs
