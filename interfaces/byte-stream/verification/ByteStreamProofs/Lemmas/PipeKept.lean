module

public import ByteStreamProofs.Lemmas.PipeMemory

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

/-! The pipe as its users see it: the state of both ends (`Ends`, proved in
the files this one imports) plus the next event of each end, kept where
`front` shows it. -/

/-- The world's buffer handle: a clone is a second owner of the same
octets, so in the model it is the same value. -/
def CloneLaw {B : Type} (clone : core.clone.Clone B) : Prop :=
  ∀ b, clone.clone b = ok b

theorem octets_clone {B : Type} {clone : core.clone.Clone B} (law : CloneLaw clone)
    (o : Octets B) : Octets.Insts.CoreCloneClone.clone clone o = ok o := by
  cases o with
  | Range p =>
    rcases p with ⟨b, start, stop⟩
    simp [Octets.Insts.CoreCloneClone.clone, piece.Piece.Insts.CoreCloneClone.clone,
      lift, law b]
  | Short s => simp [Octets.Insts.CoreCloneClone.clone, Short.Insts.CoreCloneClone.clone]

/-- What an event-making call returns first, when it is a bind that ends in
a pair with a fixed first part. -/
theorem fst_of_bind {α β γ : Type} {x : Result α} {c r : γ} {g : α → β} {n : β}
    (h : (x >>= fun s => ok (c, g s)) = ok (r, n)) : r = c := by
  cases x <;> simp_all

/-- The event `shown` makes is the event `give` makes, on every valid
state. Making it changes nothing. -/
theorem shown_of_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (ends : Ends B N) (endpoint : Bool) (storage : Storage view limits ends)
    {result : Option (Event B)} {next : Ends B N}
    (call : Ends.give inst ends endpoint = ok (result, next)) :
    Ends.shown inst clone ends endpoint = ok result := by
  obtain ⟨first, second, ways⟩ := array_pair ends.ways
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair ends.closed
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair ends.failures
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  obtain ⟨firstAfter, firstPop, _, _⟩ := BuffersProofs.pop_spec inst firstRep
  obtain ⟨secondAfter, secondPop, _, _⟩ := BuffersProofs.pop_spec inst secondRep
  have firstFront := BuffersProofs.front_spec inst firstRep
  have secondFront := BuffersProofs.front_spec inst secondRep
  have firstEmpty := BuffersProofs.is_empty_spec inst firstRep
  have secondEmpty := BuffersProofs.is_empty_spec inst secondRep
  unfold Ends.give at call
  unfold Ends.shown
  cases chosen : Ends.choose inst ends endpoint with
  | vis i k => simp [chosen] at call
  | div => simp [chosen] at call
  | ret g =>
    rw [chosen, bind_ok] at call
    cases endpoint <;> cases g <;>
      simp [Ends.apply, from_bool, cast_false, cast_true, lift, subtract_zero, subtract_one,
        ways, closed, notices, pair_index_first, pair_index_second, pair_mut_first,
        pair_mut_second, firstFront, secondFront, firstEmpty, secondEmpty, firstPop, secondPop]
        at call ⊢
    all_goals first
      | exact call.1
      | exact (fst_of_bind call).symm
      | (split at call
         · simp only [ok.injEq, Prod.mk.injEq] at call
           exact call.1
         · exact (fst_of_bind call).symm)
      | (revert call
         rcases xs.head? with _ | _ <;> rcases ys.head? with _ | _ <;>
           simp [octets_clone law] <;> exact fun same _ => same)

theorem shown_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (ends : Ends B N) (endpoint : Bool) (storage : Storage view limits ends) :
    ∃ result next, Ends.shown inst clone ends endpoint = ok result ∧
      Ends.give inst ends endpoint = ok (result, next) ∧ Storage view limits next := by
  obtain ⟨result, next, call, bounded⟩ := give_storage inst view ends endpoint storage
  exact ⟨result, next, shown_of_give inst law view ends endpoint storage call, call, bounded⟩

/-- A valid pipe whose kept events are the ones its ends get next. -/
def Kept {B : Type} {N : Usize} (inst : core.convert.AsRef B (Slice U8))
    (clone : core.clone.Clone B) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (pipe : Pipe B N) : Prop :=
  Storage view limits pipe.ends ∧
    Ends.shown inst clone pipe.ends false = ok pipe.first ∧
    Ends.shown inst clone pipe.ends true = ok pipe.second

/-- Making the kept events again after any change gives a kept pipe over
the same ends. -/
theorem refresh_spec {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (storage : Storage view limits pipe.ends) :
    ∃ next, Pipe.refresh inst clone pipe = ok next ∧ next.ends = pipe.ends ∧
      Kept inst clone view limits next := by
  obtain ⟨firstEvent, _, firstShown, _⟩ := shown_give inst law view pipe.ends false storage
  obtain ⟨secondEvent, _, secondShown, _⟩ := shown_give inst law view pipe.ends true storage
  refine ⟨{ pipe with first := firstEvent, second := secondEvent }, ?_, rfl,
    storage, firstShown, secondShown⟩
  cases firstEvent <;> cases secondEvent <;> simp [Pipe.refresh, firstShown, secondShown]

/-- On a kept pipe the kept events are already right. -/
theorem refresh_same {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    {view : B → Slice U8} {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (kept : Kept inst clone view limits pipe) :
    Pipe.refresh inst clone pipe = ok pipe := by
  obtain ⟨_, firstShown, secondShown⟩ := kept
  rcases pipe with ⟨ends, firstEvent, secondEvent⟩
  cases firstEvent <;> cases secondEvent <;> simp_all [Pipe.refresh]

theorem pipe_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (endpoint : Bool) (kept : Kept inst clone view limits pipe) :
    ∃ result next, Pipe.give inst clone pipe endpoint = ok (result, next) ∧
      Ends.give inst pipe.ends endpoint = ok (result, next.ends) ∧
      Kept inst clone view limits next := by
  obtain ⟨result, ends, call, bounded⟩ := give_storage inst view pipe.ends endpoint kept.1
  obtain ⟨next, refreshed, same, nextKept⟩ := refresh_spec inst law view { pipe with ends } bounded
  exact ⟨result, next, by simp [Pipe.give, call, refreshed], same ▸ call, nextKept⟩

theorem pipe_take {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) (bufferLaw : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (command : Command B) (kept : Kept inst clone view limits pipe) :
    ∃ result next, Pipe.take inst clone pipe endpoint command = ok (result, next) ∧
      Ends.take inst pipe.ends endpoint command = ok (result, next.ends) ∧
      Kept inst clone view limits next := by
  obtain ⟨result, ends, call, bounded⟩ :=
    take_storage inst view bufferLaw pipe.ends endpoint command kept.1
  obtain ⟨next, refreshed, same, nextKept⟩ := refresh_spec inst law view { pipe with ends } bounded
  exact ⟨result, next, by simp [Pipe.take, call, refreshed], same ▸ call, nextKept⟩

theorem pipe_fail {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) {limits : ByteStream.Ownership.Limits}
    (pipe : Pipe B N) (cause : Failure) (kept : Kept inst clone view limits pipe) :
    ∃ next, Pipe.fail inst clone pipe cause = ok next ∧
      Ends.fail inst pipe.ends cause = ok next.ends ∧ Kept inst clone view limits next := by
  obtain ⟨ends, call, bounded⟩ := fail_storage inst view pipe.ends cause kept.1
  obtain ⟨next, refreshed, same, nextKept⟩ := refresh_spec inst law view { pipe with ends } bounded
  exact ⟨next, by simp [Pipe.fail, call, refreshed], same ▸ call, nextKept⟩

theorem pipe_control {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) (bufferLaw : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (control : Control) (kept : Kept inst clone view limits pipe) :
    ∃ next, Pipe.control inst clone pipe endpoint control = ok next ∧
      Ends.control inst pipe.ends endpoint control = ok next.ends ∧
      Kept inst clone view limits next := by
  obtain ⟨ends, call, bounded⟩ :=
    control_storage inst view bufferLaw pipe.ends endpoint control kept.1
  obtain ⟨next, refreshed, same, nextKept⟩ := refresh_spec inst law view { pipe with ends } bounded
  exact ⟨next, by simp [Pipe.control, call, refreshed], same ▸ call, nextKept⟩

theorem pipe_new {B : Type} (N : Usize)
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (law : CloneLaw clone) (view : B → Slice U8) (capacity segment backing : Usize) :
    ∃ result, Pipe.new N inst clone capacity segment backing = ok result ∧
      match result with
      | none => ¬ (ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val).Valid
      | some pipe => Kept inst clone view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  obtain ⟨result, created, bounded⟩ := new_storage N inst view capacity segment backing
  cases result with
  | none => exact ⟨none, by simp [Pipe.new, created], bounded⟩
  | some ends =>
    obtain ⟨next, refreshed, _, nextKept⟩ :=
      refresh_spec inst law view { ends, first := none, second := none } bounded
    exact ⟨some next, by simp [Pipe.new, created, refreshed], nextKept⟩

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

#print axioms shown_of_give
#print axioms refresh_spec
#print axioms pipe_give
#print axioms pipe_take
#print axioms pipe_new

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

theorem reachable_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (cloneLaw : CloneLaw clone) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {capacity segment backing : Usize} {pipe : Pipe B N}
    (run : Reachable inst clone capacity segment backing pipe) :
    Kept inst clone view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  induction run with
  | initial created =>
    obtain ⟨result, call, bounded⟩ := pipe_new N inst cloneLaw view capacity segment backing
    rw [created] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | take _ taken ih =>
    obtain ⟨result, next, call, _, bounded⟩ := pipe_take inst cloneLaw view law _ _ _ ih
    rw [taken] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | give _ given ih =>
    obtain ⟨result, next, call, _, bounded⟩ := pipe_give inst cloneLaw view _ _ ih
    rw [given] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | fail _ failed ih =>
    obtain ⟨next, call, _, bounded⟩ := pipe_fail inst cloneLaw view _ _ ih
    rw [failed] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | control _ controlled ih =>
    obtain ⟨next, call, _, bounded⟩ := pipe_control inst cloneLaw view law _ _ _ ih
    rw [controlled] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded

/-- Both queues together retain at most twice the configured slots,
visible bytes and per-slot backing charge. Fixed inline queue storage and
the fixed pipe flags are additional; so are the two kept events, which hold
second owners of ranges already counted. The buffer world's AsRef/storage
contract must justify that its exposed length accounts for its allocation. -/
theorem reachable_memory {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (cloneLaw : CloneLaw clone) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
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
    (storage_pair ways).mp (reachable_storage inst cloneLaw view law run).1
  have firstBound := ByteStream.Ownership.memory firstRep.fits
  have secondBound := ByteStream.Ownership.memory secondRep.fits
  rw [firstLimits] at firstBound
  rw [secondLimits] at secondBound
  simp only [List.length_map] at firstBound secondBound
  exact ⟨first, second, xs, ys, ways, firstRep, secondRep, by omega, by omega, by omega⟩

#print axioms reachable_storage
#print axioms reachable_memory

end PipeProofs
