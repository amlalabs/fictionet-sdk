import FictionetEngineTls
import Queue
import Timers
import TlsClock

open Aeneas Aeneas.Std Result
open fictionet_engine_tls transport

-- The queue operation no longer takes the unused transport receiver.
abbrev fictionet_engine_tls.transport.Transport.push_terminal
    {S : Type _} {E : Type _} {N : Usize} (_rust : Transport S E N)
    (q : fictionet_core.queue.Queue (Effect E) N) (item : Effect E) :=
  transport.push_terminal q item

namespace TlsRust.TransportProofs

variable {S E : Type} {N : Usize}

def effect (proto : E → TlsEngine.Effect) : Effect E → TlsEngine.Effect
  | .Protocol e => proto e
  | .TruncatedEnd => .truncatedEnd
  | .Failed code => .failed (UInt8.ofNat code.val)
  | .CloseWrite => .closeWrite

/-- Consumed positions retain no owners. The remaining slots, in order,
are exactly the sealed effects held by the endpoint. -/
def CursorHolds (rust : SendCursor E) (effects : List (Effect E)) : Prop :=
  rust.effects.val = List.replicate rust.next.val none ++ effects.map some

def CursorRep (proto : E → TlsEngine.Effect) (rust : SendCursor E)
    (effects : List TlsEngine.Effect) : Prop :=
  ∃ items, CursorHolds rust items ∧ effects = items.map (effect proto)

theorem cursor_starts (proto : E → TlsEngine.Effect) :
    CursorRep proto ⟨alloc.vec.Vec.new _, 0#usize⟩ [] := ⟨[], rfl, rfl⟩

theorem cursor_empty (held : CursorRep proto rust effects) :
    SendCursor.is_empty rust = ok (decide (effects = [])) := by
  obtain ⟨items, slots, rfl⟩ := held
  have len := congrArg List.length slots
  simp only [List.length_append, List.length_replicate, List.length_map] at len
  change ok (decide (rust.next = alloc.vec.Vec.len rust.effects)) = _
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.map_eq_nil_iff]
  have lengths : (alloc.vec.Vec.len rust.effects).val = rust.effects.val.length := rfl
  constructor
  · intro eq
    have := congrArg UScalar.val eq
    apply List.length_eq_zero_iff.mp
    omega
  · intro eq
    apply UScalar.eq_of_val_eq
    simp only [eq, List.length_nil, Nat.add_zero] at len
    omega

theorem effect_sealed (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire) (item : Effect E) :
    Effect.Insts.Fictionet_engine_tlsTransportSealed.is_record inst item =
      ok (effect proto item).isWire := by
  cases item <;> simp [Effect.Insts.Fictionet_engine_tlsTransportSealed.is_record,
    effect, sealed, TlsEngine.Effect.isWire]

private theorem holds_record_loop_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    (v : alloc.vec.Vec (Option (Effect E))) (items : List (Effect E)) :
    ∀ (before : List (Option (Effect E))) (index : Usize),
      v.val = before ++ items.map some → index.val = before.length →
      SendCursor.holds_record_loop inst v index =
        ok ((items.map (effect proto)).any TlsEngine.Effect.isWire) := by
  induction items with
  | nil =>
    intro before index slots value
    have size := congrArg List.length slots
    have end_ : ¬ index < alloc.vec.Vec.len v := by scalar_tac
    unfold SendCursor.holds_record_loop
    simp [end_]
  | cons item items ih =>
    intro before index slots value
    have size := congrArg List.length slots
    simp only [List.length_append, List.length_map, List.length_cons] at size
    have inside : index < alloc.vec.Vec.len v := by scalar_tac
    have first : v.val[index.val]? = some (some item) := by
      rw [slots, value, List.getElem?_append_right (by omega)]
      simp
    have read : alloc.vec.Vec.index
        (core.slice.index.SliceIndexUsizeSlice (Option (Effect E))) v index = ok (some item) := by
      rw [alloc.vec.Vec.index_slice_index]
      simp [alloc.vec.Vec.index_usize, first]
    obtain ⟨next, add, advanced⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by
        have := v.property
        scalar_tac))
    have tailSlots : v.val = (before ++ [some item]) ++ items.map some := by
      simpa [List.append_assoc] using slots
    have tailIndex : next.val = (before ++ [some item]).length := by simp [advanced, value]
    unfold SendCursor.holds_record_loop
    simp only [inside, ↓reduceIte, read, bind_ok,
      effect_sealed inst proto sealed]
    cases wire : (effect proto item).isWire <;>
      simp [wire, add, ih _ _ tailSlots tailIndex]

theorem holds_record_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    (held : CursorRep proto rust effects) :
    SendCursor.holds_record inst rust = ok (effects.any TlsEngine.Effect.isWire) := by
  obtain ⟨items, slots, rfl⟩ := held
  exact holds_record_loop_spec inst proto sealed rust.effects items
    (List.replicate rust.next.val none) rust.next slots (by simp)

private theorem queued_records_loop_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    (rust : Transport S E N) (items : List (Effect E))
    (held : QueueProofs.Holds rust.output items) (rest : List (Effect E)) :
    ∀ (before : List (Effect E)) (records index : Usize),
      items = before ++ rest → index.val = before.length → records.val ≤ before.length →
      ∃ n, Transport.queued_records_loop inst rust records index = ok n ∧
        n.val = records.val + ((rest.map (effect proto)).filter TlsEngine.Effect.isWire).length := by
  induction rest with
  | nil =>
    intro before records index listed position count
    have len := held.1
    have end_ : ¬ index < rust.output.len := by simp at listed; scalar_tac
    refine ⟨records, ?_, by simp⟩
    unfold Transport.queued_records_loop
    simp only [fictionet_core.queue.Queue.impl.len, bind_ok, end_, ↓reduceIte]
  | cons item rest ih =>
    intro before records index listed position count
    have len := held.1
    have size : items.length = before.length + (rest.length + 1) := by simp [listed]
    have inside : index < rust.output.len := by scalar_tac
    have first : items[index.val]? = some item := by
      rw [listed, position, List.getElem?_append_right (by omega)]
      simp
    have read := QueueProofs.get_spec rust.output items held index
    rw [first] at read
    have bounded := held.2.1
    obtain ⟨next, add, advanced⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextPosition : next.val = (before ++ [item]).length := by simp [advanced, position]
    have tailList : items = (before ++ [item]) ++ rest := by simpa [List.append_assoc] using listed
    unfold Transport.queued_records_loop
    simp only [fictionet_core.queue.Queue.impl.len,
      inside, ↓reduceIte, read, bind_ok, effect_sealed inst proto sealed]
    cases wire : (effect proto item).isWire with
    | false =>
      obtain ⟨n, run, value⟩ := ih _ records next tailList nextPosition (by simp; omega)
      exact ⟨n, by simpa [wire, add] using run, by simpa [wire] using value⟩
    | true =>
      obtain ⟨more, increment, moreVal⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := records) (y := 1#usize) (by scalar_tac))
      obtain ⟨n, run, value⟩ := ih _ more next tailList nextPosition (by simp [moreVal]; omega)
      exact ⟨n, by simpa [wire, increment, add] using run, by simpa [wire, moreVal, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using value⟩

theorem queued_records_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    {rust : Transport S E N} {items : List (Effect E)}
    (held : QueueProofs.Holds rust.output items) :
    ∃ n, Transport.queued_records inst rust = ok n ∧
      n.val = ((items.map (effect proto)).filter TlsEngine.Effect.isWire).length := by
  simpa [Transport.queued_records] using
    queued_records_loop_spec inst proto sealed rust items held items [] 0#usize 0#usize rfl rfl (by simp)

/-- The live TLS state is preserved or dropped as a whole. `live` is the
representation of the owner of that state, to be supplied by the protocol
engine. The failure case fixes the complete post-erasure state. -/
def ReadRep (live : S → TlsEngine.State → Prop)
    (time : U64) (status : ReadState S) (state : TlsEngine.State) : Prop :=
  state.nowMs = time.val ∧ match status with
  | .Open s => state.failed = false ∧ state.readClosed = false ∧ live s state
  | .Closed s => state.failed = false ∧ state.readClosed = true ∧ live s state
  | .Failed => state = TlsEngine.erase state

def Represents (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (cfg : TlsEngine.Config) (rust : Transport S E N) (spec : TlsEngine.Endpoint) : Prop :=
  cfg.outputLimit = N.val ∧ 6 ≤ N.val ∧
    ReadRep live rust.now_ms rust.read spec.connection ∧
    ∃ queue, QueueProofs.Holds rust.output queue ∧ spec.output = queue.map (effect proto) ∧
      CursorRep proto rust.outgoing spec.connection.outgoing

theorem alert_room_spec (inst : Sealed E)
    {proto : E → TlsEngine.Effect} {live : S → TlsEngine.State → Prop}
    {cfg : TlsEngine.Config} {rust : Transport S E N} {spec : TlsEngine.Endpoint}
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    (rep : Represents live proto cfg rust spec) :
    Transport.alert_room inst rust =
      ok (decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit)) := by
  obtain ⟨items, held, listed, _⟩ := rep.2.2.2
  obtain ⟨free, sub, value⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := N) (y := 4#usize) (by have := rep.2.1; scalar_tac))
  obtain ⟨n, count, total⟩ := queued_records_spec inst proto sealed held
  have filtered := List.length_filter_le TlsEngine.Effect.isWire (items.map (effect proto))
  have len := held.1
  rw [rep.1, listed]
  unfold Transport.alert_room
  simp only [fictionet_core.queue.Queue.impl.len, bind_ok, sub]
  by_cases room : rust.output.len ≤ free
  · have available := (UScalar.le_equiv _ _).mp room
    have fits : ((items.map (effect proto)).filter TlsEngine.Effect.isWire).length + 4 ≤ N.val := by
      simp only [List.length_map] at filtered
      have four : (4#usize).val = 4 := rfl
      rw [four] at value
      omega
    simp [room, fits]
  · simp only [room, ↓reduceIte, count, bind_ok]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UScalar.le_equiv]
    have four : (4#usize).val = 4 := rfl
    rw [four] at value
    omega

private def terminal (truncated : Bool) : List (Effect E) :=
  (if truncated then [.TruncatedEnd] else []) ++ [.Failed 80#u8, .CloseWrite]

/-- Initialization of the transport and effect queue, given the initial
representation of the live protocol state. -/
theorem transport_starts (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (cfg : TlsEngine.Config) (state : S) (time : U64) (clock : time.val = cfg.startTimeMs)
    (capacity : cfg.outputLimit = N.val) (space : 6 ≤ N.val)
    (initial : live state (TlsEngine.initial cfg).connection) :
    ∃ rust, Transport.new E N state time = ok (some rust) ∧
      rust.read = .Open state ∧ Represents live proto cfg rust (TlsEngine.initial cfg) := by
  obtain ⟨q, start, empty⟩ := QueueProofs.new_spec (Effect E) N
  have notSmall : ¬ N < 6#usize := by scalar_tac
  refine ⟨⟨.Open state, time, q, ⟨alloc.vec.Vec.new _, 0#usize⟩⟩, ?_, rfl,
    capacity, space, ?_, [], empty, rfl, cursor_starts proto⟩
  · simp [Transport.new, SendCursor.new, notSmall, start]
  · exact ⟨clock.symm, rfl, rfl, initial⟩

theorem push_terminal (rust : Transport S E N) (q : fictionet_core.queue.Queue (Effect E) N)
    (items : List (Effect E)) (held : QueueProofs.Holds q items) (item : Effect E)
    (room : items.length < N.val) :
    ∃ q', Transport.push_terminal rust q item = ok q' ∧ QueueProofs.Holds q' (items ++ [item]) := by
  obtain ⟨r, q', push, success | full⟩ := QueueProofs.push_spec q items held item
  · obtain ⟨_, rfl, held'⟩ := success
    exact ⟨q', by simp [Transport.push_terminal, transport.push_terminal, push], held'⟩
  · omega

private theorem take_records_loop_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire) (items : List (Effect E)) :
    ∀ (keptItems : List (Effect E)) (q kept : fictionet_core.queue.Queue (Effect E) N)
      (remaining : Usize), QueueProofs.Holds q items → QueueProofs.Holds kept keptItems →
      keptItems.length + items.length ≤ N.val → remaining.val = items.length →
      ∃ q' kept', Transport.take_records_loop inst q kept remaining = ok (q', kept') ∧
        QueueProofs.Holds q' [] ∧
        QueueProofs.Holds kept' (keptItems ++ items.filter (fun e => (effect proto e).isWire)) := by
  induction items with
  | nil =>
    intro keptItems q kept remaining held keptHeld capacity count
    have zero : remaining = 0#usize := by scalar_tac
    refine ⟨q, kept, ?_, held, by simpa using keptHeld⟩
    unfold Transport.take_records_loop
    simp [zero]
  | cons item items ih =>
    intro keptItems q kept remaining held keptHeld capacity count
    have positive : remaining > 0#usize := by scalar_tac
    obtain ⟨q1, pop, qHeld⟩ := QueueProofs.pop_spec q (item :: items) held
    change fictionet_core.queue.Queue.pop q = ok (some item, q1) at pop
    change QueueProofs.Holds q1 items at qHeld
    obtain ⟨less, sub, value⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    have lessCount : less.val = items.length := by
      have one : (1#usize).val = 1 := rfl
      rw [one] at value
      simp only [List.length_cons] at count
      omega
    unfold Transport.take_records_loop
    simp only [positive, ↓reduceIte, pop, bind_ok,
      effect_sealed inst proto sealed]
    cases wire : (effect proto item).isWire with
    | false =>
      obtain ⟨q', kept', run, empty, filtered⟩ :=
        ih keptItems q1 kept less qHeld keptHeld (by simp at capacity; omega) lessCount
      exact ⟨q', kept', by simpa [wire, sub] using run, empty, by simpa [wire] using filtered⟩
    | true =>
      obtain ⟨result, kept1, push, good | full⟩ := QueueProofs.push_spec kept keptItems keptHeld item
      · obtain ⟨_, rfl, kept1Held⟩ := good
        obtain ⟨q', kept', run, empty, filtered⟩ :=
          ih (keptItems ++ [item]) q1 kept1 less qHeld kept1Held
            (by simp_all; omega) lessCount
        exact ⟨q', kept', by simpa [wire, transport.push_terminal, push, sub] using run,
          empty, by simpa [wire, List.append_assoc] using filtered⟩
      · simp only [List.length_cons] at capacity
        omega

theorem take_records_spec (inst : Sealed E) (proto : E → TlsEngine.Effect)
    (sealed : ∀ e, inst.is_record e = ok (proto e).isWire)
    {rust : Transport S E N} {items : List (Effect E)}
    (held : QueueProofs.Holds rust.output items) :
    ∃ kept output, Transport.take_records inst rust = ok (kept, { rust with output := output }) ∧
      QueueProofs.Holds kept (items.filter (fun e => (effect proto e).isWire)) ∧
      QueueProofs.Holds output [] := by
  obtain ⟨kept, start, empty⟩ := QueueProofs.new_spec (Effect E) N
  obtain ⟨output, kept', run, emptied, filtered⟩ :=
    take_records_loop_spec inst proto sealed items [] rust.output kept rust.output.len
      held empty (by simpa using held.2.1) held.1
  exact ⟨kept', output, by simp [Transport.take_records, start,
    fictionet_core.queue.Queue.impl.len, run], by simpa using filtered, emptied⟩

private theorem empty_queue (rust : Transport S E N) (space : 6 ≤ N.val)
    (truncated : Bool) :
    ∃ next, Transport.fail rust truncated = ok next ∧
      next.now_ms = rust.now_ms ∧ next.read = .Failed ∧
      next.outgoing = ⟨alloc.vec.Vec.new _, 0#usize⟩ ∧
      QueueProofs.Holds next.output (terminal truncated) := by
  obtain ⟨q, start, empty⟩ := QueueProofs.new_spec (Effect E) N
  have firstQueue : ∃ first, (if truncated then
      Transport.push_terminal rust q .TruncatedEnd else ok q) = ok first ∧
      QueueProofs.Holds first (if truncated then [.TruncatedEnd] else []) := by
    cases truncated
    · exact ⟨q, rfl, empty⟩
    · simpa using push_terminal rust q [] empty .TruncatedEnd (by simp; omega)
  obtain ⟨q₁, h₁, held₁⟩ := firstQueue
  have room₁ : (if truncated then [Effect.TruncatedEnd] else ([] : List (Effect E))).length < N.val := by
    cases truncated <;> simp <;> omega
  obtain ⟨q₂, h₂, held₂⟩ := push_terminal rust q₁ _ held₁ (.Failed 80#u8) room₁
  have room₂ : ((if truncated then [Effect.TruncatedEnd] else []) ++
      ([Effect.Failed 80#u8] : List (Effect E))).length < N.val := by
    cases truncated <;> simp <;> omega
  obtain ⟨q₃, h₃, held₃⟩ := push_terminal rust q₂ _ held₂ .CloseWrite room₂
  refine ⟨{ rust with read := .Failed, output := q₃, outgoing := ⟨alloc.vec.Vec.new _, 0#usize⟩ },
    ?_, rfl, rfl, rfl, ?_⟩
  · unfold Transport.fail
    simp only [start, bind_ok, h₁, h₂, h₃, SendCursor.new]
  · simpa [terminal, List.append_assoc] using held₃

private theorem erased (s : TlsEngine.State) :
    TlsEngine.erase (TlsEngine.erase s) = TlsEngine.erase s := rfl

private theorem fail_rep {live : S → TlsEngine.State → Prop} {proto : E → TlsEngine.Effect}
    {cfg : TlsEngine.Config} {rust : Transport S E N} {spec : TlsEngine.Endpoint}
    (rep : Represents live proto cfg rust spec) (truncated : Bool) :
    ∃ next, Transport.fail rust truncated = ok next ∧
      Represents live proto cfg next
        ⟨TlsEngine.erase spec.connection, (terminal truncated).map (effect proto)⟩ := by
  obtain ⟨next, run, time, read, outgoing, queue⟩ := empty_queue rust rep.2.1 truncated
  refine ⟨next, run, rep.1, rep.2.1, ?_, terminal truncated, queue, rfl, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa [time, TlsEngine.erase] using rep.2.2.1.1
  · simp [read, erased]
  · rw [outgoing]
    exact cursor_starts proto

/-- The authenticated-end and truncation branches are both total on the
related states. The output limit is the fixed Rust queue capacity. -/
theorem transport_end_step (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport S E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) :
    ∃ next s, Transport.transport_end rust = ok next ∧
      TlsEngine.Transition w k cfg spec (.input .transportEnd) .silent s ∧
      Represents live proto cfg next s := by
  rcases spec with ⟨state, pending⟩
  have space : 6 ≤ cfg.outputLimit := rep.1 ▸ rep.2.1
  have hread := rep.2.2.1.2
  unfold Transport.transport_end Transport.is_open
  cases status : rust.read with
  | Open s =>
    simp only [status] at hread ⊢
    obtain ⟨next, run, related⟩ := fail_rep rep true
    refine ⟨next, _, by simpa using run, ?_, related⟩
    simpa [terminal, effect, TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending
        [.truncatedEnd, .failed 80, .closeWrite] .transportEnd
        (.truncatedEnd state hread.2.1 hread.1)
        (by simp [TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1]; omega) :
        TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportEnd) .silent _)
  | Closed s =>
    simp only [status] at hread
    refine ⟨rust, ⟨state, pending⟩, by simp, ?_, rep⟩
    have room := rep.2.2.2
    obtain ⟨_, held, size, _⟩ := room
    have count : pending.length ≤ cfg.outputLimit := by
      change pending = _ at size
      rw [rep.1, size]
      simpa using held.2.1
    simpa [TlsEngine.queueAfter] using (TlsEngine.Transition.input state state pending [] .transportEnd
      (.cleanEnd state hread.2.1) (by simpa [TlsEngine.queueAfter] using count) :
      TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportEnd) .silent _)
  | Failed =>
    simp only [status] at hread
    have closed : state.readClosed = true := by rw [hread]; rfl
    refine ⟨rust, ⟨state, pending⟩, by simp, ?_, rep⟩
    obtain ⟨_, held, size, _⟩ := rep.2.2.2
    have count : pending.length ≤ cfg.outputLimit := by
      change pending = _ at size
      rw [rep.1, size]
      simpa using held.2.1
    simpa [TlsEngine.queueAfter] using (TlsEngine.Transition.input state state pending [] .transportEnd
      (.cleanEnd state closed) (by simpa [TlsEngine.queueAfter] using count) :
      TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportEnd) .silent _)

/-- A broken transport erases the live state. A previously reported clean
read end suppresses truncation, and an already-failed state is idempotent. -/
theorem transport_failure_step (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport S E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) :
    ∃ next s, Transport.transport_failure rust = ok next ∧
      TlsEngine.Transition w k cfg spec (.input .transportFailure) .silent s ∧
      Represents live proto cfg next s := by
  rcases spec with ⟨state, pending⟩
  have space : 6 ≤ cfg.outputLimit := rep.1 ▸ rep.2.1
  have hread := rep.2.2.1.2
  unfold Transport.transport_failure Transport.failed Transport.is_open
  cases status : rust.read with
  | Open s =>
    simp only [status] at hread
    obtain ⟨next, run, related⟩ := fail_rep rep true
    have move : TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state)
        [.truncatedEnd, .failed 80, .closeWrite] := by
      simpa [hread.1, hread.2.1] using (TlsEngine.Step.transportFailure state :
        TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state) _)
    refine ⟨next, _, by simpa [status] using run, ?_, related⟩
    simpa [terminal, effect, TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending _ .transportFailure
        move (by simp [TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1]; omega) :
        TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportFailure) .silent _)
  | Closed s =>
    simp only [status] at hread
    obtain ⟨next, run, related⟩ := fail_rep rep false
    have move : TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state)
        [.failed 80, .closeWrite] := by
      simpa [hread.1, hread.2.1] using (TlsEngine.Step.transportFailure state :
        TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state) _)
    refine ⟨next, _, by simpa [status] using run, ?_, related⟩
    simpa [terminal, effect, TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending _ .transportFailure
        move (by simp [TlsEngine.queueAfter, TlsEngine.Effect.isWire, TlsEngine.erase, hread.1]; omega) :
        TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportFailure) .silent _)
  | Failed =>
    simp only [status] at hread
    have failed : state.failed = true := by rw [hread]; rfl
    have move : TlsEngine.Step w k cfg state .transportFailure state [] := by
      simpa [← hread, failed] using (TlsEngine.Step.transportFailure state :
        TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state) _)
    refine ⟨rust, ⟨state, pending⟩, by simp, ?_, rep⟩
    obtain ⟨_, held, size, _⟩ := rep.2.2.2
    have count : pending.length ≤ cfg.outputLimit := by
      change pending = _ at size
      rw [rep.1, size]
      simpa using held.2.1
    simpa [TlsEngine.queueAfter, failed] using (TlsEngine.Transition.input state state pending [] .transportFailure
      move (by simpa [TlsEngine.queueAfter, failed] using count) :
      TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportFailure) .silent _)

/-- Each drain observes exactly the FIFO head and both executions retain
the same tail. Empty drains are also taken and leave the endpoint intact. -/
theorem drain_step (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport S E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) :
    ∃ taken next s, Transport.Insts.Fictionet_coreSourceEffect.next rust = ok (taken, next) ∧
      TlsEngine.Transition w k cfg spec .drain (.output (taken.map (effect proto))) s ∧
      Represents live proto cfg next s := by
  rcases spec with ⟨state, pending⟩
  obtain ⟨cap, room, status, queue, held, view, outgoing⟩ := rep
  obtain ⟨q', pop, tail⟩ := QueueProofs.pop_spec _ _ held
  refine ⟨queue.head?, { rust with output := q' }, ⟨state, queue.tail.map (effect proto)⟩,
    by simp [Transport.Insts.Fictionet_coreSourceEffect.next, pop], ?_,
    cap, room, status, queue.tail, tail, rfl, outgoing⟩
  change pending = _ at view
  subst pending
  cases queue with
  | nil => simpa using (TlsEngine.Transition.empty state :
      TlsEngine.Transition w k cfg ⟨state, []⟩ .drain (.output none) ⟨state, []⟩)
  | cons head rest => simpa using (TlsEngine.Transition.drain state
      (effect proto head) (rest.map (effect proto)) : TlsEngine.Transition w k cfg _ .drain _ _)

/-- Queue availability agrees with the observable spec drain. -/
theorem holds_agrees {live : S → TlsEngine.State → Prop} {proto : E → TlsEngine.Effect}
    {cfg : TlsEngine.Config} {rust : Transport S E N} {spec : TlsEngine.Endpoint}
    (rep : Represents live proto cfg rust spec) :
    Transport.Insts.Fictionet_coreHoldsEffect.holds rust = ok (decide (spec.output ≠ [])) := by
  obtain ⟨items, held, view, _⟩ := rep.2.2.2
  unfold Transport.Insts.Fictionet_coreHoldsEffect.holds
  rw [QueueProofs.is_empty_spec _ _ held, view]
  cases items <;> simp

/-- A clock value outside the machine representation leaves the
transport untouched. The endpoint clock contract excludes this input. -/
theorem tick_clock_refuses {P : Type} {T : Usize} (rust : Transport (Session S P T) E N)
    (elapsed : U64) (overflow : U64.max < rust.now_ms.val + elapsed.val) :
    TransportSessionEN.tick rust elapsed = ok (false, rust) := by
  have added := U64.checked_add_bv_spec rust.now_ms elapsed
  cases bound : U64.checked_add rust.now_ms elapsed with
  | none => simp [TransportSessionEN.tick, bound, lift]
  | some now => simp only [bound] at added; omega

/-- Overflow returns the identical Rust endpoint and rules out every
spec transition for the same tick. -/
theorem tick_overflow_refused {P : Type} {T : Usize}
    (live : Session S P T → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport (Session S P T) E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) (elapsed : U64)
    (overflow : U64.max < rust.now_ms.val + elapsed.val) :
    TransportSessionEN.tick rust elapsed = ok (false, rust) ∧
      ∀ observation target, ¬ TlsEngine.Transition w k cfg spec (.input (.tick elapsed.val)) observation target := by
  refine ⟨tick_clock_refuses rust elapsed overflow, ?_⟩
  have clock := rep.2.2.1.1
  have limit : U64.max + 1 = TlsEngine.clockLimit := by rw [U64.max_eq]; decide
  intro observation target moved
  cases moved with
  | input before _ _ _ _ step _ =>
    have fits := (TlsEngine.Step.tick_iff (w := w) (k := k) (cfg := cfg)).mp ⟨_, _, step⟩
    change before.nowMs = rust.now_ms.val at clock
    omega

/-- An erased endpoint has neither live state nor ticket deadlines. An
in-range tick updates only the retained clock and is a spec transition. -/
theorem tick_erased_step {P : Type} {T : Usize}
    (live : Session S P T → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport (Session S P T) E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) (failed : rust.read = .Failed)
    (elapsed : U64) (clock : rust.now_ms.val + elapsed.val ≤ U64.max) :
    ∃ next s, TransportSessionEN.tick rust elapsed = ok (true, next) ∧
      TlsEngine.Transition w k cfg spec (.input (.tick elapsed.val)) .silent s ∧
      Represents live proto cfg next s := by
  have added := U64.checked_add_bv_spec rust.now_ms elapsed
  cases bound : U64.checked_add rust.now_ms elapsed with
  | none => simp only [bound] at added; omega
  | some now =>
    simp only [bound] at added
    rcases spec with ⟨state, pending⟩
    obtain ⟨cap, space, read, queue, held, view, outgoing⟩ := rep
    unfold ReadRep at read
    rw [failed] at read
    obtain ⟨time, erasedState⟩ := read
    change state.nowMs = _ at time
    change state = TlsEngine.erase state at erasedState
    have noTickets : state.tickets = [] := by rw [erasedState]; rfl
    have hasFailed : state.failed = true := by rw [erasedState]; rfl
    have count : pending.length ≤ cfg.outputLimit := by
      change pending = _ at view
      rw [cap, view]
      simpa using held.2.1
    let target := { state with nowMs := state.nowMs + elapsed.val }
    have limit : U64.max + 1 = TlsEngine.clockLimit := by rw [U64.max_eq]; decide
    have fits : state.nowMs + elapsed.val < TlsEngine.clockLimit := by omega
    have advance : TlsEngine.Step w k cfg state (.tick elapsed.val) target [] := by
      simpa [target, noTickets] using (TlsEngine.Step.tick state elapsed.val fits :
        TlsEngine.Step w k cfg state (.tick elapsed.val) _ [])
    refine ⟨{ rust with now_ms := now }, ⟨target, pending⟩,
      by simp [TransportSessionEN.tick, bound, failed, lift], ?_, cap, space, ?_, queue, held, view, outgoing⟩
    · simpa [TlsEngine.queueAfter, target, hasFailed] using
        (TlsEngine.Transition.input state target pending [] (.tick elapsed.val) advance
          (by simpa [TlsEngine.queueAfter, target, hasFailed] using count) :
          TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input (.tick elapsed.val)) .silent _)
    · refine ⟨by simp [target, time, added.2.1], ?_⟩
      simp only [failed]
      show target = TlsEngine.erase target
      dsimp [target]
      conv_lhs => rw [erasedState]
      rfl

theorem wake_erased {P : Type} {T : Usize} (rust : Transport (Session S P T) E N)
    (failed : rust.read = .Failed) : TransportSessionEN.Insts.Fictionet_coreWake.wake rust = ok none := by
  simp [TransportSessionEN.Insts.Fictionet_coreWake.wake, failed]

private def startLive (_ : Unit) (state : TlsEngine.State) : Prop :=
  state = (TlsEngine.initial TlsEngine.HandshakeExample.config).connection

private def fixtureEffect (_ : Unit) : TlsEngine.Effect := .closeWrite

/-- Build the translated queue at the supported client configuration, then
take an unauthenticated transport end. Its retained output starts with the
translated truncation event. -/
theorem truncation_witness :
    let cfg := TlsEngine.HandshakeExample.config
    let spec := TlsEngine.initial cfg
    ∃ (rust next : Transport Unit Unit 16#usize) (s : TlsEngine.Endpoint)
      (tail : Transport Unit Unit 16#usize),
      Transport.new Unit 16#usize () 0#u64 = ok (some rust) ∧
      Transport.transport_end rust = ok next ∧
      TlsEngine.Transition TlsEngine.HandshakeExample.codec TlsEngine.HandshakeExample.crypto
        cfg spec (.input .transportEnd) .silent s ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some .TruncatedEnd, tail) := by
  dsimp only
  obtain ⟨rust, started, read, rep⟩ := transport_starts (N := 16#usize) startLive fixtureEffect
    TlsEngine.HandshakeExample.config () 0#u64 rfl rfl (by decide) rfl
  obtain ⟨next, spec, ended, move, _⟩ := transport_end_step startLive fixtureEffect
    TlsEngine.HandshakeExample.codec TlsEngine.HandshakeExample.crypto _ rust _ rep
  obtain ⟨reset, failure, _, _, _, held⟩ := empty_queue rust (by decide) true
  rw [Transport.transport_end, Transport.is_open, read] at ended
  simp [failure] at ended
  subst next
  obtain ⟨q, pop, _⟩ := QueueProofs.pop_spec _ _ held
  refine ⟨rust, reset, spec, { reset with output := q }, started, ?_, move, ?_⟩
  · simp [Transport.transport_end, Transport.is_open, read, failure]
  · simp [Transport.Insts.Fictionet_coreSourceEffect.next, pop, terminal]

private def zeroTickRun (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (supported : TlsEngine.Supported w k cfg) (fits : cfg.Fits) : TlsEngine.Run w k cfg where
  states _ := (TlsEngine.initial cfg).connection
  inputs _ := .tick 0
  effects _ := []
  supported := supported
  initial := rfl
  step _ := by
    simpa [TlsEngine.initial] using (TlsEngine.Step.tick (w := w) (k := k) (cfg := cfg)
      (TlsEngine.initial cfg).connection 0 (by simpa [TlsEngine.initial] using fits.startTime))

/-- Zero ticks alone satisfy the machine clock bound and leave the initial
client flight unstarted, so local progress needs a scheduling premise. -/
theorem zero_ticks_do_not_establish_obligation (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (cfg : TlsEngine.Config) (supported : TlsEngine.Supported w k cfg) (fits : cfg.Fits)
    (client : cfg.side = .client) :
    ¬ TlsEngine.Obligation w k cfg (zeroTickRun w k cfg supported fits) := by
  intro obligated
  obtain ⟨_, _, progress⟩ := obligated.1 0 rfl rfl
    (by simp [zeroTickRun, TlsEngine.initial, TlsEngine.LocalTurn, client])
    (by simp [zeroTickRun, TlsEngine.initial])
  simp [zeroTickRun, TlsEngine.initial] at progress

private theorem zero_tick_stays {P : Type} {T : Usize} (rust : Transport (Session S P T) E N)
    (session : Session S P T) (read : rust.read = .Open session)
    (empty : session.tickets.deadlines.len = 0#usize) :
    TransportSessionEN.tick rust 0#u64 = ok (true, rust) := by
  have added := U64.checked_add_bv_spec rust.now_ms 0#u64
  have clock : U64.checked_add rust.now_ms 0#u64 = some rust.now_ms := by
    cases h : U64.checked_add rust.now_ms 0#u64 with
    | none => simp only [h] at added; scalar_tac
    | some now =>
      simp only [h] at added
      have same : now = rust.now_ms := by scalar_tac
      simp [same]
  have pop : fictionet_core.timers.TimerTable.pop_due session.tickets.deadlines rust.now_ms =
      ok (none, session.tickets.deadlines) := by
    simp [fictionet_core.timers.TimerTable.pop_due, empty]
  have unmodified : { rust with read := .Open session } = rust := by
    cases rust
    simp_all
  simp [TransportSessionEN.tick, clock, read, lift, tickets.Tickets.expire,
    tickets.Tickets.remove_due, pop, unmodified]

/-- The translated initial client can keep taking enabled zero ticks at a
fixed representable clock. Thus the scheduling gap is independent of clock
overflow, even under the Rust clock contract. -/
theorem zero_tick_scheduler_counterexample :
    let cfg := TlsEngine.HandshakeExample.config
    let w := TlsEngine.HandshakeExample.codec
    let k := TlsEngine.HandshakeExample.crypto
    ∃ (session : Session Unit Unit 4#usize) (rust : Transport (Session Unit Unit 4#usize) Unit 16#usize),
      tickets.Tickets.new Unit 4#usize = ok session.tickets ∧
      Transport.new Unit 16#usize session 0#u64 = ok (some rust) ∧
      Represents (fun _ => startLive ()) fixtureEffect cfg rust (TlsEngine.initial cfg) ∧
      TransportSessionEN.tick rust 0#u64 = ok (true, rust) ∧
      ∃ run : TlsEngine.Run w k cfg,
        (∀ n, run.states n = (TlsEngine.initial cfg).connection ∧ run.inputs n = .tick 0) ∧
        ¬ TlsEngine.Obligation w k cfg run := by
  dsimp only
  obtain ⟨rows, rs, _⟩ := TableProofs.new_spec Unit Unit 4#usize
  obtain ⟨deadlines, made, empty, _⟩ := TimersProofs.new_spec 4#usize 4#usize
  let cache : tickets.Tickets Unit 4#usize := ⟨rows, deadlines, Array.repeat 4#usize 0#usize, 0#usize⟩
  let session : Session Unit Unit 4#usize := ⟨(), cache⟩
  obtain ⟨rust, started, read, related⟩ := transport_starts (N := 16#usize)
    (fun _ : Session Unit Unit 4#usize => startLive ()) fixtureEffect
    TlsEngine.HandshakeExample.config session 0#u64 rfl rfl (by decide) rfl
  have emptyTimers : session.tickets.deadlines.len = 0#usize := by
    change deadlines.len = 0#usize
    scalar_tac
  have fits : TlsEngine.HandshakeExample.config.Fits := TlsEngine.config_fits
  exact ⟨session, rust, by simp [tickets.Tickets.new, rs, made, session, cache], started, related,
    zero_tick_stays rust session read emptyTimers, zeroTickRun _ _ _ TlsEngine.HandshakeExample.supported fits,
    fun _ => ⟨rfl, rfl⟩, zero_ticks_do_not_establish_obligation _ _ _ _ fits rfl⟩

#print axioms holds_record_spec
#print axioms queued_records_spec
#print axioms alert_room_spec
#print axioms take_records_spec

end TlsRust.TransportProofs
