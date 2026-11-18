import FictionetEngineTls
import Queue
import Timers
import TlsEngineSpec

open Aeneas Aeneas.Std Result
open fictionet_engine_tls transport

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
    exact ⟨q', by simp [Transport.push_terminal, push], held'⟩
  · omega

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
    simpa [terminal, effect, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending
        [.truncatedEnd, .failed 80, .closeWrite] .transportEnd
        (.truncatedEnd state hread.2.1 hread.1) (by simp [TlsEngine.erase, hread.1]; omega) :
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
    simpa using (TlsEngine.Transition.input state state pending [] .transportEnd
      (.cleanEnd state hread.2.1) (by simpa using count) :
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
    simpa using (TlsEngine.Transition.input state state pending [] .transportEnd
      (.cleanEnd state closed) (by simpa using count) :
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
    simpa [terminal, effect, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending _ .transportFailure
        move (by simp [TlsEngine.erase, hread.1]; omega) :
        TlsEngine.Transition w k cfg ⟨state, pending⟩ (.input .transportFailure) .silent _)
  | Closed s =>
    simp only [status] at hread
    obtain ⟨next, run, related⟩ := fail_rep rep false
    have move : TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state)
        [.failed 80, .closeWrite] := by
      simpa [hread.1, hread.2.1] using (TlsEngine.Step.transportFailure state :
        TlsEngine.Step w k cfg state .transportFailure (TlsEngine.erase state) _)
    refine ⟨next, _, by simpa [status] using run, ?_, related⟩
    simpa [terminal, effect, TlsEngine.erase, hread.1] using
      (TlsEngine.Transition.input state (TlsEngine.erase state) pending _ .transportFailure
        move (by simp [TlsEngine.erase, hread.1]; omega) :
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
    simpa [failed] using (TlsEngine.Transition.input state state pending [] .transportFailure
      move (by simpa [failed] using count) :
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

/-- The raw RFC relation takes a mathematical tick even when its result
outgrows the machine clock. The supported run domain must guard the
interface for the two-sided refusal theorem. -/
theorem tick_overflow_raw_spec_enabled {P : Type} {T : Usize}
    (live : Session S P T → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (rust : Transport (Session S P T) E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec) (elapsed : U64)
    (overflow : U64.max < rust.now_ms.val + elapsed.val) :
    TransportSessionEN.tick rust elapsed = ok (false, rust) ∧
      ∃ target, TlsEngine.Transition w k cfg spec (.input (.tick elapsed.val)) .silent target := by
  refine ⟨tick_clock_refuses rust elapsed overflow, ?_⟩
  rcases spec with ⟨c, pending⟩
  obtain ⟨queue, held, listed, _⟩ := rep.2.2.2
  change pending = _ at listed
  have room : pending.length ≤ cfg.outputLimit := by
    rw [listed, List.length_map, rep.1]
    exact held.2.1
  let next := { c with nowMs := c.nowMs + elapsed.val, tickets := c.tickets.filter fun p =>
    c.nowMs + elapsed.val - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
    c.nowMs + elapsed.val - p.authenticationAt ≤ cfg.ticketMaterialLifetime }
  have preserve : (next.failed && !c.failed) = false := by
    change (c.failed && !c.failed) = false
    cases c.failed <;> rfl
  have step : TlsEngine.Step w k cfg c (.tick elapsed.val) next [] := .tick c elapsed.val
  exact ⟨⟨next, pending⟩, by
    simpa only [preserve, Bool.false_eq_true, ↓reduceIte, List.append_nil] using
      (TlsEngine.Transition.input c next pending [] (.tick elapsed.val) step
        (by simpa only [preserve, Bool.false_eq_true, ↓reduceIte, List.append_nil] using room) :
      TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input (.tick elapsed.val)) .silent _)⟩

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
    have advance : TlsEngine.Step w k cfg state (.tick elapsed.val) target [] := by
      simpa [target, noTickets] using (TlsEngine.Step.tick state elapsed.val :
        TlsEngine.Step w k cfg state (.tick elapsed.val) _ [])
    refine ⟨{ rust with now_ms := now }, ⟨target, pending⟩,
      by simp [TransportSessionEN.tick, bound, failed, lift], ?_, cap, space, ?_, queue, held, view, outgoing⟩
    · simpa [target, hasFailed] using
        (TlsEngine.Transition.input state target pending [] (.tick elapsed.val) advance
          (by simpa [target, hasFailed] using count) :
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

private def tickRun (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (supported : TlsEngine.Supported w k cfg) : TlsEngine.Run w k cfg where
  states n := { nowMs := cfg.startTimeMs + n }
  inputs _ := .tick 1
  effects _ := []
  supported := supported
  initial := by simp
  step n := by
    simpa [Nat.add_assoc] using (TlsEngine.Step.tick
      { nowMs := cfg.startTimeMs + n } 1 : TlsEngine.Step w k cfg _ (.tick 1) _ [])

/-- The local-turn obligation requires scheduling. A run that performs
only enabled clock advances never leaves the first client flight. -/
theorem ticks_do_not_establish_obligation (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (cfg : TlsEngine.Config) (supported : TlsEngine.Supported w k cfg) (client : cfg.side = .client) :
    ¬ TlsEngine.Obligation w k cfg (tickRun w k cfg supported) := by
  intro obligated
  have turn : TlsEngine.LocalTurn cfg ((tickRun w k cfg supported).states 0) := by
    simp [TlsEngine.LocalTurn, tickRun, client]
  obtain ⟨_, _, progresses⟩ := obligated.1 0 rfl rfl turn (by simp [tickRun])
  simp [tickRun] at progresses

private def zeroTickRun (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (supported : TlsEngine.Supported w k cfg) : TlsEngine.Run w k cfg where
  states _ := (TlsEngine.initial cfg).connection
  inputs _ := .tick 0
  effects _ := []
  supported := supported
  initial := rfl
  step _ := by
    simpa [TlsEngine.initial] using (TlsEngine.Step.tick (w := w) (k := k) (cfg := cfg)
      (TlsEngine.initial cfg).connection 0)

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
  refine ⟨session, rust, by simp [tickets.Tickets.new, rs, made, session, cache], started, related,
    zero_tick_stays rust session read emptyTimers, zeroTickRun _ _ _ TlsEngine.HandshakeExample.supported,
    fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro obligated
  have client : TlsEngine.HandshakeExample.config.side = .client := rfl
  obtain ⟨_, _, progress⟩ := obligated.1 0 rfl rfl
    (by simp [zeroTickRun, TlsEngine.initial, TlsEngine.LocalTurn, client])
    (by simp [zeroTickRun, TlsEngine.initial])
  simp [zeroTickRun, TlsEngine.initial] at progress

end TlsRust.TransportProofs
