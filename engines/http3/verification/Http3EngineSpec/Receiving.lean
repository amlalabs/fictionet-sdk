import Http3EngineSpec.StreamService
import ByteStream

/-!
Receive ownership at the stream-service boundary.

RFC 9000 sections 2.2 and 4.1 require advertised receive space to remain
backed even when bytes arrive out of order. Each admitted stream owns a fixed
reassembly span and a fixed lease span. One read and one data notice can be
outstanding on that stream. Other streams have independent spans and slots.
The stream-admission budget must include both spans before publishing credit.

A read reserves its result slot before data arrives. Delivery can use any
currently readable prefix, including a chunk smaller than the requested size.
It does not wait for a full frame and does not renew wire credit. Only return
of the exposed lease renews credit, by the actual returned byte count. This
keeps QPACK-blocked bytes charged, as required by RFC 9204 section 2.2.1.

`ByteStream.ReceiveBuffer` owns ordered reassembly and `ByteStream.Credit`
owns cumulative offsets. Physical storage, unread wire liability, and final
size are distinct. A reset's connection charge remains a provider duty through
`Credit.chargeStream`; freeing a receive span cannot subtract that charge.
-/

namespace Http3Stream

inductive ReceiveSlot where
  | idle
  | reading (token : Token) (maximum : Nat)
  | leased (token : Token) (offset : Nat) (bytes : Bytes) (notice : Bool)
  deriving DecidableEq, Repr

structure Receiving where
  key : Key
  window : Nat
  buffer : ByteStream.ReceiveBuffer UInt8
  credit : ByteStream.Credit
  released : Nat := 0
  next : Nat := 0
  slot : ReceiveSlot := .idle
  closed : Bool := false
  deriving DecidableEq, Repr

namespace Receiving

def initial (key : Key) (window : Nat) : Receiving :=
  let window := min window (streamBound - 1)
  { key, window, buffer := .empty window 0, credit := ⟨window, 0⟩ }

inductive Answer where
  | accepted | quiet | blocked
  | refused (reason : Refusal)
  | flowControl
  deriving DecidableEq, Repr

/-- The sole data notice contains a lease handle. Its octets are the lease
span's contents, not a second retained allocation in the notice queue. -/
structure Delivery where
  token : Token
  offset : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

def read (s : Receiving) (maximum : Nat) : Answer × Receiving :=
  if s.closed then (.refused .closed, s)
  else if maximum = 0 ∨ s.window < maximum then (.refused .invalid, s)
  else if counterBound ≤ s.next then (.refused .exhausted, s)
  else match s.slot with
    | .idle =>
      let token := ⟨s.key, .receive, s.next⟩
      (.accepted, { s with next := s.next + 1, slot := .reading token maximum })
    | _ => (.blocked, s)

/-- Storage fit follows from the credit invariant; this operation does not
silently trim a peer's allowed bytes. Conflicting retransmissions keep the
first accepted byte, a permitted QUIC receive-buffer policy. -/
def receive (s : Receiving) (segment : ByteStream.OffsetData UInt8) : Answer × Receiving :=
  if s.closed then (.refused .closed, s)
  else if s.credit.limit < segment.stop then (.flowControl, s)
  else (.accepted, { s with
    buffer := s.buffer.store segment
    credit := s.credit.chargeTo segment.stop })

/-- Positive available data is delivered immediately into the pre-reserved
slot. An idle or occupied slot never consumes another byte. The scalar guard
ends local admission before an offset could leave the wire integer domain. -/
def deliver (s : Receiving) : Answer × Receiving :=
  if s.closed then (.refused .closed, s)
  else match s.slot with
    | .reading token maximum =>
      let taken := s.buffer.take maximum
      if taken.1.isEmpty then (.quiet, s)
      else if streamBound ≤ taken.2.base then (.refused .exhausted, s)
      else (.accepted, { s with
        buffer := taken.2
        slot := .leased token s.buffer.base taken.1 true })
    | _ => (.quiet, s)

def pull (s : Receiving) : Option Delivery × Receiving :=
  match s.slot with
  | .leased token offset bytes true =>
    (some ⟨token, offset, bytes⟩, { s with slot := .leased token offset bytes false })
  | _ => (none, s)

/-- A release is legal after closure and across epoch changes. It renews
only the current attempt's credit, and never past the QUIC integer maximum.
The application cannot release an unpulled notice or release a token twice. -/
def release (s : Receiving) (token : Token) : Answer × Receiving :=
  match s.slot with
  | .leased owned _ bytes false =>
    if owned ≠ token then (.refused .missing, s)
    else
      let current := token.key = s.key
      let returned := if current then s.released + bytes.length else s.released
      let limit := min (returned + s.window) (streamBound - 1)
      (.accepted, { s with
        slot := .idle
        released := returned
        credit := if current ∧ s.closed = false then s.credit.raise limit else s.credit })
  | _ => (.refused .occupied, s)

/-- Unexposed read demand can be cancelled without changing advertised
wire credit or exposing an empty lease. -/
def cancelRead (s : Receiving) : Answer × Receiving :=
  match s.slot with
  | .reading _ _ => (.accepted, { s with slot := .idle })
  | _ => (.quiet, s)

def close (s : Receiving) : Receiving :=
  { (s.cancelRead).2 with closed := true }

/-- A bounded attempt counter never wraps. The old lease span remains
occupied until its owner returns it; its release cannot grant new-attempt
credit. The provider's early-data profile decides when restart is legal. -/
def restart (s : Receiving) : Answer × Receiving :=
  if s.closed = false then (.refused .invalid, s)
  else if counterBound ≤ s.key.epoch + 1 then (.refused .exhausted, s)
  else
    let fresh := initial ⟨s.key.epoch + 1, s.key.stream⟩ s.window
    let slot := match s.slot with
      | .leased token offset bytes notice => .leased token offset bytes notice
      | _ => .idle
    (.accepted, { fresh with next := s.next, slot })

/-- The ownership equation is local, finite, and executable: one live
lease accounts for exactly the bytes removed from this attempt's buffer but
not returned by the application. Old-attempt leases occupy storage only. -/
def Owned (s : Receiving) : Prop :=
  match s.slot with
  | .leased token _ bytes _ =>
    if token.key = s.key then s.buffer.base = s.released + bytes.length
    else s.buffer.base = s.released
  | _ => s.buffer.base = s.released

def SlotBounded (s : Receiving) : Prop :=
  match s.slot with
  | .idle => True
  | .reading token maximum =>
    token.key = s.key ∧ token.use = .receive ∧ token.serial < s.next ∧
    0 < maximum ∧ maximum ≤ s.window
  | .leased token offset bytes _ =>
    token.key.epoch ≤ s.key.epoch ∧ token.key.stream = s.key.stream ∧
    token.use = .receive ∧ token.serial < s.next ∧ offset < streamBound ∧
    bytes.length ≤ s.window

def Bounded (s : Receiving) : Prop :=
  s.buffer.capacity = s.window ∧ s.window < streamBound ∧
  s.buffer.base < streamBound ∧ s.credit.used < streamBound ∧
  0 ≤ s.credit.limit ∧ s.credit.limit < streamBound ∧
  s.credit.limit ≤ s.released + s.window ∧ s.released ≤ s.buffer.base ∧
  s.next ≤ counterBound ∧ s.SlotBounded ∧ s.Owned

theorem initial_bounded (key : Key) (window : Nat) : (initial key window).Bounded := by
  simp [initial, Bounded, ByteStream.ReceiveBuffer.capacity,
    ByteStream.ReceiveBuffer.empty, SlotBounded, Owned]
  have bound : 0 < streamBound := by decide
  have := Nat.min_le_right window (streamBound - 1)
  omega

theorem credit_fits {s : Receiving} (h : s.Bounded)
    (segment : ByteStream.OffsetData UInt8) (allowed : (segment.stop : Int) ≤ s.credit.limit) :
    ¬ s.buffer.Overflows segment := by
  apply ByteStream.Credit.fits_of_limit s.buffer s.credit segment _ allowed
  rw [ByteStream.ReceiveBuffer.rightEdge, h.1]
  have := h.2.2.2.2.2.2.1
  have := h.2.2.2.2.2.2.2.1
  omega

theorem receive_bounded {s : Receiving} (h : s.Bounded)
    (segment : ByteStream.OffsetData UInt8) : (s.receive segment).2.Bounded := by
  unfold receive
  split <;> try exact h
  split <;> try exact h
  rename_i allowed
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, slot, owned⟩
  refine ⟨?_, window, base, ?_, nonneg, limit, backed, returned, serial, ?_, ?_⟩
  · exact (ByteStream.ReceiveBuffer.capacity_store _ _).trans capacity
  · simp only [ByteStream.Credit.chargeTo]
    omega
  · exact slot
  · exact owned

theorem read_bounded {s : Receiving} (h : s.Bounded) (maximum : Nat) :
    (s.read maximum).2.Bounded := by
  unfold read
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  rename_i idle
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, _, owned⟩
  refine ⟨capacity, window, base, used, nonneg, limit, backed, returned, ?_, ?_, ?_⟩
  · simp only
    omega
  · simp only [SlotBounded]
    exact ⟨trivial, trivial, by omega, by omega, by omega⟩
  · simpa [Owned, idle] using owned

theorem deliver_bounded {s : Receiving} (h : s.Bounded) : s.deliver.2.Bounded := by
  unfold deliver
  split <;> try exact h
  split <;> try exact h
  rename_i token maximum reading
  dsimp only
  split <;> try exact h
  split <;> try exact h
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, slot, owned⟩
  simp only [SlotBounded, reading] at slot
  simp only [Owned, reading] at owned
  rcases slot with ⟨key, use, name, _, amount⟩
  refine ⟨(ByteStream.ReceiveBuffer.capacity_take _ _).trans capacity, window,
    by simpa using (show ¬ streamBound ≤ (s.buffer.take maximum).2.base by assumption),
    used, nonneg, limit, backed, ?_, serial, ?_, ?_⟩
  · rw [ByteStream.ReceiveBuffer.base_take]
    dsimp only
    omega
  · simp only [SlotBounded]
    refine ⟨?_, ?_, use, name, base, ?_⟩
    · rw [key]
      exact Nat.le_refl _
    · rw [key]
    · rw [ByteStream.ReceiveBuffer.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) amount
  · simp only [Owned, key, ↓reduceIte, ByteStream.ReceiveBuffer.base_take,
      ByteStream.ReceiveBuffer.length_take]
    omega

theorem deliver_credit (s : Receiving) : s.deliver.2.credit = s.credit := by
  unfold deliver
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> try rfl
  split <;> rfl

theorem pull_bounded {s : Receiving} (h : s.Bounded) : s.pull.2.Bounded := by
  unfold pull
  split <;> try exact h
  rename_i token offset bytes leased
  simpa [Bounded, SlotBounded, Owned, leased] using h

theorem cancelRead_bounded {s : Receiving} (h : s.Bounded) : s.cancelRead.2.Bounded := by
  unfold cancelRead
  split <;> try exact h
  rename_i token maximum reading
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, _, owned⟩
  refine ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, trivial, ?_⟩
  simpa [Owned, reading] using owned

theorem close_bounded {s : Receiving} (h : s.Bounded) : s.close.Bounded :=
  cancelRead_bounded h

theorem release_bounded {s : Receiving} (h : s.Bounded) (token : Token) :
    (s.release token).2.Bounded := by
  unfold release
  split <;> try exact h
  rename_i ownedToken offset bytes leased
  split <;> try exact h
  rename_i same
  have same : ownedToken = token := by simpa using same
  subst ownedToken
  rcases h with ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, _, owned⟩
  simp only [Owned, leased] at owned
  by_cases current : token.key = s.key
  · simp only [current, ↓reduceIte] at owned ⊢
    split
    · simp only [Bounded, ByteStream.Credit.raise, SlotBounded, Owned]
      have maxBound : min (s.released + bytes.length + s.window) (streamBound - 1) < streamBound := by
        have := Nat.min_le_right (s.released + bytes.length + s.window) (streamBound - 1)
        omega
      have newBacked := Nat.min_le_left (s.released + bytes.length + s.window) (streamBound - 1)
      exact ⟨capacity, window, base, used, by omega, by omega, by omega,
        by omega, serial, trivial, by omega⟩
    · simp only [Bounded, SlotBounded, Owned]
      exact ⟨capacity, window, base, used, nonneg, limit, by omega, by omega,
        serial, trivial, by omega⟩
  · simp only [current, ↓reduceIte, false_and] at owned ⊢
    exact ⟨capacity, window, base, used, nonneg, limit, backed, returned, serial, trivial, owned⟩

theorem restart_bounded {s : Receiving} (h : s.Bounded) : s.restart.2.Bounded := by
  unfold restart
  split <;> try exact h
  split <;> try exact h
  rcases h with ⟨_, window, _, _, _, _, _, _, serial, slot, _⟩
  have limited : min s.window (streamBound - 1) = s.window := Nat.min_eq_left (by omega)
  have positive : 0 < streamBound := by decide
  cases hs : s.slot with
  | idle =>
    simp [initial, Bounded, limited, SlotBounded, Owned, ByteStream.ReceiveBuffer.empty,
      ByteStream.ReceiveBuffer.capacity, serial, window, positive]
  | reading token maximum =>
    simp [initial, Bounded, limited, SlotBounded, Owned, ByteStream.ReceiveBuffer.empty,
      ByteStream.ReceiveBuffer.capacity, serial, window, positive]
  | leased token offset bytes notice =>
    simp only [SlotBounded, hs] at slot
    have old : token.key ≠ ⟨s.key.epoch + 1, s.key.stream⟩ := by
      intro eq
      have epoch := congrArg Key.epoch eq
      simp only at epoch
      have := slot.1
      omega
    simp only [initial, limited, Bounded,
      ByteStream.ReceiveBuffer.empty, SlotBounded, Owned, old, ↓reduceIte]
    refine ⟨?_, window, positive, positive, by omega, by exact_mod_cast window,
      by omega, Nat.le_refl _, serial, ?_, trivial⟩
    · simp [ByteStream.ReceiveBuffer.capacity]
    · exact ⟨by have := slot.1; omega, slot.2⟩

inductive Action where
  | read (maximum : Nat)
  | receive (segment : ByteStream.OffsetData UInt8)
  | deliver | pull
  | release (token : Token)
  | cancelRead | close | restart
  deriving DecidableEq, Repr

inductive Observation where
  | answer (value : Answer)
  | data (value : Option Delivery)
  deriving DecidableEq, Repr

def call (s : Receiving) : Action → Observation × Receiving
  | .read maximum => let result := s.read maximum; (.answer result.1, result.2)
  | .receive segment => let result := s.receive segment; (.answer result.1, result.2)
  | .deliver => let result := s.deliver; (.answer result.1, result.2)
  | .pull => let result := s.pull; (.data result.1, result.2)
  | .release token => let result := s.release token; (.answer result.1, result.2)
  | .cancelRead => let result := s.cancelRead; (.answer result.1, result.2)
  | .close => (.answer (if s.closed then .quiet else .accepted), s.close)
  | .restart => let result := s.restart; (.answer result.1, result.2)

theorem call_bounded {s : Receiving} (h : s.Bounded) (a : Action) : (call s a).2.Bounded := by
  cases a with
  | read maximum => exact read_bounded h maximum
  | receive segment => exact receive_bounded h segment
  | deliver => exact deliver_bounded h
  | pull => exact pull_bounded h
  | release token => exact release_bounded h token
  | cancelRead => exact cancelRead_bounded h
  | close => exact close_bounded h
  | restart => exact restart_bounded h

def run (s : Receiving) : List Action → Receiving
  | [] => s
  | action :: rest => run (call s action).2 rest

theorem run_bounded {s : Receiving} (h : s.Bounded) (actions : List Action) :
    (run s actions).Bounded := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (call_bounded h a)

theorem every_schedule (key : Key) (window : Nat) (actions : List Action) :
    (run (initial key window) actions).Bounded := run_bounded (initial_bounded _ _) _

/-- A ghost stream function describes provenance, including leases belonging
to an older attempt. It is not reconstructed or retained by the runtime. -/
def Agrees (stream : Key → Nat → UInt8) (s : Receiving) : Prop :=
  s.buffer.Agrees (stream s.key) ∧ match s.slot with
  | .leased token offset bytes _ =>
    bytes = (List.range bytes.length).map (fun i => stream token.key (offset + i))
  | _ => True

theorem initial_agrees (stream : Key → Nat → UInt8) (key : Key) (window : Nat) :
    Agrees stream (initial key window) := ⟨ByteStream.ReceiveBuffer.agrees_empty _ _ _, trivial⟩

theorem receive_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) (segment : ByteStream.OffsetData UInt8)
    (input : segment.Agrees (stream s.key)) : Agrees stream (s.receive segment).2 := by
  unfold receive
  split <;> try exact h
  split <;> try exact h
  exact ⟨ByteStream.ReceiveBuffer.agrees_store h.1 input, h.2⟩

theorem read_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) (maximum : Nat) : Agrees stream (s.read maximum).2 := by
  unfold read
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  exact ⟨h.1, trivial⟩

theorem deliver_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (bounded : s.Bounded) (h : Agrees stream s) : Agrees stream s.deliver.2 := by
  unfold deliver
  split <;> try exact h
  split <;> try exact h
  rename_i token maximum reading
  dsimp only
  split <;> try exact h
  split <;> try exact h
  have slot := bounded.2.2.2.2.2.2.2.2.2.1
  simp only [SlotBounded, reading] at slot
  refine ⟨ByteStream.ReceiveBuffer.agrees_take h.1 maximum, ?_⟩
  change (s.buffer.take maximum).1 = _
  rw [ByteStream.ReceiveBuffer.length_take, slot.1]
  exact ByteStream.ReceiveBuffer.take_stream h.1 maximum

theorem pull_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) : Agrees stream s.pull.2 := by
  unfold pull
  split <;> try exact h
  rename_i token offset bytes leased
  simpa [Agrees, leased] using h

theorem pulled_bytes {stream : Key → Nat → UInt8} {s : Receiving} {delivery : Delivery}
    (h : Agrees stream s) (pulled : s.pull.1 = some delivery) :
    delivery.bytes = (List.range delivery.bytes.length).map
      (fun i => stream delivery.token.key (delivery.offset + i)) := by
  unfold pull at pulled
  split at pulled
  · rename_i token offset bytes leased
    cases pulled
    simpa [leased] using h.2
  · cases pulled

theorem release_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) (token : Token) : Agrees stream (s.release token).2 := by
  unfold release
  split <;> try exact h
  split <;> try exact h
  exact ⟨h.1, trivial⟩

theorem cancelRead_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) : Agrees stream s.cancelRead.2 := by
  unfold cancelRead
  split <;> try exact h
  exact ⟨h.1, trivial⟩

theorem close_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) : Agrees stream s.close := cancelRead_agrees h

theorem restart_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (h : Agrees stream s) : Agrees stream s.restart.2 := by
  unfold restart
  split <;> try exact h
  split <;> try exact h
  cases hs : s.slot <;> refine ⟨ByteStream.ReceiveBuffer.agrees_empty _ _ _, ?_⟩
  · trivial
  · trivial
  · simpa [Agrees, hs] using h.2

def InputAgrees (stream : Key → Nat → UInt8) (s : Receiving) : Action → Prop
  | .receive segment => segment.Agrees (stream s.key)
  | _ => True

theorem call_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (bounded : s.Bounded) (h : Agrees stream s) (action : Action)
    (input : InputAgrees stream s action) : Agrees stream (call s action).2 := by
  cases action with
  | read maximum => exact read_agrees h maximum
  | receive segment => exact receive_agrees h segment input
  | deliver => exact deliver_agrees bounded h
  | pull => exact pull_agrees h
  | release token => exact release_agrees h token
  | cancelRead => exact cancelRead_agrees h
  | close => exact close_agrees h
  | restart => exact restart_agrees h

def InputsAgree (stream : Key → Nat → UInt8) (s : Receiving) : List Action → Prop
  | [] => True
  | action :: rest => InputAgrees stream s action ∧ InputsAgree stream (call s action).2 rest

theorem run_agrees {stream : Key → Nat → UInt8} {s : Receiving}
    (bounded : s.Bounded) (h : Agrees stream s) (actions : List Action)
    (input : InputsAgree stream s actions) : Agrees stream (run s actions) := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih =>
    exact ih (call_bounded bounded a) (call_agrees bounded h a input.1) input.2

def leaseBytes (s : Receiving) : Nat :=
  match s.slot with
  | .leased _ _ bytes _ => bytes.length
  | _ => 0

theorem storage_bound {s : Receiving} (bounded : s.Bounded) :
    s.buffer.capacity + s.leaseBytes ≤ 2 * s.window := by
  have slot := bounded.2.2.2.2.2.2.2.2.2.1
  rw [bounded.1]
  cases hs : s.slot <;> simp only [leaseBytes, hs, SlotBounded] at slot ⊢ <;> omega

theorem receive_admits (s : Receiving) (segment : ByteStream.OffsetData UInt8)
    (live : s.closed = false) (allowed : (segment.stop : Int) ≤ s.credit.limit) :
    (s.receive segment).1 = .accepted := by
  simp [receive, live, Int.not_lt.mpr allowed]

theorem read_admits (s : Receiving) (maximum : Nat) (live : s.closed = false)
    (free : s.slot = .idle) (positive : 0 < maximum) (room : maximum ≤ s.window)
    (names : s.next < counterBound) : (s.read maximum).1 = .accepted := by
  simp [read, live, free, Nat.ne_of_gt positive, Nat.not_lt.mpr room, Nat.not_le.mpr names]

theorem deliver_admits (s : Receiving) (token : Token) (maximum : Nat)
    (live : s.closed = false) (waiting : s.slot = .reading token maximum)
    (data : (s.buffer.take maximum).1.isEmpty = false)
    (offset : (s.buffer.take maximum).2.base < streamBound) : s.deliver.1 = .accepted := by
  simp [deliver, live, waiting, data, Nat.not_le.mpr offset]

theorem release_once {s next : Receiving} {token : Token}
    (accepted : s.release token = (.accepted, next)) :
    (next.release token).1 = .refused .occupied := by
  unfold release at accepted
  split at accepted
  · split at accepted
    · cases (Prod.mk.inj accepted).1
    · cases accepted
      rfl
  · cases (Prod.mk.inj accepted).1

def KeyBounded (s : Receiving) : Prop :=
  s.key.epoch < counterBound ∧ s.key.stream < streamBound

theorem call_key_bounded {s : Receiving} (h : s.KeyBounded) (action : Action) :
    (call s action).2.KeyBounded := by
  cases action with
  | read n =>
    simp only [call, read]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    split <;> exact h
  | receive segment =>
    simp only [call, receive]
    split <;> try exact h
    split <;> exact h
  | deliver =>
    simp only [call, deliver]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    split <;> exact h
  | pull =>
    simp only [call, pull]
    split <;> exact h
  | release token =>
    simp only [call, release]
    split <;> try exact h
    split <;> exact h
  | cancelRead =>
    simp only [call, cancelRead]
    split <;> exact h
  | close =>
    simp only [call, close, cancelRead]
    split <;> exact h
  | restart =>
    simp only [call, restart]
    split <;> try exact h
    split <;> try exact h
    exact ⟨by dsimp [initial]; omega, h.2⟩

theorem run_key_bounded {s : Receiving} (h : s.KeyBounded) (actions : List Action) :
    (run s actions).KeyBounded := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (call_key_bounded h a)

structure Implementation (σ : Type) where
  start : Key → Nat → σ
  call : σ → Action → Observation × σ
  view : σ → Receiving

structure Obligations {σ : Type} (i : Implementation σ) : Prop where
  start : ∀ key window, i.view (i.start key window) = initial key window
  call : ∀ state action,
    let result := call (i.view state) action
    let observed := i.call state action
    observed.1 = result.1 ∧ i.view observed.2 = result.2

def reference : Implementation Receiving where
  start := initial
  call := call
  view := id

theorem reference_meets : Obligations reference := ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Examples

def key : Key := ⟨0, 0⟩
def token : Token := ⟨key, .receive, 0⟩
def start : Receiving := initial key 4
def reading : Receiving := (start.read 4).2
def received : Receiving := (reading.receive ⟨0, [1, 2]⟩).2
def notified : Receiving := received.deliver.2
def exposed : Receiving := notified.pull.2
def returned : Receiving := (exposed.release token).2

example : received.buffer.readable = [1, 2] ∧ received.credit.limit = 4 := by decide
example : notified.slot = .leased token 0 [1, 2] true ∧ notified.credit.limit = 4 := by decide
example : notified.pull.1 = some ⟨token, 0, [1, 2]⟩ := by decide
example : (notified.release token).1 = .refused .occupied := by decide
example : (exposed.read 1).1 = .blocked := by decide
example : (exposed.receive ⟨4, [3]⟩).1 = .flowControl := by decide
example : returned.credit.limit = 6 ∧ returned.released = 2 ∧
    returned.buffer.base = 2 ∧ returned.slot = .idle := by decide
example : (returned.release token).1 = .refused .occupied := by decide
example : (returned.receive ⟨4, [3, 4]⟩).1 = .accepted := by decide
example : (returned.read 5).1 = .refused .invalid := by decide

def restarted : Receiving := exposed.close.restart.2
example : restarted.key = ⟨1, 0⟩ ∧ restarted.slot = exposed.slot ∧
    restarted.credit.limit = 4 := by decide
example : (restarted.release token).1 = .accepted ∧
    (restarted.release token).2.credit.limit = 4 ∧
    (restarted.release token).2.released = 0 := by decide
example : ({ exposed.close with key := ⟨counterBound - 1, 0⟩ }).restart.1 =
    .refused .exhausted := by decide

def schedule : List Action :=
  [.read 4, .receive ⟨1, [2]⟩, .deliver, .receive ⟨0, [1]⟩, .deliver,
    .pull, .release token, .read 2, .receive ⟨2, [3, 4]⟩, .deliver, .pull]

example : (run start schedule).slot = .leased ⟨key, .receive, 1⟩ 2 [3, 4] false ∧
    (run start schedule).credit.limit = 6 ∧ (run start schedule).buffer.base = 4 := by decide

end Examples

#print axioms credit_fits
#print axioms deliver_credit
#print axioms every_schedule
#print axioms run_agrees
#print axioms pulled_bytes
#print axioms storage_bound
#print axioms run_key_bounded
#print axioms release_once
#print axioms reference_meets

end Receiving

end Http3Stream
