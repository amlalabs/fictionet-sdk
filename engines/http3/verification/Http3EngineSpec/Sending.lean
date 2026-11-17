import Http3EngineSpec.StreamService
import ByteStream

/-!
Atomic send reservations at the stream-service boundary.

RFC 9000 sections 2.2 and 4.1 require both stream and connection send credit.
RFC 9204 section 2.1.3 requires enough flow-control credit for an entire
encoder instruction before writing any part. `reserve` checks both accounts
and the fixed local span together. Its pending grant already owns that space;
another stream cannot spend the connection credit it reserved.

`write` converts reserved credit to accepted bytes. `commit` releases any
unused reservation and publishes the accepted prefix. QPACK's caller reserves
the actual encoding length and commits only after writing that entire encoding.
An ordinary DATA writer can reserve a chunk. Returning a transmitted buffer
frees storage but grants no peer credit. A separate MAX update raises credit.

There is one grant or exposed buffer per stream. Its grant and data notices
occupy fixed slots. Stream admission owns this fixed span; connection admission
must budget all admitted spans and preserve the sum of stream reservations.
The conservation theorems below provide the update equation for that sum.
-/

namespace Http3Stream

structure SendCredit where
  credit : ByteStream.Credit
  reserved : Nat := 0
  deriving DecidableEq, Repr

namespace SendCredit

def initial (limit : Nat) : SendCredit := ⟨⟨min limit (streamBound - 1), 0⟩, 0⟩

def Bounded (c : SendCredit) : Prop :=
  0 ≤ c.credit.limit ∧ c.credit.limit < streamBound ∧
  (c.credit.used + c.reserved : Int) ≤ c.credit.limit

def raise (c : SendCredit) (limit : Nat) : SendCredit :=
  { c with credit := c.credit.raise (min limit (streamBound - 1)) }

theorem initial_bounded (limit : Nat) : (initial limit).Bounded := by
  have positive : 0 < streamBound := by decide
  have := Nat.min_le_right limit (streamBound - 1)
  simp only [initial, Bounded]
  omega

theorem raise_bounded {c : SendCredit} (h : c.Bounded) (limit : Nat) : (c.raise limit).Bounded := by
  have := Nat.min_le_right limit (streamBound - 1)
  simp only [raise, Bounded, ByteStream.Credit.raise]
  rcases h with ⟨nonneg, bounded, spent⟩
  omega

end SendCredit

inductive SendSlot where
  | idle
  | granted (token : Token) (offset capacity remaining : Nat) (bytes : Bytes) (notice : Bool)
  | leased (token : Token) (offset : Nat) (bytes : Bytes) (notice : Bool)
  deriving DecidableEq, Repr

structure Sending where
  key : Key
  capacity : Nat
  credit : ByteStream.Credit
  next : Nat := 0
  slot : SendSlot := .idle
  closed : Bool := false
  deriving DecidableEq, Repr

namespace Sending

def initial (key : Key) (capacity limit : Nat) : Sending :=
  { key, capacity := min capacity (streamBound - 1),
    credit := ⟨min limit (streamBound - 1), 0⟩ }

def reserved (s : Sending) : Nat :=
  match s.slot with
  | .granted _ _ _ remaining _ _ => remaining
  | _ => 0

def buffered (s : Sending) : Bytes :=
  match s.slot with
  | .granted _ _ _ _ bytes _ | .leased _ _ bytes _ => bytes
  | _ => []

inductive Answer where
  | accepted | quiet | blocked
  | tooLarge (maximum : Nat)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

structure Outcome where
  answer : Answer
  stream : Sending
  connection : SendCredit
  deriving DecidableEq, Repr

def unchanged (answer : Answer) (s : Sending) (c : SendCredit) : Outcome := ⟨answer, s, c⟩

def reserve (s : Sending) (c : SendCredit) (amount : Nat) : Outcome :=
  if s.closed then unchanged (.refused .closed) s c
  else if amount = 0 then unchanged (.refused .invalid) s c
  else if s.capacity < amount then unchanged (.tooLarge s.capacity) s c
  else if counterBound ≤ s.next then unchanged (.refused .exhausted) s c
  else match s.slot with
    | .idle =>
      if ¬ s.credit.Allows amount ∨ ¬ c.credit.Allows (c.reserved + amount) then
        unchanged .blocked s c
      else
        let token := ⟨s.key, .send, s.next⟩
        ⟨.accepted, { s with
          next := s.next + 1
          slot := .granted token s.credit.used amount amount [] true },
          { c with reserved := c.reserved + amount }⟩
    | _ => unchanged .blocked s c

structure Grant where
  token : Token
  capacity : Nat
  deriving DecidableEq, Repr

def pullGrant (s : Sending) : Option Grant × Sending :=
  match s.slot with
  | .granted token offset capacity remaining bytes true =>
    (some ⟨token, capacity⟩,
      { s with slot := .granted token offset capacity remaining bytes false })
  | _ => (none, s)

/-- A token cannot be used before its actual grant notice was pulled.
Every accepted fragment consumes the same reservation in both accounts. -/
def write (s : Sending) (c : SendCredit) (token : Token) (bytes : Bytes) : Outcome :=
  if s.closed then unchanged (.refused .closed) s c
  else match s.slot with
    | .granted owned offset capacity remaining previous false =>
      if owned ≠ token then unchanged (.refused .missing) s c
      else if remaining < bytes.length ∨ c.reserved < bytes.length then
        unchanged (.refused .invalid) s c
      else if bytes.isEmpty then unchanged .quiet s c
      else
        ⟨.accepted, { s with
          credit := s.credit.charge bytes.length
          slot := .granted token offset capacity (remaining - bytes.length) (previous ++ bytes) false },
          { credit := c.credit.charge bytes.length, reserved := c.reserved - bytes.length }⟩
    | _ => unchanged (.refused .occupied) s c

/-- Commit never discards bytes already accepted by `write`. Empty work
returns its reservation without manufacturing a stream-data notification. -/
def commit (s : Sending) (c : SendCredit) (token : Token) : Outcome :=
  if s.closed then unchanged (.refused .closed) s c
  else match s.slot with
    | .granted owned offset _ remaining bytes false =>
      if owned ≠ token then unchanged (.refused .missing) s c
      else if c.reserved < remaining then unchanged (.refused .invalid) s c
      else ⟨.accepted,
        { s with slot := if bytes.isEmpty then .idle else .leased token offset bytes true },
        { c with reserved := c.reserved - remaining }⟩
    | _ => unchanged (.refused .occupied) s c

structure Delivery where
  token : Token
  offset : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

def pullData (s : Sending) : Option Delivery × Sending :=
  match s.slot with
  | .leased token offset bytes true =>
    (some ⟨token, offset, bytes⟩, { s with slot := .leased token offset bytes false })
  | _ => (none, s)

/-- Completion by the lower provider returns storage only. Already accepted
stream offsets and the connection's cumulative charge never move backward. -/
def release (s : Sending) (token : Token) : Answer × Sending :=
  match s.slot with
  | .leased owned _ _ false =>
    if owned = token then (.accepted, { s with slot := .idle })
    else (.refused .missing, s)
  | _ => (.refused .occupied, s)

def raise (s : Sending) (limit : Nat) : Sending :=
  { s with credit := s.credit.raise (min limit (streamBound - 1)) }

/-- Closure cancels private work and unused reservations. It cannot reclaim
an exposed span. Accepted offsets survive, including unsent bytes, for the
provider's final-size accounting under RFC 9000 section 4.5. -/
def close (s : Sending) (c : SendCredit) : Outcome :=
  let slot := match s.slot with
    | .leased token offset bytes false => .leased token offset bytes false
    | _ => .idle
  ⟨if s.closed then .quiet else .accepted,
    { s with closed := true, slot }, { c with reserved := c.reserved - s.reserved }⟩

def SlotBounded (s : Sending) : Prop :=
  match s.slot with
  | .idle => True
  | .granted token offset capacity remaining bytes _ =>
    token.key = s.key ∧ token.use = .send ∧ token.serial < s.next ∧
    capacity ≤ s.capacity ∧ bytes.length + remaining = capacity ∧
    offset + bytes.length = s.credit.used
  | .leased token offset bytes _ =>
    token.key = s.key ∧ token.use = .send ∧ token.serial < s.next ∧
    bytes.length ≤ s.capacity ∧ offset + bytes.length = s.credit.used

def Bounded (s : Sending) : Prop :=
  s.capacity < streamBound ∧ s.next ≤ counterBound ∧
  0 ≤ s.credit.limit ∧ s.credit.limit < streamBound ∧
  (s.credit.used + s.reserved : Int) ≤ s.credit.limit ∧ s.SlotBounded

def Compatible (s : Sending) (c : SendCredit) : Prop := s.reserved ≤ c.reserved

theorem initial_bounded (key : Key) (capacity limit : Nat) :
    (initial key capacity limit).Bounded := by
  have positive : 0 < streamBound := by decide
  have := Nat.min_le_right capacity (streamBound - 1)
  have := Nat.min_le_right limit (streamBound - 1)
  simp [initial, Bounded, reserved, SlotBounded]
  omega

theorem reserve_bounded {s : Sending} {c : SendCredit}
    (hs : s.Bounded) (hc : c.Bounded) (amount : Nat) :
    (s.reserve c amount).stream.Bounded ∧ (s.reserve c amount).connection.Bounded := by
  unfold reserve
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  rename_i credit
  rcases hs with ⟨capacity, serial, nonneg, limit, _, _⟩
  rcases hc with ⟨cnonneg, climit, _⟩
  simp only [Bounded, SlotBounded, reserved, SendCredit.Bounded, ByteStream.Credit.Allows,
    List.length_nil] at credit ⊢
  constructor
  · exact ⟨capacity, by omega, nonneg, limit, by omega,
      trivial, trivial, by omega, by omega, by omega, by omega⟩
  · exact ⟨cnonneg, climit, by omega⟩

theorem pullGrant_bounded {s : Sending} (h : s.Bounded) : s.pullGrant.2.Bounded := by
  unfold pullGrant
  split <;> try exact h
  rename_i token offset capacity remaining bytes granted
  simpa [Bounded, SlotBounded, reserved, granted] using h

theorem write_bounded {s : Sending} {c : SendCredit}
    (hs : s.Bounded) (hc : c.Bounded) (token : Token) (bytes : Bytes) :
    (s.write c token bytes).stream.Bounded ∧ (s.write c token bytes).connection.Bounded := by
  unfold write
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  rename_i owned offset capacity remaining previous granted
  split <;> try exact ⟨hs, hc⟩
  rename_i same
  have same : owned = token := by simpa using same
  subst owned
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  rcases hs with ⟨size, serial, nonneg, limit, spent, slot⟩
  rcases hc with ⟨cnonneg, climit, cspent⟩
  simp only [SlotBounded, granted] at slot
  simp only [reserved, granted] at spent
  simp only [Bounded, SlotBounded, reserved, ByteStream.Credit.charge,
    SendCredit.Bounded, List.length_append]
  constructor
  · exact ⟨size, serial, nonneg, limit, by omega,
      slot.1, slot.2.1, slot.2.2.1, slot.2.2.2.1, by omega, by omega⟩
  · exact ⟨cnonneg, climit, by omega⟩

theorem commit_bounded {s : Sending} {c : SendCredit}
    (hs : s.Bounded) (hc : c.Bounded) (token : Token) :
    (s.commit c token).stream.Bounded ∧ (s.commit c token).connection.Bounded := by
  unfold commit
  split <;> try exact ⟨hs, hc⟩
  split <;> try exact ⟨hs, hc⟩
  rename_i owned offset capacity remaining bytes granted
  split <;> try exact ⟨hs, hc⟩
  rename_i same
  have same : owned = token := by simpa using same
  subst owned
  split <;> try exact ⟨hs, hc⟩
  rcases hs with ⟨size, serial, nonneg, limit, spent, slot⟩
  rcases hc with ⟨cnonneg, climit, cspent⟩
  simp only [SlotBounded, granted] at slot
  simp only [reserved, granted] at spent
  constructor
  · split
    · exact ⟨size, serial, nonneg, limit, by dsimp [reserved]; omega, trivial⟩
    · refine ⟨size, serial, nonneg, limit, by dsimp [reserved]; omega, ?_⟩
      exact ⟨slot.1, slot.2.1, slot.2.2.1, by have := slot.2.2.2; dsimp; omega, slot.2.2.2.2.2⟩
  · simp only [SendCredit.Bounded]
    exact ⟨cnonneg, climit, by omega⟩

theorem pullData_bounded {s : Sending} (h : s.Bounded) : s.pullData.2.Bounded := by
  unfold pullData
  split <;> try exact h
  rename_i token offset bytes leased
  simpa [Bounded, SlotBounded, reserved, leased] using h

theorem release_bounded {s : Sending} (h : s.Bounded) (token : Token) :
    (s.release token).2.Bounded := by
  unfold release
  split <;> try exact h
  rename_i owned offset bytes leased
  split <;> try exact h
  rcases h with ⟨size, serial, nonneg, limit, spent, _⟩
  refine ⟨size, serial, nonneg, limit, ?_, trivial⟩
  simpa [reserved, leased] using spent

theorem raise_bounded {s : Sending} (h : s.Bounded) (maximum : Nat) :
    (s.raise maximum).Bounded := by
  rcases h with ⟨size, serial, nonneg, limit, spent, slot⟩
  have maxBound := Nat.min_le_right maximum (streamBound - 1)
  have same : (s.raise maximum).reserved = s.reserved := rfl
  refine ⟨size, serial, ?_, ?_, ?_, slot⟩
  · dsimp [raise, ByteStream.Credit.raise]
    omega
  · dsimp [raise, ByteStream.Credit.raise]
    omega
  · rw [same]
    dsimp [raise, ByteStream.Credit.raise]
    omega

theorem close_bounded {s : Sending} {c : SendCredit} (hs : s.Bounded) (hc : c.Bounded) :
    (s.close c).stream.Bounded ∧ (s.close c).connection.Bounded := by
  rcases hs with ⟨size, serial, nonneg, limit, spent, slot⟩
  constructor
  · unfold close
    split
    · rename_i token offset bytes leased
      simpa [Bounded, SlotBounded, reserved, leased] using
        (show s.Bounded from ⟨size, serial, nonneg, limit, spent, slot⟩)
    · refine ⟨size, serial, nonneg, limit, ?_, trivial⟩
      dsimp [reserved]
      omega
  · rcases hc with ⟨cnonneg, climit, cspent⟩
    simp only [close, SendCredit.Bounded]
    exact ⟨cnonneg, climit, by omega⟩

/-- Updating one stream changes the connection by exactly the same number
of reserved and accepted bytes. The other streams' contributions stay fixed. -/
def Accounted (s : Sending) (c : SendCredit) (next : Outcome) : Prop :=
  next.stream.Compatible next.connection ∧
  next.connection.reserved + s.reserved = c.reserved + next.stream.reserved ∧
  next.connection.credit.used + s.credit.used = c.credit.used + next.stream.credit.used

theorem unchanged_accounted {s : Sending} {c : SendCredit}
    (h : s.Compatible c) (answer : Answer) : Accounted s c (unchanged answer s c) :=
  ⟨h, rfl, rfl⟩

theorem reserve_accounted {s : Sending} {c : SendCredit} (h : s.Compatible c) (amount : Nat) :
    Accounted s c (s.reserve c amount) := by
  unfold reserve
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  rename_i idle
  split <;> try exact unchanged_accounted h _
  simp [Accounted, Compatible, reserved, idle]

theorem write_accounted {s : Sending} {c : SendCredit} (h : s.Compatible c)
    (token : Token) (bytes : Bytes) : Accounted s c (s.write c token bytes) := by
  unfold write
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  rename_i owned offset capacity remaining previous granted
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  simp only [Compatible, reserved, granted] at h
  simp only [Accounted, Compatible, reserved, granted, ByteStream.Credit.charge]
  omega

theorem commit_accounted {s : Sending} {c : SendCredit} (h : s.Compatible c)
    (token : Token) : Accounted s c (s.commit c token) := by
  unfold commit
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  rename_i owned offset capacity remaining bytes granted
  split <;> try exact unchanged_accounted h _
  split <;> try exact unchanged_accounted h _
  by_cases empty : bytes.isEmpty = true
  · simp [Accounted, Compatible, reserved, granted, empty]
    omega
  · simp [Accounted, Compatible, reserved, granted, empty]
    omega

theorem close_accounted {s : Sending} {c : SendCredit} (h : s.Compatible c) :
    Accounted s c (s.close c) := by
  cases hs : s.slot with
  | idle => simp [close, Accounted, Compatible, reserved, hs]
  | granted token offset capacity remaining bytes notice =>
    simp only [Compatible, reserved, hs] at h
    simp [close, Accounted, Compatible, reserved, hs]
    omega
  | leased token offset bytes notice =>
    cases notice <;> simp [close, Accounted, Compatible, reserved, hs]

theorem other_streams_unchanged {s : Sending} {c : SendCredit} {next : Outcome}
    (h : Accounted s c next) (otherReserved otherAccepted : Nat)
    (reservations : c.reserved = s.reserved + otherReserved)
    (accepted : c.credit.used = s.credit.used + otherAccepted) :
    next.connection.reserved = next.stream.reserved + otherReserved ∧
    next.connection.credit.used = next.stream.credit.used + otherAccepted := by
  rcases h with ⟨_, held, sent⟩
  omega

structure State where
  stream : Sending
  connection : SendCredit
  deriving DecidableEq, Repr

def State.Bounded (s : State) : Prop :=
  s.stream.Bounded ∧ s.connection.Bounded ∧ s.stream.Compatible s.connection

inductive Action where
  | reserve (amount : Nat)
  | pullGrant
  | write (token : Token) (bytes : Bytes)
  | commit (token : Token)
  | pullData
  | release (token : Token)
  | streamCredit (maximum : Nat)
  | connectionCredit (maximum : Nat)
  | close
  deriving DecidableEq, Repr

inductive Observation where
  | answer (value : Answer)
  | grant (value : Option Grant)
  | data (value : Option Delivery)
  deriving DecidableEq, Repr

def outcome (result : Outcome) : Observation × State :=
  (.answer result.answer, ⟨result.stream, result.connection⟩)

def call (s : State) : Action → Observation × State
  | .reserve amount => outcome (s.stream.reserve s.connection amount)
  | .pullGrant =>
    let result := s.stream.pullGrant
    (.grant result.1, { s with stream := result.2 })
  | .write token bytes => outcome (s.stream.write s.connection token bytes)
  | .commit token => outcome (s.stream.commit s.connection token)
  | .pullData =>
    let result := s.stream.pullData
    (.data result.1, { s with stream := result.2 })
  | .release token =>
    let result := s.stream.release token
    (.answer result.1, { s with stream := result.2 })
  | .streamCredit maximum => (.answer .accepted, { s with stream := s.stream.raise maximum })
  | .connectionCredit maximum => (.answer .accepted, { s with connection := s.connection.raise maximum })
  | .close => outcome (s.stream.close s.connection)

theorem pullGrant_reserved (s : Sending) : s.pullGrant.2.reserved = s.reserved := by
  unfold pullGrant
  split <;> try rfl
  rename_i token offset capacity remaining bytes granted
  simp [reserved, granted]

theorem pullData_reserved (s : Sending) : s.pullData.2.reserved = s.reserved := by
  unfold pullData
  split <;> try rfl
  rename_i token offset bytes leased
  simp [reserved, leased]

theorem release_reserved (s : Sending) (token : Token) :
    (s.release token).2.reserved = s.reserved := by
  unfold release
  split <;> try rfl
  rename_i owned offset bytes leased
  split <;> try rfl
  simp [reserved, leased]

theorem call_bounded {s : State} (h : s.Bounded) (action : Action) : (call s action).2.Bounded := by
  rcases h with ⟨hs, hc, compatible⟩
  cases action with
  | reserve amount =>
    have bounded := reserve_bounded hs hc amount
    exact ⟨bounded.1, bounded.2, (reserve_accounted compatible amount).1⟩
  | write token bytes =>
    have bounded := write_bounded hs hc token bytes
    exact ⟨bounded.1, bounded.2, (write_accounted compatible token bytes).1⟩
  | commit token =>
    have bounded := commit_bounded hs hc token
    exact ⟨bounded.1, bounded.2, (commit_accounted compatible token).1⟩
  | close =>
    have bounded := close_bounded hs hc
    exact ⟨bounded.1, bounded.2, (close_accounted compatible).1⟩
  | pullGrant =>
    refine ⟨pullGrant_bounded hs, hc, ?_⟩
    simpa [call, Compatible, pullGrant_reserved] using compatible
  | pullData =>
    refine ⟨pullData_bounded hs, hc, ?_⟩
    simpa [call, Compatible, pullData_reserved] using compatible
  | release token =>
    refine ⟨release_bounded hs token, hc, ?_⟩
    simpa [call, Compatible, release_reserved] using compatible
  | streamCredit maximum => exact ⟨raise_bounded hs maximum, hc, compatible⟩
  | connectionCredit maximum => exact ⟨hs, SendCredit.raise_bounded hc maximum, compatible⟩

def run (s : State) : List Action → State
  | [] => s
  | action :: rest => run (call s action).2 rest

theorem run_bounded {s : State} (h : s.Bounded) (actions : List Action) :
    (run s actions).Bounded := by
  induction actions generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (call_bounded h a)

def start (key : Key) (capacity streamLimit connectionLimit : Nat) : State :=
  ⟨initial key capacity streamLimit, SendCredit.initial connectionLimit⟩

theorem start_bounded (key : Key) (capacity streamLimit connectionLimit : Nat) :
    (start key capacity streamLimit connectionLimit).Bounded :=
  ⟨initial_bounded _ _ _, SendCredit.initial_bounded _, Nat.zero_le _⟩

theorem every_schedule (key : Key) (capacity streamLimit connectionLimit : Nat) (actions : List Action) :
    (run (start key capacity streamLimit connectionLimit) actions).Bounded :=
  run_bounded (start_bounded _ _ _ _) _

theorem storage_bound {s : Sending} (h : s.Bounded) : s.buffered.length ≤ s.capacity := by
  have slot := h.2.2.2.2.2
  cases hs : s.slot <;> simp only [SlotBounded, buffered, hs, List.length_nil] at slot ⊢ <;> omega

theorem reserve_admits (s : Sending) (c : SendCredit) (amount : Nat)
    (live : s.closed = false) (positive : 0 < amount) (localRoom : amount ≤ s.capacity)
    (names : s.next < counterBound) (empty : s.slot = .idle)
    (streamRoom : s.credit.Allows amount) (connectionRoom : c.credit.Allows (c.reserved + amount)) :
    (s.reserve c amount).answer = .accepted := by
  simp [reserve, live, Nat.ne_of_gt positive, Nat.not_lt.mpr localRoom,
    Nat.not_le.mpr names, empty, streamRoom, connectionRoom]

theorem write_appends {s : Sending} {c : SendCredit} {token : Token} {bytes : Bytes}
    (accepted : (s.write c token bytes).answer = .accepted) :
    (s.write c token bytes).stream.buffered = s.buffered ++ bytes := by
  unfold write at accepted
  split at accepted <;> try cases accepted
  rename_i live
  split at accepted <;> try cases accepted
  rename_i owned offset capacity remaining previous granted
  split at accepted <;> try cases accepted
  rename_i same
  split at accepted <;> try cases accepted
  rename_i room
  split at accepted <;> try cases accepted
  rename_i nonempty
  simp [write, live, granted, same, room, nonempty, buffered]

theorem commit_keeps_bytes {s : Sending} {c : SendCredit} {token : Token}
    (accepted : (s.commit c token).answer = .accepted) :
    (s.commit c token).stream.buffered = s.buffered := by
  unfold commit at accepted
  split at accepted <;> try cases accepted
  rename_i live
  split at accepted <;> try cases accepted
  rename_i owned offset capacity remaining bytes granted
  split at accepted <;> try cases accepted
  rename_i same
  split at accepted <;> try cases accepted
  rename_i room
  by_cases empty : bytes.isEmpty = true
  · have nil : bytes = [] := List.isEmpty_iff.mp empty
    simp [commit, live, granted, same, room, nil, buffered]
  · simp [commit, live, granted, same, room, empty, buffered]

theorem release_credit (s : Sending) (token : Token) :
    (s.release token).2.credit = s.credit := by
  unfold release
  split <;> try rfl
  split <;> rfl

theorem released_once {s next : Sending} {token : Token}
    (accepted : s.release token = (.accepted, next)) :
    (next.release token).1 = .refused .occupied := by
  unfold release at accepted
  split at accepted
  · split at accepted
    · cases accepted
      rfl
    · cases (Prod.mk.inj accepted).1
  · cases (Prod.mk.inj accepted).1

theorem call_key (s : State) (action : Action) : (call s action).2.stream.key = s.stream.key := by
  cases action with
  | reserve amount =>
    simp only [call, outcome, reserve]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  | write token bytes =>
    simp only [call, outcome, write]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  | commit token =>
    simp only [call, outcome, commit]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  | pullGrant =>
    simp only [call, pullGrant]
    split <;> rfl
  | pullData =>
    simp only [call, pullData]
    split <;> rfl
  | release token =>
    simp only [call, release]
    split <;> try rfl
    split <;> rfl
  | streamCredit _ => rfl
  | connectionCredit _ => rfl
  | close => rfl

theorem run_key (s : State) (actions : List Action) : (run s actions).stream.key = s.stream.key := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih => exact (ih (call s a).2).trans (call_key s a)

structure Implementation (σ : Type) where
  start : Key → Nat → Nat → Nat → σ
  call : σ → Action → Observation × σ
  view : σ → State

structure Obligations {σ : Type} (i : Implementation σ) : Prop where
  start : ∀ key capacity streamLimit connectionLimit,
    i.view (i.start key capacity streamLimit connectionLimit) = start key capacity streamLimit connectionLimit
  call : ∀ state action,
    let result := call (i.view state) action
    let observed := i.call state action
    observed.1 = result.1 ∧ i.view observed.2 = result.2

def reference : Implementation State where
  start := start
  call := call
  view := id

theorem reference_meets : Obligations reference :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Examples

def key : Key := ⟨0, 6⟩
def token : Token := ⟨key, .send, 0⟩
def begin : State := start key 4 4 4
def reserved : State := (call begin (.reserve 3)).2
def granted : State := (call reserved .pullGrant).2
def first : State := (call granted (.write token [0x3f])).2
def second : State := (call first (.write token [0xbd, 0x01])).2
def committed : State := (call second (.commit token)).2
def exposed : State := (call committed .pullData).2
def returned : State := (call exposed (.release token)).2

/-- The three-byte RFC 9204 Appendix B.2 capacity instruction holds all
three credits before its first byte is accepted. -/
example : reserved.connection.reserved = 3 ∧ reserved.connection.credit.used = 0 ∧
    reserved.stream.reserved = 3 := by decide
example : (call reserved (.write token [0x3f])).1 = .answer (.refused .occupied) := by decide
example : (call reserved .pullGrant).1 = .grant (some ⟨token, 3⟩) := by decide
example : first.connection.reserved = 2 ∧ first.connection.credit.used = 1 ∧
    first.stream.credit.used = 1 := by decide
example : second.connection.reserved = 0 ∧ second.connection.credit.used = 3 := by decide
example : (call committed .pullData).1 = .data (some ⟨token, 0, [0x3f, 0xbd, 0x01]⟩) := by decide
example : returned.stream.credit.used = 3 ∧ returned.connection.credit.used = 3 ∧
    returned.stream.slot = .idle := by decide
example : (call returned (.reserve 2)).1 = .answer .blocked := by decide
example : (call returned (.release token)).1 = .answer (.refused .occupied) := by decide
example : (call begin (.reserve 5)).1 = .answer (.tooLarge 4) := by decide
example : (call (start key 4 4 2) (.reserve 3)).1 = .answer .blocked := by decide
example : (call (start key 4 2 4) (.reserve 3)).1 = .answer .blocked := by decide
example : (call first (.write token [1, 2, 3])).1 = .answer (.refused .invalid) := by decide
example : (call granted (.write ⟨⟨1, 6⟩, .send, 0⟩ [1])).1 =
    .answer (.refused .missing) := by decide
example : ({ begin.stream with next := counterBound }.reserve begin.connection 1).answer =
    .refused .exhausted := by decide

def other : Sending := initial ⟨0, 0⟩ 4 4
example : (other.reserve reserved.connection 2).answer = .blocked := by decide
example : (other.reserve reserved.connection 1).answer = .accepted := by decide

def partialCommit : State := (call first (.commit token)).2
example : partialCommit.connection.reserved = 0 ∧ partialCommit.connection.credit.used = 1 ∧
    (call partialCommit .pullData).1 = .data (some ⟨token, 0, [0x3f]⟩) := by decide

example : (call first .close).2.connection.reserved = 0 ∧
    (call first .close).2.connection.credit.used = 1 := by decide
example : (call exposed .close).2.stream.slot = exposed.stream.slot ∧
    (call (call exposed .close).2 (.release token)).1 = .answer .accepted := by decide

def schedule : List Action :=
  [.reserve 3, .pullGrant, .write token [0x3f], .write token [0xbd, 0x01],
    .commit token, .pullData, .release token, .streamCredit 8, .connectionCredit 8, .reserve 4]

example : (run begin schedule).connection.reserved = 4 ∧
    (run begin schedule).connection.credit.used = 3 ∧
    (run begin schedule).stream.next = 2 := by decide

end Examples

#print axioms every_schedule
#print axioms reserve_accounted
#print axioms write_accounted
#print axioms commit_accounted
#print axioms close_accounted
#print axioms write_appends
#print axioms commit_keeps_bytes
#print axioms released_once
#print axioms run_key
#print axioms reference_meets

end Sending

end Http3Stream
