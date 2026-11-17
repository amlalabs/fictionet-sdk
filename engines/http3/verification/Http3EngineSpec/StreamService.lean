import Std

/-!
The storage part of the multiplexed stream boundary used by HTTP/3.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 9000 4.1, 4.2 | Do not promise storage already promised elsewhere | `reserve`, `Bounded` |
| 9204 2.1.3 | Reserve the actual instruction length before writing any part | `reserve`, `fill` |
| 9204 2.2.1 | Moving blocked bytes upward does not return receive credit | `publish`, `charged` |
| 9000 4.4, 4.5 | Physical reclamation is separate from cumulative final-size charge | `release` |
| 9001 4.6.2 | Rejected early work cannot act on a fresh attempt | `restart`, `fill` |

This ledger owns physical storage and local reservations, not cumulative QUIC
offsets. It does not itself authorize advertisement of receive credit. The
provider must back unmaterialized wire liability with reservations and preserve
final-size accounting separately. A stream
key includes its attempt. A token never repeats, including across attempts.
Closing invalidates unused grants but keeps every exposed lease until release.
An old lease remains releasable after a new attempt starts.

Each reservation occupies one metadata slot. Filling it reserves no additional
slot or bytes. Sealing exposes the buffered bytes and retains the entire charge;
unused space is intentionally not returned until the lease is released. This
policy has a concrete fixed-pool implementation and does not require fair drains
to establish a bound. Later boundary transitions own the notice slots separately.
-/

namespace Http3Stream

abbrev Bytes := List UInt8

def streamBound : Nat := 2 ^ 62
def counterBound : Nat := 2 ^ 64

/-- RFC 9000 sections 10 and 20; RFC 9114 section 5.4: application codes,
transport codes, TLS alerts, and local causes are distinct domains. A transport
code equal to an HTTP error number does not acquire that HTTP meaning. -/
inductive CloseCause where
  | application (code : Nat)
  | transport (code : Nat)
  | tls (alert : Nat)
  | idleTimeout
  | handshakeFailure
  | localExhaustion
  | providerClosed
  deriving DecidableEq, Repr

def CloseCause.Valid : CloseCause → Prop
  | .application code | .transport code => code < streamBound
  | .tls alert => alert < 256
  | .idleTimeout | .handshakeFailure | .localExhaustion | .providerClosed => True

structure Key where
  epoch : Nat
  stream : Nat
  deriving DecidableEq, Repr

inductive Use where
  | send | receive
  deriving DecidableEq, Repr

structure Token where
  key : Key
  use : Use
  serial : Nat
  deriving DecidableEq, Repr

inductive Phase where
  | reserved | leased
  deriving DecidableEq, Repr

structure Allocation where
  token : Token
  capacity : Nat
  bytes : Bytes := []
  phase : Phase := .reserved
  deriving DecidableEq, Repr

structure Capacity where
  bytes : Nat
  slots : Nat
  deriving DecidableEq, Repr

structure Pool where
  capacity : Capacity
  epoch : Nat := 0
  next : Nat := 0
  live : Bool := true
  allocations : List Allocation := []
  deriving DecidableEq, Repr

def charge (as : List Allocation) : Nat := (as.map Allocation.capacity).sum

def charged (p : Pool) : Nat := charge p.allocations

def Bounded (p : Pool) : Prop :=
  charged p ≤ p.capacity.bytes ∧ p.allocations.length ≤ p.capacity.slots ∧
  ∀ a ∈ p.allocations, a.bytes.length ≤ a.capacity

def Names (p : Pool) : Prop :=
  (p.allocations.map (fun a => a.token.serial)).Nodup ∧
  (∀ a ∈ p.allocations, a.token.serial < p.next) ∧ p.next ≤ counterBound

def initial (capacity : Capacity) : Pool := { capacity }

inductive Refusal where
  | closed | stale | invalid | exhausted | missing | occupied
  deriving DecidableEq, Repr

/-- `blocked` consumes no input and preserves the pool. `refused` is a
completed invalid local operation, also preserving the pool. -/
inductive Result (α : Type) where
  | accepted (value : α) (pool : Pool)
  | blocked
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

/-- An all-or-none local storage reservation. Transport send credit is a
separate admission check before a provider exposes this grant. -/
def reserve (p : Pool) (key : Key) (use : Use) (bytes : Nat) : Result Token :=
  if p.live = false then .refused .closed
  else if key.epoch ≠ p.epoch then .refused .stale
  else if streamBound ≤ key.stream then .refused .invalid
  else if bytes = 0 then .refused .invalid
  else if counterBound ≤ p.next then .refused .exhausted
  else if p.capacity.slots ≤ p.allocations.length then .blocked
  else if p.capacity.bytes < charged p + bytes then .blocked
  else
    let token := { key, use, serial := p.next }
    .accepted token { p with
      next := p.next + 1
      allocations := { token, capacity := bytes } :: p.allocations }

def lookup (p : Pool) (token : Token) : Option Allocation :=
  p.allocations.find? (fun a => a.token == token)

/-- An existing allocation can only be filled within its reserved space. -/
def fillAllocation (token : Token) (bytes : Bytes) (a : Allocation) : Allocation :=
  if a.token = token ∧ a.phase = .reserved ∧ a.bytes.length + bytes.length ≤ a.capacity then
    { a with bytes := a.bytes ++ bytes }
  else a

def fill (p : Pool) (token : Token) (bytes : Bytes) : Result Unit :=
  if p.live = false then .refused .closed
  else if token.key.epoch ≠ p.epoch then .refused .stale
  else match lookup p token with
    | none => .refused .missing
    | some a =>
      if a.phase ≠ .reserved then .refused .occupied
      else if a.capacity < a.bytes.length + bytes.length then .refused .invalid
      else .accepted () { p with allocations := p.allocations.map (fillAllocation token bytes) }

/-- Sealing transfers ownership to the consumer without returning storage.
There is no subsequent fill of an exposed lease. -/
def sealAllocation (token : Token) (a : Allocation) : Allocation :=
  if a.token = token then { a with phase := .leased } else a

def publish (p : Pool) (token : Token) : Result Bytes :=
  if p.live = false then .refused .closed
  else if token.key.epoch ≠ p.epoch then .refused .stale
  else match lookup p token with
    | none => .refused .missing
    | some a =>
      if a.phase ≠ .reserved then .refused .occupied
      else .accepted a.bytes { p with allocations := p.allocations.map (sealAllocation token) }

def remove (p : Pool) (token : Token) : Pool :=
  { p with allocations := p.allocations.filter (fun a => a.token != token) }

/-- Only an exposed lease can be released. Neither current epoch nor live
connection state restricts this operation. -/
def release (p : Pool) (token : Token) : Result Unit :=
  match lookup p token with
  | none => .refused .missing
  | some a => if a.phase = .leased then .accepted () (remove p token)
    else .refused .occupied

/-- Cancelling an unexposed allocation discards its private buffered bytes.
It does not cancel bytes already accepted by the peer or retract wire credit. -/
def cancel (p : Pool) (token : Token) : Result Unit :=
  match lookup p token with
  | none => .refused .missing
  | some a => if a.phase = .reserved then .accepted () (remove p token)
    else .refused .occupied

/-- Exposed leases survive closure; unpublished grants do not. -/
def close (p : Pool) : Pool :=
  { p with
    live := false
    allocations := p.allocations.filter (fun a => a.phase == .leased) }

/-- A new attempt does not recycle token serials or exposed storage. -/
def restart (p : Pool) : Result Unit :=
  if p.live = true then .refused .invalid
  else if counterBound ≤ p.epoch + 1 then .refused .exhausted
  else .accepted () { p with epoch := p.epoch + 1, live := true }

theorem initial_bounded (capacity : Capacity) : Bounded (initial capacity) := by
  simp [Bounded, charged, charge, initial]

theorem initial_names (capacity : Capacity) : Names (initial capacity) := by
  simp [Names, initial, counterBound]

theorem reserve_bounded {p : Pool} {key : Key} {use : Use} {bytes : Nat}
    {token : Token} {next : Pool} (hp : Bounded p)
    (h : reserve p key use bytes = .accepted token next) : Bounded next := by
  unfold reserve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rcases hp with ⟨hb, hs, hf⟩
  simp only [Bounded, charged, charge, List.map_cons, List.sum_cons, List.length_cons,
    List.mem_cons]
  refine ⟨by unfold charged charge at *; omega, by omega, ?_⟩
  intro a ha
  rcases ha with rfl | ha
  · simp
  · exact hf a ha

theorem fillAllocation_capacity (token : Token) (bytes : Bytes) (a : Allocation) :
    (fillAllocation token bytes a).capacity = a.capacity := by
  simp only [fillAllocation]
  split <;> rfl

theorem fillAllocation_fits (token : Token) (bytes : Bytes) (a : Allocation)
    (h : a.bytes.length ≤ a.capacity) :
    (fillAllocation token bytes a).bytes.length ≤ (fillAllocation token bytes a).capacity := by
  simp only [fillAllocation]
  split
  · rename_i hfit
    simpa using hfit.2.2
  · exact h

theorem fill_bounded {p : Pool} {token : Token} {bytes : Bytes} {next : Pool}
    (hp : Bounded p) (h : fill p token bytes = .accepted () next) : Bounded next := by
  unfold fill at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rcases hp with ⟨hb, hs, hf⟩
  refine ⟨?_, by simpa using hs, ?_⟩
  · simpa [charged, charge, List.map_map, Function.comp_def, fillAllocation_capacity] using hb
  · intro a ha
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    exact fillAllocation_fits token bytes old (hf old ho)

theorem sealAllocation_capacity (token : Token) (a : Allocation) :
    (sealAllocation token a).capacity = a.capacity := by
  simp only [sealAllocation]
  split <;> rfl

theorem sealAllocation_bytes (token : Token) (a : Allocation) :
    (sealAllocation token a).bytes = a.bytes := by
  simp only [sealAllocation]
  split <;> rfl

theorem publish_charge {p : Pool} {token : Token} {bytes : Bytes} {next : Pool}
    (h : publish p token = .accepted bytes next) : charged next = charged p := by
  unfold publish at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp [charged, charge, List.map_map, Function.comp_def, sealAllocation_capacity]

theorem publish_bounded {p : Pool} {token : Token} {bytes : Bytes} {next : Pool}
    (hp : Bounded p) (h : publish p token = .accepted bytes next) : Bounded next := by
  unfold publish at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rcases hp with ⟨hb, hs, hf⟩
  refine ⟨?_, by simpa using hs, ?_⟩
  · simpa [charged, charge, List.map_map, Function.comp_def, sealAllocation_capacity] using hb
  · intro a ha
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    simpa [sealAllocation_bytes, sealAllocation_capacity] using hf old ho

theorem charge_filter_le (as : List Allocation) (keep : Allocation → Bool) :
    charge (as.filter keep) ≤ charge as := by
  induction as with
  | nil => simp [charge]
  | cons a rest ih =>
    simp only [List.filter_cons]
    split <;> simp_all [charge] <;> omega

theorem filter_bounded {p : Pool} (hp : Bounded p) (keep : Allocation → Bool) :
    Bounded { p with allocations := p.allocations.filter keep } := by
  rcases hp with ⟨hb, hs, hf⟩
  exact ⟨Nat.le_trans (charge_filter_le p.allocations keep) hb,
    Nat.le_trans (List.length_filter_le ..) hs,
    fun a ha => hf a (List.mem_filter.mp ha).1⟩

theorem remove_bounded {p : Pool} (hp : Bounded p) (token : Token) :
    Bounded (remove p token) := filter_bounded hp _

theorem close_bounded {p : Pool} (hp : Bounded p) : Bounded (close p) := by
  exact filter_bounded (p := { p with live := false }) hp _

theorem closed_lease_kept {p : Pool} {a : Allocation}
    (ha : a ∈ p.allocations) (leased : a.phase = .leased) :
    a ∈ (close p).allocations := by
  simp [close, ha, leased]

theorem restart_bounded {p next : Pool} (hp : Bounded p)
    (h : restart p = .accepted () next) : Bounded next := by
  unfold restart at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact hp

theorem release_bounded {p next : Pool} {token : Token} (hp : Bounded p)
    (h : release p token = .accepted () next) : Bounded next := by
  unfold release at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact remove_bounded hp token

theorem cancel_bounded {p next : Pool} {token : Token} (hp : Bounded p)
    (h : cancel p token = .accepted () next) : Bounded next := by
  unfold cancel at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact remove_bounded hp token

theorem reserve_names {p : Pool} {key : Key} {use : Use} {bytes : Nat}
    {token : Token} {next : Pool} (hp : Names p)
    (h : reserve p key use bytes = .accepted token next) : Names next := by
  unfold reserve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rcases hp with ⟨unique, older, bound⟩
  refine ⟨?_, ?_, by dsimp; omega⟩
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, unique⟩
    intro member
    obtain ⟨a, ha, same⟩ := List.mem_map.mp member
    have := older a ha
    omega
  · intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact Nat.lt_trans (older a ha) (Nat.lt_succ_self _)

theorem map_names {p : Pool} (hp : Names p) (f : Allocation → Allocation)
    (same : ∀ a, (f a).token = a.token) :
    Names { p with allocations := p.allocations.map f } := by
  rcases hp with ⟨unique, older, bound⟩
  refine ⟨?_, ?_, bound⟩
  · simpa [List.map_map, Function.comp_def, same] using unique
  · intro a ha
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp ha
    simpa [same] using older old ho

theorem filter_names {p : Pool} (hp : Names p) (keep : Allocation → Bool) :
    Names { p with allocations := p.allocations.filter keep } := by
  rcases hp with ⟨unique, older, bound⟩
  refine ⟨?_, fun a ha => older a (List.mem_filter.mp ha).1, bound⟩
  exact List.Nodup.sublist ((List.filter_sublist).map _) unique

theorem fill_names {p next : Pool} {token : Token} {bytes : Bytes} (hp : Names p)
    (h : fill p token bytes = .accepted () next) : Names next := by
  unfold fill at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  apply map_names hp
  intro a
  simp only [fillAllocation]
  split <;> rfl

theorem publish_names {p next : Pool} {token : Token} {bytes : Bytes} (hp : Names p)
    (h : publish p token = .accepted bytes next) : Names next := by
  unfold publish at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  apply map_names hp
  intro a
  simp only [sealAllocation]
  split <;> rfl

theorem release_names {p next : Pool} {token : Token} (hp : Names p)
    (h : release p token = .accepted () next) : Names next := by
  unfold release at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact filter_names hp _

theorem cancel_names {p next : Pool} {token : Token} (hp : Names p)
    (h : cancel p token = .accepted () next) : Names next := by
  unfold cancel at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact filter_names hp _

theorem close_names {p : Pool} (hp : Names p) : Names (close p) :=
  filter_names (p := { p with live := false }) hp _

theorem restart_names {p next : Pool} (hp : Names p)
    (h : restart p = .accepted () next) : Names next := by
  unfold restart at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact hp

/-- The calls on the ownership ledger. Histories belong to runs, not to
`Pool`; taking more calls never grows an audit log in runtime state. -/
inductive Action where
  | reserve (key : Key) (use : Use) (bytes : Nat)
  | fill (token : Token) (bytes : Bytes)
  | publish (token : Token)
  | release (token : Token)
  | cancel (token : Token)
  | close
  | restart
  deriving DecidableEq, Repr

inductive Reply where
  | grant (token : Token)
  | lease (bytes : Bytes)
  | done
  deriving DecidableEq, Repr

def Result.map (f : α → β) : Result α → Result β
  | .accepted x next => .accepted (f x) next
  | .blocked => .blocked
  | .refused reason => .refused reason

/-- Total reference behavior, including explicit invalid-call refusals. -/
def call (p : Pool) : Action → Result Reply
  | .reserve key use bytes => (reserve p key use bytes).map .grant
  | .fill token bytes => (fill p token bytes).map (fun _ => .done)
  | .publish token => (publish p token).map .lease
  | .release token => (release p token).map (fun _ => .done)
  | .cancel token => (cancel p token).map (fun _ => .done)
  | .close => .accepted .done (close p)
  | .restart => (restart p).map (fun _ => .done)

def Result.after (before : Pool) : Result α → Pool
  | .accepted _ next => next
  | .blocked | .refused _ => before

def advance (p : Pool) (a : Action) : Pool := (call p a).after p

theorem mapped_preserves (f : α → β) (r : Result α) (p : Pool) (P : Pool → Prop)
    (initial : P p) (accepted : ∀ x next, r = .accepted x next → P next) :
    P ((r.map f).after p) := by
  cases r with
  | accepted x next => exact accepted x next rfl
  | blocked => exact initial
  | refused reason => exact initial

theorem advance_bounded {p : Pool} (hp : Bounded p) (a : Action) :
    Bounded (advance p a) := by
  cases a with
  | reserve key use bytes => exact mapped_preserves _ _ _ _ hp (fun _ _ h => reserve_bounded hp h)
  | fill token bytes => exact mapped_preserves _ _ _ _ hp (fun _ _ h => fill_bounded hp h)
  | publish token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => publish_bounded hp h)
  | release token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => release_bounded hp h)
  | cancel token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => cancel_bounded hp h)
  | close => exact close_bounded hp
  | restart => exact mapped_preserves _ _ _ _ hp (fun _ _ h => restart_bounded hp h)

theorem advance_names {p : Pool} (hp : Names p) (a : Action) : Names (advance p a) := by
  cases a with
  | reserve key use bytes => exact mapped_preserves _ _ _ _ hp (fun _ _ h => reserve_names hp h)
  | fill token bytes => exact mapped_preserves _ _ _ _ hp (fun _ _ h => fill_names hp h)
  | publish token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => publish_names hp h)
  | release token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => release_names hp h)
  | cancel token => exact mapped_preserves _ _ _ _ hp (fun _ _ h => cancel_names hp h)
  | close => exact close_names hp
  | restart => exact mapped_preserves _ _ _ _ hp (fun _ _ h => restart_names hp h)

def run (p : Pool) : List Action → Pool
  | [] => p
  | a :: rest => run (advance p a) rest

theorem run_bounded {p : Pool} (hp : Bounded p) (as : List Action) : Bounded (run p as) := by
  induction as generalizing p with
  | nil => exact hp
  | cons a rest ih => exact ih (advance_bounded hp a)

theorem run_names {p : Pool} (hp : Names p) (as : List Action) : Names (run p as) := by
  induction as generalizing p with
  | nil => exact hp
  | cons a rest ih => exact ih (advance_names hp a)

theorem every_schedule (capacity : Capacity) (as : List Action) :
    Bounded (run (initial capacity) as) ∧ Names (run (initial capacity) as) :=
  ⟨run_bounded (initial_bounded capacity) as, run_names (initial_names capacity) as⟩

theorem removed_missing (p : Pool) (token : Token) : lookup (remove p token) token = none := by
  simp [lookup, remove, List.find?_eq_none]

theorem release_once {p next : Pool} {token : Token}
    (h : release p token = .accepted () next) : release next token = .refused .missing := by
  unfold release at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp [release, removed_missing]

namespace Examples

def key : Key := ⟨0, 0⟩
def token : Token := ⟨key, .receive, 0⟩
def start : Pool := initial ⟨4, 1⟩
def reserved : Pool := { start with next := 1, allocations := [⟨token, 4, [], .reserved⟩] }
def filled : Pool := { reserved with allocations := [⟨token, 4, [1, 2, 3], .reserved⟩] }
def leased : Pool := { filled with allocations := [⟨token, 4, [1, 2, 3], .leased⟩] }
def restarted : Pool := { close leased with epoch := 1, live := true }

example : reserve start key .receive 4 = .accepted token reserved := by decide
example : fill reserved token [1, 2, 3] = .accepted () filled := by decide
example : publish filled token = .accepted [1, 2, 3] leased := by decide
example : charged leased = 4 := rfl
example : reserve leased ⟨0, 4⟩ .receive 1 = .blocked := by decide
example : fill filled token [4, 5] = .refused .invalid := by decide
example : fill leased token [4] = .refused .occupied := by decide
example : cancel leased token = .refused .occupied := by decide
example : restart (close leased) = .accepted () restarted := by decide
example : release restarted token = .accepted () { restarted with allocations := [] } := by decide
example : fill restarted token [4] = .refused .stale := by decide
example : reserve { start with next := counterBound } key .send 1 = .refused .exhausted := by decide
example : Bounded leased := by simp [Bounded, charged, charge, leased, filled, reserved, start, initial]

/-- Full storage blocks another grant. Closure retains the published bytes,
and their later release allows a new stream's reservation in the next attempt. -/
def schedule : List Action :=
  [.reserve key .receive 4, .fill token [1, 2], .fill token [3], .publish token,
    .reserve ⟨0, 4⟩ .send 1, .close, .restart, .release token,
    .reserve ⟨1, 4⟩ .send 4]

example : (run start schedule).allocations =
    [⟨⟨⟨1, 4⟩, .send, 1⟩, 4, [], .reserved⟩] := by decide
example : release (remove restarted token) token = .refused .missing := by decide

end Examples

/-! Implementation obligations for this storage component. No history is
reconstructed by `view`: the pool consists only of live allocations and bounded
counters. Provider and HTTP histories will instead use relational refinement. -/

inductive Observation where
  | accepted (reply : Reply)
  | blocked
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

def Result.observation : Result Reply → Observation
  | .accepted reply _ => .accepted reply
  | .blocked => .blocked
  | .refused reason => .refused reason

structure Implementation (σ : Type) where
  start : Capacity → σ
  call : σ → Action → Observation × σ
  view : σ → Pool

structure Obligations {σ : Type} (i : Implementation σ) : Prop where
  start : ∀ capacity, i.view (i.start capacity) = initial capacity
  call : ∀ state action,
    let result := call (i.view state) action
    let observed := i.call state action
    observed.1 = result.observation ∧ i.view observed.2 = result.after (i.view state)

/-- The reference is an explicit witness that the component obligations
have an implementation, including full, invalid, and closed states. -/
def reference : Implementation Pool where
  start := initial
  call p a := let result := call p a; (result.observation, result.after p)
  view := id

theorem reference_meets : Obligations reference := ⟨fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

#print axioms every_schedule
#print axioms publish_charge
#print axioms closed_lease_kept
#print axioms release_once
#print axioms reference_meets

end Http3Stream
