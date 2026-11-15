/- HTTP/3 server specification, RFC 9114 sections 4.1, 4.1.1, 6, 7 and 8,
   and RFC 9204 sections 3.2.3 and 4.5. Maximum QPACK capacity is zero.
   QUIC supplies ordered bytes, unique identities and transport closure. -/
namespace Http3Spec

inductive State where
  | headers | body | trailers | finished | resetting
  deriving DecidableEq

inductive Message where
  | headers | data | extension | finish | reset
  deriving DecidableEq

inductive Step : State → Message → State → Prop where
  | initialHeaders : Step .headers .headers .body
  | trailers : Step .body .headers .trailers
  | data : Step .body .data .body
  | extension (s) (h : s = .headers ∨ s = .body ∨ s = .trailers) :
      Step s .extension s
  | endBody : Step .body .finish .finished
  | endTrailers : Step .trailers .finish .finished
  | reset (s) : Step s .reset .resetting

inductive StreamKind where
  | request | control | encoder | decoder | unknown
  deriving DecidableEq

inductive ConnectionState where
  | open | closed
  deriving DecidableEq

structure Request where
  state : State
  question : Bool
  deadline : Nat
  answered : Bool
  readCredit : Nat
  writeCredit : Nat
  bodyReceived : Nat
  contentLength : Option Nat

structure Connection where
  state : ConnectionState
  requests : Nat → Option Request
  active : Nat
  pending : Nat
  limit : Nat
  pendingLimit : Nat
  control : Bool
  encoder : Bool
  decoder : Bool
  settings : Bool

def Admission (active pending limit pendingLimit : Nat) : Prop :=
  active < limit ∧ pending < pendingLimit

/- Reset is cancellation, not QUIC delivery confirmation. The admission
   charge remains until closure of both halves is reported by transport. -/
def Reset (before after : Connection) (id : Nat) : Prop :=
  after.active = before.active ∧
  (∃ r, before.requests id = some r ∧
    after.requests id = some { r with state := .resetting, question := false, writeCredit := 0 }) ∧
  ∀ other, other ≠ id → after.requests other = before.requests other

def Refusal (before after : Connection) (id : Nat) : Prop :=
  ¬ Admission before.active before.pending before.limit before.pendingLimit ∧
  (∀ other, other ≠ id → after.requests other = before.requests other) ∧
  after.pending = before.pending

inductive Control : Bool → Nat → Bool → Prop where
  | settings : Control false 4 true
  | goaway : Control true 7 true
  | maxPush : Control true 13 true
  | extension (kind) (h : kind ∉ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13]) :
      Control true kind true

inductive ConnectionStep : Connection → Connection → Prop where
  | unchanged (c : Connection) : ConnectionStep c c
  | admit (c c' : Connection) (id now timeout : Nat)
      (opened : c.state = .open) (name : id < 2 ^ 62 ∧ id % 4 = 0)
      (fresh : c.requests id = none)
      (room : Admission c.active c.pending c.limit c.pendingLimit)
      (inserted : c'.requests id = some {
        state := .headers, question := true, deadline := now + timeout,
        answered := false, readCredit := 0, writeCredit := 0,
        bodyReceived := 0, contentLength := none })
      (active : c'.active = c.active + 1) (pending : c'.pending = c.pending + 1)
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | receive (c c' : Connection) (id : Nat) (r r' : Request) (m : Message)
      (opened : c.state = .open) (found : c.requests id = some r)
      (changed : c'.requests id = some r') (allowed : Step r.state m r'.state)
      (complete : m = .finish → r.contentLength = none ∨ r.contentLength = some r.bodyReceived)
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | refuse (c c' : Connection) (id : Nat) (h : Refusal c c' id) :
      ConnectionStep c c'
  | reset (c c' : Connection) (id : Nat) (h : Reset c c' id) :
      ConnectionStep c c'
  | answer (c c' : Connection) (id : Nat) (r : Request)
      (found : c.requests id = some r) (pending : r.question = true)
      (notAnswered : r.answered = false)
      (changed : c'.requests id = some { r with question := false, answered := true })
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | read (c c' : Connection) (id more credited : Nat) (r : Request)
      (found : c.requests id = some r) (live : r.state ≠ .resetting)
      (bounded : credited ≤ more)
      (changed : c'.requests id = some { r with readCredit := r.readCredit + credited })
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | write (c c' : Connection) (id bytes : Nat) (r : Request)
      (found : c.requests id = some r) (answered : r.answered = true)
      (live : r.state ≠ .resetting) (credit : bytes ≤ r.writeCredit)
      (changed : c'.requests id = some { r with writeCredit := r.writeCredit - bytes })
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | expire (c c' : Connection) (id now : Nat) (r : Request)
      (found : c.requests id = some r) (pending : r.question = true)
      (due : r.deadline ≤ now) (cancelled : Reset c c' id) :
      ConnectionStep c c'
  | transportClosed (c c' : Connection) (id : Nat)
      (gone : c'.requests id = none) (count : c'.active + 1 = c.active)
      (others : ∀ other, other ≠ id → c'.requests other = c.requests other) :
      ConnectionStep c c'
  | error (c c' : Connection) (closed : c'.state = .closed) :
      ConnectionStep c c'

def Read (before after bytes : Nat) : Prop := after + bytes = before
def Write (before after bytes : Nat) : Prop := after + bytes = before
def BodyComplete (r : Request) : Prop :=
  r.contentLength = none ∨ r.contentLength = some r.bodyReceived

end Http3Spec
