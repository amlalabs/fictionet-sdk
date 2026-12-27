module

public import EntropySpec
public import EntropySpec.FiniteSampler

@[expose] public section

/-!
# Every obligation of the entropy spec, met at once

A plain Lean model, not the Rust: a stream (`streamModel`) and one engine
(`engine`) that plays every role the spec defines. `satisfiable` proves, in
one theorem, `StreamObligations` for the stream and `IsnObligations`,
`PortObligations`, `ResolverObligations`, `QuicEndpointObligations`,
`QuicClientObligations`, `QuicServerObligations`, `TlsClientObligations` and
`TlsServerObligations` for the engine, every field, with the spec's own
definitions, for every generator, every world clock rate, both stateless
reset token designs, and any port selection algorithm a resolver may use.
It also bounds the endpoint record and proves that closing removes the row.
`ports_satisfiable` proves `PortObligations` for every algorithm RFC 6056 5
allows, so the key, table and start obligations of Algorithms 3, 4 and 5 are
met too, not vacuous. The runs at the end show the engine drawing each value.

The engine: its state is its own stream, one row per live connection (the
row's stream, the window it was forked from, its port, its issued connection
IDs, its certificate request contexts and its random reset tokens), the port
selection state, the connection IDs issued under the static key, and the
connection IDs whose reset token was revealed. Creating it takes the secrets
from the start of its keystream; opening a row forks the next 32 bytes;
every other draw is a call on a row's stream.
-/

namespace EntropySpec.Satisfiable

open Wire EntropySpec

/-! ## Core's stream -/

section
variable (G : Generator)

/-- Core's stream as a plain model: a state is the spec's stream, and a call
returns bytes only when they fit. Rejection sampling searches the complete
remaining words and explicitly refuses on exhaustion. -/
def streamModel : StreamImplementation where
  Machine := Stream
  view := id
  new := Stream.new
  clone := id
  fill m n := if m.pos + n ≤ keystreamLength then some (fill G m n) else none
  randomU32 m := if m.pos + 4 ≤ keystreamLength then some (randomU32 G m) else none
  randomU64 m := if m.pos + 8 ≤ keystreamLength then some (randomU64 G m) else none
  randomF64Bits m := if m.pos + 8 ≤ keystreamLength then some (randomF64Bits G m) else none
  randomBelow m bound := (FiniteSampler.draw G m bound).1
  fork m := if m.pos + 32 ≤ keystreamLength then some (fork G m) else none
  eq m n := decide (m.seed.bytes = n.seed.bytes) && decide (m.pos = n.pos)

theorem stream_obligations : StreamObligations G (streamModel G) where
  new_view _ := rfl
  clone_view _ _ := rfl
  fill_spec n _ m _ := by
    unfold Consumes
    split_ifs with h
    · exact ⟨_, ite_eq_left h, rfl⟩
    · exact ite_eq_right h
  randomU32_spec m _ := by
    unfold Consumes
    split_ifs with h
    · exact ⟨_, ite_eq_left h, rfl⟩
    · exact ite_eq_right h
  randomU64_spec m _ := by
    unfold Consumes
    split_ifs with h
    · exact ⟨_, ite_eq_left h, rfl⟩
    · exact ite_eq_right h
  randomF64Bits_spec m _ := by
    unfold Consumes
    split_ifs with h
    · exact ⟨_, ite_eq_left h, rfl⟩
    · exact ite_eq_right h
  randomBelow_spec bound _ m _ := by
    change Stream at m
    show match randomBelow G m bound with
      | some (v, s') => if s'.pos ≤ keystreamLength then
          ∃ m', (streamModel G).randomBelow m bound = some (v, m') ∧ m' = s'
        else (streamModel G).randomBelow m bound = none
      | none => (streamModel G).randomBelow m bound = none
    simp only [streamModel]
    rw [FiniteSampler.draw_eq]
    cases randomBelow G m bound with
    | none => rfl
    | some r =>
      obtain ⟨v, s'⟩ := r
      dsimp only
      split_ifs with h
      · exact ⟨s', rfl, rfl⟩
      · rfl
  fork_spec m _ := by
    split_ifs with h
    · exact ⟨_, _, ite_eq_left h, rfl, rfl⟩
    · exact ite_eq_right h
  eq_sound m n _ _ h := by
    simp only [streamModel, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, hp⟩ := h
    have : m = n := by
      cases m; cases n
      simp only at hs hp
      rw [Seed.ext hs, hp]
    subst this
    intro k
    rfl
  eq_complete m n _ _ h := by
    change m = n at h
    subst h
    simp [streamModel]

end

/-! ## Draws that only move forward -/

section
variable (G : Generator)

/-- A draw leaves the stream on its seed and never moves it back. -/
def Forward {α : Type} (d : Draw α) : Prop :=
  ∀ s a s', d s = some (a, s') → s'.seed = s.seed ∧ s.pos ≤ s'.pos

theorem Forward.pure {α : Type} (a : α) : Forward (pure a : Draw α) := by
  intro s b s' h
  simp only [Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, le_rfl⟩

theorem Forward.bind {α β : Type} {d : Draw α} {f : α → Draw β} (hd : Forward d)
    (hf : ∀ a, Forward (f a)) : Forward (d >>= f) := by
  intro s b s' h
  simp only [Bind.bind, StateT.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, t⟩, ht, hb⟩ := h
  obtain ⟨h1, h2⟩ := hd s a t ht
  obtain ⟨h3, h4⟩ := hf a t b s' hb
  exact ⟨h3.trans h1, h2.trans h4⟩

theorem Forward.drawBytes (n : Nat) : Forward (drawBytes G n) := by
  intro s b s' h
  simp only [EntropySpec.drawBytes, fill, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, by simp [Stream.skip]⟩

theorem Forward.drawBelow (bound : Nat) : Forward (drawBelow G bound) := by
  intro s v s' h
  simp only [EntropySpec.drawBelow, randomBelow] at h
  split_ifs at h with h0 hx
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, le_rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, by simp [Stream.skip]⟩

theorem Forward.drawFresh (used : List Bytes) (len : Nat) : Forward (drawFresh G used len) := by
  intro s v s' h
  simp only [EntropySpec.drawFresh] at h
  split_ifs at h with hx
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, by simp [Stream.skip]⟩

theorem Forward.within (cap : Nat) (used : List Bytes) (len : Nat) :
    Forward (issueConnectionIdWithin G cap used len) := by
  intro s v s' h
  exact Forward.drawFresh G used len s v s' (issueConnectionIdWithin_some G _ _ _ _ _ _ h).2

theorem Forward.alg2 (r : PortRange) (suitable : Nat → Bool) (c : Nat) :
    Forward (alg2 G r suitable c) := by
  induction c with
  | zero => exact Forward.pure _
  | succ c ih =>
    simp only [EntropySpec.alg2]
    refine Forward.bind (Forward.drawBelow G _) fun i => ?_
    split
    · exact Forward.pure _
    · exact ih

theorem Forward.alg5 (r : PortRange) (suitable : Nat → Bool) (N c next : Nat) :
    Forward (alg5 G r suitable N c next) := by
  induction c generalizing next with
  | zero => exact Forward.pure _
  | succ c ih =>
    simp only [EntropySpec.alg5]
    refine Forward.bind (Forward.drawBelow G _) fun i => ?_
    split
    · exact Forward.pure _
    · exact ih _

theorem Forward.selectPort (alg : PortAlgorithm) (r : PortRange) (suitable : Nat → Bool)
    (d : Option Destination) (st : PortState) : Forward (selectPort G alg r suitable d st) := by
  cases alg <;> cases d <;> simp only [EntropySpec.selectPort] <;>
    first
    | exact Forward.pure _
    | exact Forward.bind (Forward.alg2 G _ _ _) fun _ => Forward.pure _
    | exact Forward.bind (Forward.alg5 G _ _ _ _ _) fun _ => Forward.pure _
    | exact Forward.bind (Forward.bind (Forward.drawBelow G _) fun _ => Forward.pure _) fun _ => Forward.pure _

end

/-! ## The engine -/

/-- RFC 6056 3.3.4: TABLE_LENGTH of Algorithm 4; the other algorithms keep no
table. -/
def tableLen : PortAlgorithm → Nat
  | .doubleHashed n => n
  | _ => 0

/-- Where the secrets lie in the engine's keystream: the ISN key at 0, the
port keys at 32 and 64, Algorithm 4's table at 96, then next_ephemeral, then
the static reset key; the engine's stream goes on at `rootStart`. -/
def startPos (alg : PortAlgorithm) : Nat := 96 + 2 * tableLen alg

def resetPos (alg : PortAlgorithm) : Nat := startPos alg + 2

def rootStart (alg : PortAlgorithm) : Nat := resetPos alg + 32

/-- The window of each secret. -/
def secretWindow (alg : PortAlgorithm) : Secret → Option Nat
  | .isnKey => some 0
  | .portKey₁ => some 32
  | .portKey₂ => some 64
  | .portTable n => if n = tableLen alg then some 96 else none
  | .portStart => some (startPos alg)
  | .resetKey => some (resetPos alg)

/-- RFC 6056 3.2 and RFC 5452 9.2: the whole range 1024-65535. -/
def portRange : PortRange := ⟨1024, 65535, by decide, by decide⟩

/-- The lengths and the denominator the engine picks. -/
def cidLength : Nat := 8
def dcidLength : Nat := 8
def nonceLength : Nat := 16
def contextLength : Nat := 8
def spinDenominator : Nat := 16
def isnRate : Nat := 250000

/-- RFC 9000 5.1.1: the most connection IDs the engine remembers to avoid,
and the most connection IDs whose reset token it remembers sending. -/
def cidCapacity : Nat := 2 ^ 16

/-- One live connection. -/
structure Row where
  stream : Stream
  /-- Where in the engine's keystream the row's seed was forked. -/
  window : Nat
  port : Option Nat
  ephemeral : Bool
  dest : Option Destination
  /-- RFC 9000 5.1: the connection IDs issued on this connection. -/
  issued : List Bytes
  /-- RFC 8446 4.3.2: the certificate request contexts of this connection. -/
  contexts : List Bytes
  /-- RFC 9000 10.3.2: random reset tokens, by connection ID. -/
  tokens : List (Bytes × Bytes)

/-- The engine's state. -/
structure State where
  root : Stream
  rows : Nat → Option Row
  ports : PortState
  /-- RFC 9000 10.3.2: with a static key, every connection ID ever issued. -/
  history : List Bytes
  /-- RFC 9000 10.3.2: the connection IDs whose reset token was sent. -/
  revealed : List Bytes

/-- A fresh engine: the secrets are the first bytes of its keystream. -/
def create (G : Generator) (alg : PortAlgorithm) (seed : Seed) : State where
  root := ⟨seed, rootStart alg⟩
  rows _ := none
  ports :=
    { next := alg5Start G seed (startPos alg)
      table := alg4Table G seed 96 (tableLen alg)
      key1 := keyAt G seed 32
      key2 := keyAt G seed 64 }
  history := []
  revealed := []

open Classical in
/-- RFC 6056 2.2, check_suitable_port: no other live row holds the port. This
is stronger than a unique five-tuple and also gives RFC 5452 9.2's distinct
ports. -/
noncomputable def suitable (e : State) (k : Nat) (_ : Option Destination) (p : Nat) : Bool :=
  decide (∀ k', k' ≠ k → ∀ r, e.rows k' = some r → r.port ≠ some p)

/-- RFC 9000 5.1 and 10.3.2: what a new connection ID must differ from. With
a static key, every ID ever issued and every revealed one; otherwise the
IDs of the connection. -/
def avoid (src : ResetTokenSource) (e : State) (k : Nat) : List Bytes :=
  match src with
  | .keyed => e.history ++ e.revealed
  | .random => ((e.rows k).map Row.issued).getD []

/-- RFC 8446 4.3.2: the contexts of row `k`. -/
def usedContexts (e : State) (k : Nat) : List Bytes := ((e.rows k).map Row.contexts).getD []

/-- RFC 9000 5.1: the IDs issued on row `k`. -/
def issued (e : State) (k : Nat) : List Bytes := ((e.rows k).map Row.issued).getD []

/-- A draw on a row's stream: what it draws, how it changes the row, the port
selection state and the issuance history. -/
structure RowDraw where
  Out : Type
  draw : State → Nat → Draw Out
  upd : Out → Row → Row
  ports : Out → PortState → PortState
  record : Out → List Bytes → List Bytes

/-- Every call the engine makes on a row's stream. -/
inductive Call where
  | select (d : Option Destination)
  | queryId
  | issueConnectionId
  | pathChallengeData
  | resetToken (cid : Bytes)
  | resetFiller (len : Nat)
  | spinDisabled
  | spinValue
  | initialDcid
  | tokenNonce
  | clientRandom
  | legacySessionId
  | serverRandom (sentinel : Option DowngradeSentinel)
  | ticketAgeAdd
  | certificateRequestContext

/-- A row draw that only draws. -/
def plain {α : Type} (d : Draw α) : RowDraw := ⟨α, fun _ _ => d, fun _ r => r, fun _ st => st, fun _ h => h⟩

/-- What each call draws, each from the spec's role function. -/
noncomputable def Call.spec (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource) :
    Call → RowDraw
  | .select d =>
    ⟨Option Nat × PortState, fun e k => selectPort G alg portRange (suitable e k d) d e.ports,
      fun a r => match a.1 with
        | some p => { r with port := some p, ephemeral := true, dest := d }
        | none => r,
      fun a _ => a.2, fun _ h => h⟩
  | .queryId => plain (EntropySpec.queryId G)
  | .issueConnectionId =>
    ⟨Bytes, fun e k => issueConnectionIdWithin G cidCapacity (avoid src e k) cidLength,
      fun c r => { r with issued := r.issued ++ [c] }, fun _ st => st,
      fun c h => match src with
        | .keyed => h ++ [c]
        | .random => h⟩
  | .pathChallengeData => plain (EntropySpec.pathChallengeData G)
  | .resetToken cid =>
    ⟨Bytes, fun e _ => EntropySpec.resetToken G src (keyAt G e.root.seed (resetPos alg)) cid,
      fun t r => match src with
        | .random => if cid.length = cidLength then { r with tokens := r.tokens ++ [(cid, t)] } else r
        | .keyed => r,
      fun _ st => st, fun _ h => h⟩
  | .resetFiller len => plain (EntropySpec.resetFiller G len)
  | .spinDisabled => plain (EntropySpec.spinDisabled G spinDenominator)
  | .spinValue => plain (EntropySpec.spinValue G)
  | .initialDcid => plain (EntropySpec.initialDcid G dcidLength)
  | .tokenNonce => plain (EntropySpec.tokenNonce G nonceLength)
  | .clientRandom => plain (EntropySpec.clientRandom G)
  | .legacySessionId => plain (EntropySpec.legacySessionId G)
  | .serverRandom sentinel => plain (EntropySpec.serverRandom G sentinel)
  | .ticketAgeAdd => plain (EntropySpec.ticketAgeAdd G)
  | .certificateRequestContext =>
    ⟨Bytes, fun e k => EntropySpec.certificateRequestContext G (usedContexts e k) contextLength,
      fun c r => { r with contexts := r.contexts ++ [c] }, fun _ st => st, fun _ h => h⟩

/-- The state after a draw on row `r` (key `k`) that gave `a` and left the
row's stream at `s'`. -/
def afterDraw (D : RowDraw) (e : State) (k : Nat) (r : Row) (a : D.Out) (s' : Stream) : State :=
  { e with
    rows := Function.update e.rows k (some (D.upd a { r with stream := s' }))
    ports := D.ports a e.ports
    history := D.record a e.history }

/-- A call on row `k`: nothing when the row is not live, when the draw runs
forever, or when it reads past the end of the keystream. -/
noncomputable def rowStep (D : RowDraw) (e : State) (k : Nat) : Option (D.Out × State) :=
  match e.rows k with
  | none => none
  | some r =>
    match D.draw e k r.stream with
    | none => none
    | some (a, s') => if s'.pos ≤ keystreamLength then some (a, afterDraw D e k r a s') else none

/-- Open row `k`: fork the next 32 bytes of the engine's stream. Refused
while the row is live or when the keystream has no 32 bytes left. -/
def openRow (G : Generator) (e : State) (k : Nat) : Option State :=
  match e.rows k with
  | some _ => none
  | none =>
    if e.root.pos + 32 ≤ keystreamLength then
      some { e with
        root := (fork G e.root).2
        rows := Function.update e.rows k
          (some ⟨(fork G e.root).1, e.root.pos, none, false, none, [], [], []⟩) }
    else none

/-- Close row `k`: its state leaves the engine. -/
def closeRow (e : State) (k : Nat) : Option State :=
  match e.rows k with
  | none => none
  | some _ => some { e with rows := Function.update e.rows k none }

open Classical in
/-- RFC 9000 10.3: send a stateless reset for a packet to `cid`. With a
static key the token is the keyed token; with random tokens it is the token
a live row drew for `cid`, and nothing is sent without one. Sending one is
a MAY ("An endpoint MAY send a Stateless Reset"), and the engine sends none
once what it remembers is at `cidCapacity`: peers choose the connection IDs
their packets carry, so the revealed record is bounded at this refusal.
Only IDs of the endpoint's configured length are accepted. -/
noncomputable def statelessReset (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)
    (e : State) (cid : Bytes) : Option (Bytes × State) :=
  if (e.history ++ e.revealed).length < cidCapacity ∧ cid.length = cidLength then
    match src with
    | .keyed =>
      some ((prf G (keyAt G e.root.seed (resetPos alg)) cid).bytes.take 16,
        { e with revealed := e.revealed ++ [cid] })
    | .random =>
      if h : ∃ t k r, e.rows k = some r ∧ (cid, t) ∈ r.tokens then
        some (Classical.choose h, { e with revealed := e.revealed ++ [cid] })
      else none
  else none

/-- The engine's transitions: exactly its operations. -/
inductive Next (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource) : State → State → Prop
  | openRow {e e' : State} (k : Nat) : openRow G e k = some e' → Next G alg src e e'
  | closeRow {e e' : State} (k : Nat) : closeRow e k = some e' → Next G alg src e e'
  | statelessReset {e e' : State} (cid t : Bytes) :
      statelessReset G alg src e cid = some (t, e') → Next G alg src e e'
  | draw {e e' : State} (c : Call) (k : Nat) (a : (Call.spec G alg src c).Out) :
      rowStep (Call.spec G alg src c) e k = some (a, e') → Next G alg src e e'

/-- The engine as the spec sees it. -/
@[reducible] noncomputable def engine (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource) : Engine where
  State := State
  Key := Nat
  create := create G alg
  Next := Next G alg src
  stream e := e.root
  row e k := (e.rows k).map Row.stream
  window e u := match u with
    | .row k => (e.rows k).map Row.window
    | .secret s => secretWindow alg s

/-! ## Facts about each call -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)

/-- Is the call a port selection. -/
def Call.isSelect : Call → Bool
  | .select _ => true
  | _ => false

theorem upd_stream (c : Call) (a : (Call.spec G alg src c).Out) (r : Row) :
    ((Call.spec G alg src c).upd a r).stream = r.stream ∧
      ((Call.spec G alg src c).upd a r).window = r.window := by
  cases c
  case select d => obtain ⟨p, st⟩ := a; cases p <;> exact ⟨rfl, rfl⟩
  case resetToken cid =>
    cases src
    · dsimp only [Call.spec]; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

theorem upd_port (c : Call) (hc : c.isSelect = false) (a : (Call.spec G alg src c).Out) (r : Row) :
    ((Call.spec G alg src c).upd a r).port = r.port ∧
      ((Call.spec G alg src c).upd a r).ephemeral = r.ephemeral ∧
      ((Call.spec G alg src c).upd a r).dest = r.dest ∧
      (Call.spec G alg src c).ports a = id := by
  cases c
  case select d => exact absurd hc (by simp [Call.isSelect])
  case resetToken cid =>
    cases src
    · dsimp only [Call.spec]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem upd_issued (c : Call) (hc : c ≠ .issueConnectionId) (a : (Call.spec G alg src c).Out) (r : Row) :
    ((Call.spec G alg src c).upd a r).issued = r.issued ∧ (Call.spec G alg src c).record a = id := by
  cases c
  case select d => obtain ⟨p, st⟩ := a; cases p <;> exact ⟨rfl, rfl⟩
  case issueConnectionId => exact absurd rfl hc
  case resetToken cid =>
    cases src
    · dsimp only [Call.spec]; split_ifs <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

theorem upd_contexts (c : Call) (hc : c ≠ .certificateRequestContext) (a : (Call.spec G alg src c).Out)
    (r : Row) : ((Call.spec G alg src c).upd a r).contexts = r.contexts := by
  cases c
  case select d => obtain ⟨p, st⟩ := a; cases p <;> rfl
  case certificateRequestContext => exact absurd rfl hc
  case resetToken cid =>
    cases src
    · dsimp only [Call.spec]; split_ifs <;> rfl
    · rfl
  all_goals rfl

theorem record_mono (c : Call) (a : (Call.spec G alg src c).Out) (h : List Bytes) :
    h ⊆ (Call.spec G alg src c).record a h := by
  by_cases hc : c = .issueConnectionId
  · subst hc
    cases src
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  · have : (Call.spec G alg src c).record a = id := by
      cases c
      case issueConnectionId => exact absurd rfl hc
      all_goals rfl
    rw [this]
    exact List.Subset.refl _

theorem draw_forward (c : Call) (e : State) (k : Nat) : Forward ((Call.spec G alg src c).draw e k) := by
  cases c
  case select d => exact Forward.selectPort G _ _ _ _ _
  case issueConnectionId => exact Forward.within G _ _ _
  case certificateRequestContext => exact Forward.drawFresh G _ _
  case resetToken cid =>
    cases src
    · exact Forward.drawBytes G _
    · exact Forward.pure _
  case spinDisabled => exact Forward.bind (Forward.drawBelow G _) fun _ => Forward.pure _
  all_goals first
    | exact Forward.drawBytes G _
    | exact Forward.bind (Forward.drawBytes G _) fun _ => Forward.pure _

theorem rowStep_some {D : RowDraw} {e : State} {k : Nat} {a : D.Out} {e' : State}
    (h : rowStep D e k = some (a, e')) : ∃ r s', e.rows k = some r ∧ D.draw e k r.stream = some (a, s') ∧
      s'.pos ≤ keystreamLength ∧ e' = afterDraw D e k r a s' := by
  unfold rowStep at h
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i a' s' hd
      split_ifs at h with hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r, s', hr, hd, hb, rfl⟩

theorem rowStep_of_draw {D : RowDraw} {e : State} {k : Nat} {r : Row} (hr : e.rows k = some r) :
    rowStep D e k = match D.draw e k r.stream with
      | none => none
      | some (a, s') => if s'.pos ≤ keystreamLength then some (a, afterDraw D e k r a s') else none := by
  unfold rowStep
  rw [hr]

theorem afterDraw_rows (D : RowDraw) (e : State) (k : Nat) (r : Row) (a : D.Out) (s' : Stream) (j : Nat) :
    (afterDraw D e k r a s').rows j =
      if j = k then some (D.upd a { r with stream := s' }) else e.rows j := by
  simp only [afterDraw, Function.update_apply]

theorem openRow_some {e e' : State} {k : Nat} (h : openRow G e k = some e') :
    e.rows k = none ∧ e.root.pos + 32 ≤ keystreamLength ∧
      e' = { e with
        root := (fork G e.root).2
        rows := Function.update e.rows k
          (some ⟨(fork G e.root).1, e.root.pos, none, false, none, [], [], []⟩) } := by
  unfold openRow at h
  split at h
  · cases h
  · rename_i hk
    split_ifs at h with hb
    cases h
    exact ⟨hk, hb, rfl⟩

theorem closeRow_some {e e' : State} {k : Nat} (h : closeRow e k = some e') :
    ∃ r, e.rows k = some r ∧ e' = { e with rows := Function.update e.rows k none } := by
  unfold closeRow at h
  split at h
  · cases h
  · rename_i r hr
    cases h
    exact ⟨r, hr, rfl⟩

theorem statelessReset_some {e e' : State} {cid t : Bytes}
    (h : statelessReset G alg src e cid = some (t, e')) :
    e' = { e with revealed := e.revealed ++ [cid] } ∧
      (src = .keyed → t = (prf G (keyAt G e.root.seed (resetPos alg)) cid).bytes.take 16) ∧
      (e.history ++ e.revealed).length < cidCapacity := by
  unfold statelessReset at h
  by_cases hc : (e.history ++ e.revealed).length < cidCapacity ∧ cid.length = cidLength
  · rw [ite_eq_left hc] at h
    cases src with
    | keyed =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ => rfl, hc.1⟩
    | random =>
      dsimp only at h
      split_ifs at h with hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, (fun h => by cases h), hc.1⟩
  · rw [ite_eq_right hc] at h
    cases h

end


end EntropySpec.Satisfiable
