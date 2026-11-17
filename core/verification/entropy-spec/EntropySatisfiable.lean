module

public import EntropySpec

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
returns only when what it reads fits in the keystream. -/
noncomputable def streamModel : StreamImplementation where
  Machine := Stream
  view := id
  new := Stream.new
  clone := id
  fill m n := if m.pos + n ≤ keystreamLength then some (fill G m n) else none
  randomU32 m := if m.pos + 4 ≤ keystreamLength then some (randomU32 G m) else none
  randomU64 m := if m.pos + 8 ≤ keystreamLength then some (randomU64 G m) else none
  randomF64Bits m := if m.pos + 8 ≤ keystreamLength then some (randomF64Bits G m) else none
  randomBelow m bound :=
    match randomBelow G m bound with
    | some (v, s') => if s'.pos ≤ keystreamLength then some (v, s') else none
    | none => none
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
    show match randomBelow G m bound with
      | some (v, s') => if s'.pos ≤ keystreamLength then
          ∃ m', (streamModel G).randomBelow m bound = some (v, m') ∧ m' = s'
        else (streamModel G).randomBelow m bound = none
      | none => (streamModel G).randomBelow m bound = none
    simp only [streamModel]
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

/-! ## The invariant -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)

/-- What holds in every state the engine created from `seed` reaches. -/
structure Inv (seed : Seed) (e : State) : Prop where
  root_seed : e.root.seed = seed
  root_start : rootStart alg ≤ e.root.pos
  root_bounded : e.root.pos ≤ keystreamLength
  row_seed : ∀ k r, e.rows k = some r → r.stream.seed = childSeed G ⟨seed, r.window⟩
  row_start : ∀ k r, e.rows k = some r → rootStart alg ≤ r.window
  row_behind : ∀ k r, e.rows k = some r → r.window + 32 ≤ e.root.pos
  row_bounded : ∀ k r, e.rows k = some r → r.stream.pos ≤ keystreamLength
  rows_apart : ∀ k k' r r', k ≠ k' → e.rows k = some r → e.rows k' = some r' →
    Apart r.window 32 r'.window 32
  ports_distinct : ∀ k k' r r' p, e.rows k = some r → e.rows k' = some r' → r.port = some p →
    r'.port = some p → k = k'
  issued_history : ∀ k r, e.rows k = some r → src = .keyed → r.issued ⊆ e.history
  /-- RFC 9000 5.1.1: what the engine remembers stays within its limit. -/
  recorded_le : (e.history ++ e.revealed).length ≤ cidCapacity
  issued_le : ∀ k r, e.rows k = some r → src = .random → r.issued.length ≤ cidCapacity
  key1 : e.ports.key1 = keyAt G seed 32
  key2 : e.ports.key2 = keyAt G seed 64

theorem inv_create (hfit : rootStart alg ≤ keystreamLength) (seed : Seed) :
    Inv G alg src seed (create G alg seed) where
  root_seed := rfl
  root_start := le_rfl
  root_bounded := hfit
  row_seed _ _ h := by cases h
  row_start _ _ h := by cases h
  row_behind _ _ h := by cases h
  row_bounded _ _ h := by cases h
  rows_apart _ _ _ _ _ h := by cases h
  ports_distinct _ _ _ _ _ h := by cases h
  issued_history _ _ h := by cases h
  recorded_le := Nat.zero_le _
  issued_le _ _ h := by cases h
  key1 := rfl
  key2 := rfl

/-- The port of a row after a selection on row `k` either stayed or is the
selected port, which no other row held. -/
theorem select_port {e : State} {k : Nat} {d : Option Destination} {r : Row}
    {a : (Call.spec G alg src (.select d)).Out} {s' : Stream}
    (hd : (Call.spec G alg src (.select d)).draw e k r.stream = some (a, s')) :
    ((Call.spec G alg src (.select d)).upd a { r with stream := s' }).port = r.port ∨
      ∃ p, a.1 = some p ∧ ((Call.spec G alg src (.select d)).upd a { r with stream := s' }).port = some p ∧
        ∀ k', k' ≠ k → ∀ r', e.rows k' = some r' → r'.port ≠ some p := by
  obtain ⟨res, st⟩ := a
  cases res with
  | none => exact Or.inl rfl
  | some p =>
    refine Or.inr ⟨p, rfl, rfl, ?_⟩
    have hs := (selectPort_sound G _ _ _ _ _ _ _ _ _ hd).1
    simpa [suitable] using hs

theorem inv_next {seed : Seed} {e e' : State} (h : Inv G alg src seed e) (hn : Next G alg src e e') :
    Inv G alg src seed e' := by
  cases hn with
  | openRow k ho =>
    obtain ⟨hk, hb, rfl⟩ := openRow_some G ho
    have hroot : e.root = ⟨seed, e.root.pos⟩ := by
      rw [← h.root_seed]
    -- the new row's facts
    refine
      { root_seed := h.root_seed
        root_start := by simp only [fork, Stream.skip]; have := h.root_start; omega
        root_bounded := by simp only [fork, Stream.skip]; exact hb
        row_seed := ?_
        row_start := ?_
        row_behind := ?_
        row_bounded := ?_
        rows_apart := ?_
        ports_distinct := ?_
        issued_history := ?_
        recorded_le := h.recorded_le
        issued_le := ?_
        key1 := h.key1
        key2 := h.key2 }
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj
        simp only [fork, Stream.new]
        rw [hroot]
      · exact h.row_seed j r hj
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact h.root_start
      · exact h.row_start j r hj
    · intro j r hj
      simp only [fork, Stream.skip]
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact le_refl _
      · have := h.row_behind j r hj; omega
    · intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; simp [fork, Stream.new]
      · exact h.row_bounded j r hj
    · intro j j' r r' hne hj hj'
      simp only [Function.update_apply] at hj hj'
      split_ifs at hj hj' with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hne
      · cases hj
        have := h.row_behind j' r' hj'
        right; dsimp only; omega
      · cases hj'
        have := h.row_behind j r hj
        left; dsimp only; omega
      · exact h.rows_apart j j' r r' hne hj hj'
    · intro j j' r r' p hj hj' hp hp'
      simp only [Function.update_apply] at hj hj'
      split_ifs at hj hj' with h1 h2 h2
      · exact h1.trans h2.symm
      · cases hj; cases hp
      · cases hj'; cases hp'
      · exact h.ports_distinct j j' r r' p hj hj' hp hp'
    · intro j r hj hkey
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact List.nil_subset _
      · exact h.issued_history j r hj hkey
    · intro j r hj hrand
      simp only [Function.update_apply] at hj
      split_ifs at hj with hjk
      · cases hj; exact Nat.zero_le _
      · exact h.issued_le j r hj hrand
  | closeRow k hc =>
    obtain ⟨r0, -, rfl⟩ := closeRow_some hc
    have up : ∀ j r, Function.update e.rows k none j = some r → e.rows j = some r := by
      intro j r hj
      simp only [Function.update_apply] at hj
      split_ifs at hj
      exact hj
    exact
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := fun j r hj => h.row_seed j r (up j r hj)
        row_start := fun j r hj => h.row_start j r (up j r hj)
        row_behind := fun j r hj => h.row_behind j r (up j r hj)
        row_bounded := fun j r hj => h.row_bounded j r (up j r hj)
        rows_apart := fun j j' r r' hne hj hj' => h.rows_apart j j' r r' hne (up j r hj) (up j' r' hj')
        ports_distinct := fun j j' r r' p hj hj' => h.ports_distinct j j' r r' p (up j r hj) (up j' r' hj')
        issued_history := fun j r hj => h.issued_history j r (up j r hj)
        recorded_le := h.recorded_le
        issued_le := fun j r hj => h.issued_le j r (up j r hj)
        key1 := h.key1
        key2 := h.key2 }
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, hc⟩ := statelessReset_some G alg src hs
    exact
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := h.row_seed
        row_start := h.row_start
        row_behind := h.row_behind
        row_bounded := h.row_bounded
        rows_apart := h.rows_apart
        ports_distinct := h.ports_distinct
        issued_history := h.issued_history
        recorded_le := by
          show (e.history ++ (e.revealed ++ [cid])).length ≤ cidCapacity
          simp only [List.length_append, List.length_singleton] at hc ⊢
          omega
        issued_le := h.issued_le
        key1 := h.key1
        key2 := h.key2 }
  | draw c k a hs =>
    obtain ⟨r, s', hr, hd, hb, rfl⟩ := rowStep_some hs
    obtain ⟨hst, hwin⟩ := upd_stream G alg src c a { r with stream := s' }
    have hfw := draw_forward G alg src c e k r.stream a s' hd
    -- every row of the new state, and its old version
    have back : ∀ j r', (afterDraw _ e k r a s').rows j = some r' →
        ∃ r0, e.rows j = some r0 ∧ r'.window = r0.window ∧
          (j = k → r' = (Call.spec G alg src c).upd a { r with stream := s' } ∧ r0 = r) ∧
          (j ≠ k → r' = r0) := by
      intro j r' hj
      rw [afterDraw_rows] at hj
      split_ifs at hj with hjk
      · cases hj
        subst hjk
        exact ⟨r, hr, hwin, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
      · exact ⟨r', hj, rfl, fun h => absurd h hjk, fun _ => rfl⟩
    have hports : (afterDraw _ e k r a s').ports = (Call.spec G alg src c).ports a e.ports := rfl
    refine
      { root_seed := h.root_seed
        root_start := h.root_start
        root_bounded := h.root_bounded
        row_seed := ?_
        row_start := fun j r' hj => by
          obtain ⟨r0, h0, hw, -⟩ := back j r' hj; rw [hw]; exact h.row_start j r0 h0
        row_behind := fun j r' hj => by
          obtain ⟨r0, h0, hw, -⟩ := back j r' hj; rw [hw]; exact h.row_behind j r0 h0
        row_bounded := ?_
        rows_apart := fun j j' r1 r2 hne hj hj' => by
          obtain ⟨r0, h0, hw, -⟩ := back j r1 hj
          obtain ⟨r0', h0', hw', -⟩ := back j' r2 hj'
          rw [hw, hw']; exact h.rows_apart j j' r0 r0' hne h0 h0'
        ports_distinct := ?_
        issued_history := ?_
        recorded_le := ?_
        issued_le := ?_
        key1 := ?_
        key2 := ?_ }
    · intro j r' hj
      obtain ⟨r0, h0, hw, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hst, hwin]
        simp only
        rw [hfw.1]
        exact h.row_seed j r0 h0
      · rw [hnk hjk]; exact h.row_seed j r0 h0
    · intro j r' hj
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hst]; exact hb
      · rw [hnk hjk]; exact h.row_bounded j r0 h0
    · -- the port of row `k` after the call, and the facts about it
      have hport : ((Call.spec G alg src c).upd a { r with stream := s' }).port = r.port ∨
          ∃ p, ((Call.spec G alg src c).upd a { r with stream := s' }).port = some p ∧
            ∀ k', k' ≠ k → ∀ r', e.rows k' = some r' → r'.port ≠ some p := by
        cases hc : c.isSelect
        · exact Or.inl (upd_port G alg src c hc a _).1
        · cases c with
          | select d =>
            rcases select_port G alg src hd with h1 | ⟨p, -, h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨p, h2, h3⟩
          | _ => cases hc
      intro j j' r1 r2 p hj hj' hp hp'
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r1 hj
      obtain ⟨r0', h0', -, hk', hnk'⟩ := back j' r2 hj'
      by_cases hjk : j = k <;> by_cases hjk' : j' = k
      · exact hjk.trans hjk'.symm
      · obtain ⟨rfl, rfl⟩ := hk hjk
        rw [hnk' hjk'] at hp'
        rcases hport with h1 | ⟨q, h2, h3⟩
        · rw [h1] at hp; exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
        · rw [h2] at hp; cases hp; exact absurd hp' (h3 j' hjk' r0' h0')
      · obtain ⟨rfl, rfl⟩ := hk' hjk'
        rw [hnk hjk] at hp
        rcases hport with h1 | ⟨q, h2, h3⟩
        · rw [h1] at hp'; exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
        · rw [h2] at hp'; cases hp'; exact absurd hp (h3 j hjk r0 h0)
      · rw [hnk hjk] at hp; rw [hnk' hjk'] at hp'
        exact h.ports_distinct j j' r0 r0' p h0 h0' hp hp'
    · intro j r' hj hkey
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      have hmono := record_mono G alg src c a e.history
      by_cases hjk : j = k
      · obtain ⟨rfl, rfl⟩ := hk hjk
        by_cases hc : c = .issueConnectionId
        · subst hc
          subst hkey
          exact fun x hx => (List.mem_append.1 hx).elim (fun h1 => List.mem_append_left _ (h.issued_history j r0 h0 rfl h1)) (fun h1 => List.mem_append_right _ h1)
        · rw [(upd_issued G alg src c hc a _).1]
          exact List.Subset.trans (h.issued_history j r0 h0 hkey) hmono
      · rw [hnk hjk]
        exact List.Subset.trans (h.issued_history j r0 h0 hkey) hmono
    · show ((Call.spec G alg src c).record a e.history ++ e.revealed).length ≤ cidCapacity
      by_cases hc : c = .issueConnectionId
      · subst hc
        have hlt := (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).1
        cases src with
        | keyed =>
          change (e.history ++ e.revealed).length < cidCapacity at hlt
          have hrec : ((Call.spec G alg .keyed .issueConnectionId).record a e.history).length =
              e.history.length + 1 := by simp only [Call.spec, List.length_append]; rfl
          simp only [List.length_append, hrec] at hlt ⊢
          omega
        | random => exact h.recorded_le
      · rw [(upd_issued G alg src c hc a r).2]; exact h.recorded_le
    · intro j r' hj hrand
      obtain ⟨r0, h0, -, hk, hnk⟩ := back j r' hj
      by_cases hjk : j = k
      · subst hjk
        obtain ⟨rfl, rfl⟩ := hk rfl
        by_cases hc : c = .issueConnectionId
        · subst hc
          subst hrand
          have hlt := (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).1
          change (((e.rows j).map Row.issued).getD []).length < cidCapacity at hlt
          rw [h0] at hlt
          have hup : ((Call.spec G alg .random .issueConnectionId).upd a { r0 with stream := s' }).issued.length =
              r0.issued.length + 1 := by simp only [Call.spec, List.length_append]; rfl
          simp only [Option.map_some, Option.getD_some] at hlt
          rw [hup]
          omega
        · rw [(upd_issued G alg src c hc a _).1]; exact h.issued_le j r0 h0 hrand
      · rw [hnk hjk]; exact h.issued_le j r0 h0 hrand
    · rw [hports]
      cases hc : c.isSelect
      · rw [(upd_port G alg src c hc a r).2.2.2]; exact h.key1
      · cases c with
        | select d => exact (selectPort_state G _ _ _ _ _ _ _ _ _ hd).1.trans h.key1
        | _ => cases hc
    · rw [hports]
      cases hc : c.isSelect
      · rw [(upd_port G alg src c hc a r).2.2.2]; exact h.key2
      · cases c with
        | select d => exact (selectPort_state G _ _ _ _ _ _ _ _ _ hd).2.1.trans h.key2
        | _ => cases hc

theorem reachable_inv (hfit : rootStart alg ≤ keystreamLength) {seed : Seed} {e : (engine G alg src).State}
    (h : (engine G alg src).Reachable seed e) : Inv G alg src seed e := by
  induction h with
  | create => exact inv_create G alg src hfit seed
  | next _ hn ih => exact inv_next G alg src ih hn

/-- Reset packets cannot add an arbitrarily long ID to the endpoint record. -/
theorem statelessReset_cid_length {e e' : State} {cid t : Bytes}
    (h : statelessReset G alg src e cid = some (t, e')) : cid.length = cidLength := by
  by_cases hc : (e.history ++ e.revealed).length < cidCapacity ∧ cid.length = cidLength
  · exact hc.2
  · simp only [statelessReset, ite_eq_right hc] at h
    cases h

/-- Every entry in the key's lifetime record has the configured wire length. -/
theorem record_lengths {seed : Seed} {e : (engine G alg src).State}
    (h : (engine G alg src).Reachable seed e) :
    ∀ cid ∈ e.history ++ e.revealed, cid.length = cidLength := by
  induction h with
  | create => simp [create]
  | @next e e' _ hn ih =>
    cases hn with
    | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact ih
    | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact ih
    | statelessReset cid t hs =>
      have hl := statelessReset_cid_length G alg src hs
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ih x (List.mem_append_left _ hx)
      · rcases List.mem_append.1 hx with hx | hx
        · exact ih x (List.mem_append_right _ hx)
        · exact (List.mem_singleton.1 hx) ▸ hl
    | draw c k a hs =>
      obtain ⟨r, s', -, hd, -, rfl⟩ := rowStep_some hs
      by_cases hc : c = .issueConnectionId
      · subst hc
        have hl := (drawFresh_fresh G _ _ _ _ _
          (issueConnectionIdWithin_some G _ _ _ _ _ _ hd).2).2
        cases src with
        | random => exact ih
        | keyed =>
          intro x hx
          change x ∈ List.append (List.append e.history [a]) e.revealed at hx
          rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact ih x (List.mem_append_left _ hx)
            · simpa using (List.mem_singleton.1 hx) ▸ hl
          · exact ih x (List.mem_append_right _ hx)
      · change ∀ x ∈ (Call.spec G alg src c).record a e.history ++ e.revealed,
          x.length = cidLength
        rw [(upd_issued G alg src c hc a r).2]
        exact ih

/-- The endpoint record has a bound in bytes as well as in entries. Closing
removes the entire row; the bounded record belongs to the static key. -/
theorem record_capacity (hfit : rootStart alg ≤ keystreamLength) {seed : Seed}
    {e : (engine G alg src).State} (h : (engine G alg src).Reachable seed e) :
    (e.history ++ e.revealed).length ≤ cidCapacity ∧
      ((e.history ++ e.revealed).map List.length).sum ≤ cidCapacity * cidLength := by
  have hlen := (reachable_inv G alg src hfit h).recorded_le
  refine ⟨hlen, ?_⟩
  have sum_eq : ∀ xs : List Bytes, (∀ x ∈ xs, x.length = cidLength) →
      (xs.map List.length).sum = xs.length * cidLength := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro lengths
      have hx := lengths x (by simp)
      have hxs : ∀ y ∈ xs, y.length = cidLength := fun y hy => lengths y (by simp [hy])
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [hx, ih hxs, Nat.succ_mul, Nat.add_comm]
  rw [sum_eq _ (record_lengths G alg src h)]
  exact Nat.mul_le_mul_right cidLength hlen

/-- A close removes all of the connection's stream, port, ID, context and
token state. No tombstone row remains, and all other rows are unchanged. -/
theorem close_removes_row {e e' : State} {k : Nat} (h : closeRow e k = some e') :
    e'.rows k = none ∧ ∀ j, j ≠ k → e'.rows j = e.rows j := by
  obtain ⟨-, -, rfl⟩ := closeRow_some h
  constructor
  · simp
  · intro j hj
    simp [hj]

/-! ## The INTERFACE rule -/

theorem row_eq {e : State} {k : Nat} {s : Stream} (h : (engine G alg src).row e k = some s) :
    ∃ r, e.rows k = some r ∧ r.stream = s :=
  Option.map_eq_some_iff.1 h

theorem next_root {e e' : State} (hn : Next G alg src e e') :
    e'.root.seed = e.root.seed ∧ e.root.pos ≤ e'.root.pos := by
  cases hn with
  | openRow k ho =>
    obtain ⟨-, -, rfl⟩ := openRow_some G ho
    exact ⟨rfl, by simp [fork, Stream.skip]⟩
  | closeRow k hc =>
    obtain ⟨-, -, rfl⟩ := closeRow_some hc
    exact ⟨rfl, le_rfl⟩
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    exact ⟨rfl, le_rfl⟩
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact ⟨rfl, le_rfl⟩

/-- A transition keeps every row other than the one it acts on, and keeps the
window of every row it does not open. Opening gives the new row a window at
the engine's position. -/
theorem next_rows {e e' : State} (hn : Next G alg src e e') (j : Nat) :
    e'.rows j = e.rows j ∨
      (e.rows j = none ∧ ∃ r', e'.rows j = some r' ∧ r'.window = e.root.pos ∧ r'.port = none ∧
        r'.ephemeral = false ∧ r'.issued = [] ∧ r'.contexts = [] ∧
        r'.stream = Stream.new (childSeed G e.root)) ∨
      e'.rows j = none ∨
      (∃ c k a r s', rowStep (Call.spec G alg src c) e k = some (a, e') ∧ j = k ∧ e.rows k = some r ∧
        (Call.spec G alg src c).draw e k r.stream = some (a, s') ∧
        e'.rows j = some ((Call.spec G alg src c).upd a { r with stream := s' })) := by
  cases hn with
  | openRow k ho =>
    obtain ⟨hk, -, rfl⟩ := openRow_some G ho
    by_cases hjk : j = k
    · subst hjk
      right; left
      exact ⟨hk, ⟨(fork G e.root).1, e.root.pos, none, false, none, [], [], []⟩, by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · left; simp [hjk]
  | closeRow k hc =>
    obtain ⟨-, -, rfl⟩ := closeRow_some hc
    by_cases hjk : j = k
    · subst hjk; right; right; left; simp
    · left; simp [hjk]
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    left; rfl
  | draw c k a hs =>
    obtain ⟨r, s', hr, hd, hb, he⟩ := rowStep_some hs
    by_cases hjk : j = k
    · subst hjk
      right; right; right
      exact ⟨c, j, a, r, s', hs, rfl, hr, hd, by rw [he, afterDraw_rows]; simp⟩
    · left; rw [he, afterDraw_rows]; simp [hjk]

theorem secret_end {K : Type} {s : Secret} {p : Nat} (h : secretWindow alg s = some p) :
    p + (WindowUse.secret s : WindowUse K).length ≤ rootStart alg := by
  cases s
  case portTable n =>
    simp only [secretWindow] at h
    split_ifs at h with hn
    cases h
    subst hn
    simp only [WindowUse.length, Secret.length, rootStart, resetPos, startPos]
    omega
  all_goals
    simp only [secretWindow, Option.some.injEq] at h
    subst h
    simp only [WindowUse.length, Secret.length, rootStart, resetPos, startPos]
    omega

theorem secrets_apart {K : Type} {s t : Secret} (hne : s ≠ t) {p q : Nat} (hp : secretWindow alg s = some p)
    (hq : secretWindow alg t = some q) :
    Apart p (WindowUse.secret s : WindowUse K).length q (WindowUse.secret t : WindowUse K).length := by
  unfold Apart
  cases s <;> cases t <;> simp only [secretWindow] at hp hq <;>
    (try split_ifs at hp with h1) <;> (try split_ifs at hq with h2) <;>
    (try simp only [Option.some.injEq] at hp hq) <;> (try subst_vars) <;>
    simp only [WindowUse.length, Secret.length, startPos, resetPos] <;>
    first | omega | exact absurd rfl hne

theorem separate (hfit : rootStart alg ≤ keystreamLength) : Separate G (engine G alg src) where
  create_stream _ := rfl
  stream_bounded _ _ h := (reachable_inv G alg src hfit h).root_bounded
  row_bounded _ _ k s h hs := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    exact (reachable_inv G alg src hfit h).row_bounded k r hr
  stream_forward _ _ _ _ hn := next_root G alg src hn
  row_fork seed e k s h hs := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    exact ⟨r.window, by show (e.rows k).map Row.window = _; rw [hr]; rfl,
      (reachable_inv G alg src hfit h).row_seed k r hr⟩
  window_none_of_row_none _ e k _ h := by
    show (e.rows k).map Row.window = none
    have : e.rows k = none := Option.map_eq_none_iff.1 h
    rw [this]; rfl
  behind seed e u p h hu := by
    have hi := reachable_inv G alg src hfit h
    cases u with
    | row k =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hu
      exact hi.row_behind k r hr
    | secret s =>
      have := secret_end (K := Nat) alg hu
      have := hi.root_start
      show p + _ ≤ e.root.pos
      omega
  apart seed e u v p q h hne hu hv := by
    have hi := reachable_inv G alg src hfit h
    cases u with
    | row k =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hu
      cases v with
      | row k' =>
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hv
        exact hi.rows_apart k k' r r' (fun h => hne (by rw [h])) hr hr'
      | secret t =>
        have := secret_end (K := Nat) alg hv
        have := hi.row_start k r hr
        right; omega
    | secret s =>
      cases v with
      | row k' =>
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hv
        have := secret_end (K := Nat) alg hu
        have := hi.row_start k' r' hr'
        left; omega
      | secret t =>
        exact secrets_apart alg (fun h => hne (by rw [h])) hu hv
  window_fresh seed e e' u p h hn hu := by
    cases u with
    | secret s => exact Or.inl hu
    | row j =>
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hu
      rcases next_rows G alg src hn j with h1 | ⟨-, r2, h2, hw, -⟩ | h1 | ⟨c, k, a, r, s', -, hjk, hr, -, h2⟩
      · left; show (e.rows j).map Row.window = _; rw [← h1, hr']; rfl
      · right; rw [hr'] at h2; cases h2; rw [hw]
      · rw [hr'] at h1; cases h1
      · left
        subst hjk
        show (e.rows j).map Row.window = some r'.window
        rw [hr'] at h2
        cases h2
        simp [hr, (upd_stream G alg src c a _).2]
  row_forward seed e e' k s s' h hn hs hs' _ := by
    obtain ⟨r, hr, rfl⟩ := row_eq G alg src hs
    obtain ⟨r', hr', rfl⟩ := row_eq G alg src hs'
    rcases next_rows G alg src hn k with h1 | ⟨h1, -⟩ | h1 | ⟨c, k2, a, r2, s2, -, rfl, hr2, hd, h2⟩
    · rw [hr', hr] at h1; cases h1; exact le_rfl
    · rw [hr] at h1; cases h1
    · rw [hr'] at h1; cases h1
    · rw [hr] at hr2; cases hr2
      rw [hr'] at h2; cases h2
      rw [(upd_stream G alg src c a _).1]
      exact (draw_forward G alg src c e _ r.stream a s2 hd).2

/-! ## Draws on a row, and what rows remember -/

theorem realizes (c : Call)
    (d : Seed → (engine G alg src).State → Nat → Draw (Call.spec G alg src c).Out)
    (hd : ∀ seed e k, (engine G alg src).Reachable seed e → d seed e k = (Call.spec G alg src c).draw e k) :
    RealizesRow (engine G alg src) (rowStep (Call.spec G alg src c)) d := by
  intro seed e k s hr hs
  obtain ⟨r, hrow, rfl⟩ := row_eq G alg src hs
  rw [hd seed e k hr]
  have hstep := rowStep_of_draw (D := Call.spec G alg src c) hrow
  cases hdr : (Call.spec G alg src c).draw e k r.stream with
  | none => rw [hstep, hdr]
  | some x =>
    obtain ⟨a, s'⟩ := x
    rw [hdr] at hstep
    dsimp only at hstep ⊢
    split_ifs at hstep ⊢ with hb
    · refine ⟨afterDraw _ e k r a s', hstep, Next.draw c k a hstep, ?_, ?_, ?_⟩
      · show ((afterDraw _ e k r a s').rows k).map Row.stream = some s'
        rw [afterDraw_rows, ite_eq_left rfl]
        simp [(upd_stream G alg src c a _).1]
      · show ((afterDraw _ e k r a s').rows k).map Row.window = (e.rows k).map Row.window
        rw [afterDraw_rows, ite_eq_left rfl, hrow]
        simp [(upd_stream G alg src c a _).2]
      · intro j hj
        constructor
        · show ((afterDraw _ e k r a s').rows j).map Row.stream = (e.rows j).map Row.stream
          rw [afterDraw_rows, ite_eq_right hj]
        · show ((afterDraw _ e k r a s').rows j).map Row.window = (e.rows j).map Row.window
          rw [afterDraw_rows, ite_eq_right hj]
    · exact hstep

/-- A list a row remembers grows exactly by the values of one call. -/
theorem grows (c : Call) (proj : Row → List Bytes) (toBytes : (Call.spec G alg src c).Out → Bytes)
    (hc : ∀ a r, proj ((Call.spec G alg src c).upd a r) = proj r ++ [toBytes a])
    (hother : ∀ c', c' ≠ c → ∀ a r, proj ((Call.spec G alg src c').upd a r) = proj r)
    (hstream : ∀ r s', proj { r with stream := s' } = proj r) :
    Grows (engine G alg src) (fun e k => ((e.rows k).map proj).getD [])
      (fun e k => (rowStep (Call.spec G alg src c) e k).map fun x => (toBytes x.1, x.2)) := by
  intro seed e e' k _ hn hlive hwin
  constructor
  · intro b hb
    obtain ⟨⟨a, e2⟩, hs, he⟩ := Option.map_eq_some_iff.1 hb
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r, s', hr, -, -, rfl⟩ := rowStep_some hs
    dsimp only
    rw [afterDraw_rows, ite_eq_left rfl, hr]
    simp [hc, hstream]
  · intro hno
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.1 hlive
    obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 hr0
    rcases next_rows G alg src hn k with h1 | ⟨h1, -⟩ | h1 | ⟨c', k2, a, r2, s2, hs, rfl, hr2, -, h2⟩
    · simp only; rw [h1]
    · rw [hr] at h1; cases h1
    · exfalso
      have : (e'.rows k).map Row.window = (e.rows k).map Row.window := hwin
      rw [h1, hr] at this; cases this
    · by_cases hcc : c' = c
      · subst hcc
        exact absurd (by dsimp only; rw [hs]; rfl) (hno (toBytes a))
      · simp only
        rw [h2, hr2]
        simp [hother c' hcc, hstream]

theorem map_pair_id {α : Type} (o : Option (α × State)) : o.map (fun x => (id x.1, x.2)) = o := by
  cases o <;> rfl

theorem next_history {e e' : State} (hn : Next G alg src e e') : e.history ⊆ e'.history := by
  cases hn with
  | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact List.Subset.refl _
  | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact List.Subset.refl _
  | statelessReset cid t hs => obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs; exact List.Subset.refl _
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact record_mono G alg src c a e.history

theorem next_revealed {e e' : State} (hn : Next G alg src e e') : e.revealed ⊆ e'.revealed := by
  cases hn with
  | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact List.Subset.refl _
  | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact List.Subset.refl _
  | statelessReset cid t hs =>
    obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs
    exact List.subset_append_left _ _
  | draw c k a hs =>
    obtain ⟨r, s', -, -, -, rfl⟩ := rowStep_some hs
    exact List.Subset.refl _

/-- A call that is not a port selection keeps the row's port, its mark and
its destination. -/
theorem keeps_port {c : Call} (hc : c.isSelect = false) {e e' : State} {k : Nat}
    {a : (Call.spec G alg src c).Out} (hs : rowStep (Call.spec G alg src c) e k = some (a, e')) :
    (e'.rows k).bind Row.port = (e.rows k).bind Row.port ∧
      (e'.rows k).bind Row.dest = (e.rows k).bind Row.dest := by
  obtain ⟨r, s', hr, -, -, rfl⟩ := rowStep_some hs
  rw [afterDraw_rows, ite_eq_left rfl, hr]
  obtain ⟨h1, -, h3, -⟩ := upd_port G alg src c hc a { r with stream := s' }
  simp [h1, h3]

end

/-! ## The roles -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource)

/-- RFC 9293 3.4.1 and RFC 6528 3: the engine's ISN, under its drawn key. -/
def iss (ticksPerSecond : Nat) (e : State) (t : Nat) (p : SocketPair) : Nat :=
  isn G isnRate ticksPerSecond (keyAt G e.root.seed 0) t p

theorem isn_obligations (hfit : rootStart alg ≤ keystreamLength) (ticksPerSecond : Nat)
    (hticks : 0 < ticksPerSecond) :
    IsnObligations G (engine G alg src) ticksPerSecond isnRate (iss G ticksPerSecond) where
  separate := separate G alg src hfit
  ticks_pos := hticks
  rate_ok := by unfold IsnRate isnRate; norm_num
  iss_spec _ e h := ⟨0, rfl, fun t p => by rw [iss, (reachable_inv G alg src hfit h).root_seed]⟩

/-- RFC 6056 3.3: select a port for row `k` toward `d`. -/
noncomputable def select (e : State) (k : Nat) (d : Option Destination) : Option (Option Nat × State) :=
  (rowStep (Call.spec G alg src (.select d)) e k).map fun x => (x.1.1, x.2)

/-- The engine's port selection, as the spec sees it. Every row is a UDP
socket (protocol 17). -/
noncomputable def ports : PortImplementation (engine G alg src) where
  algorithm := alg
  range := portRange
  suitable := suitable
  portState e := e.ports
  select := select G alg src
  sourcePort e k := (e.rows k).bind Row.port
  ephemeral e k := ((e.rows k).map Row.ephemeral).getD false
  protocol _ := 17
  destination e k := (e.rows k).bind Row.dest

theorem select_map (e : State) (k : Nat) (d : Option Destination) :
    (select G alg src e k d).map (fun r => ((r.1, r.2.ports), r.2)) =
      rowStep (Call.spec G alg src (.select d)) e k := by
  unfold select
  cases h : rowStep (Call.spec G alg src (.select d)) e k with
  | none => rfl
  | some x =>
    obtain ⟨⟨res, st⟩, e'⟩ := x
    obtain ⟨r, s', -, -, -, he⟩ := rowStep_some h
    subst he
    rfl

theorem select_some {e e' : State} {k : Nat} {d : Option Destination} {res : Option Nat}
    (h : select G alg src e k d = some (res, e')) :
    ∃ st r s', rowStep (Call.spec G alg src (.select d)) e k = some ((res, st), e') ∧
      e.rows k = some r ∧ e'.rows k = some ((Call.spec G alg src (.select d)).upd (res, st) { r with stream := s' }) := by
  obtain ⟨⟨⟨res', st⟩, e2⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨r, s', hr, -, -, he⟩ := rowStep_some hs
  refine ⟨st, r, s', hs, hr, ?_⟩
  rw [he]; simp only [afterDraw, Function.update_self]

theorem port_obligations (hfit : rootStart alg ≤ keystreamLength) (config : PortConfig)
    (hallowed : alg.Allowed config) : PortObligations G (engine G alg src) config (ports G alg src) where
  separate := separate G alg src hfit
  port_live _ e k p _ h := by
    obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
    show ((e.rows k).map Row.stream).isSome
    rw [hr]; rfl
  initial_explicit _ _ := rfl
  suitable_unique _ e k d p _ hs k' hne _ _ _ := by
    have hs' : ∀ k', k' ≠ k → ∀ r, e.rows k' = some r → r.port ≠ some p := by
      simpa [ports, suitable] using hs
    intro h
    obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 h
    exact hs' k' hne r hr hp
  tuples_unique seed e k k' _ p h hne _ _ _ hp hp' := by
    obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨r', hr', h2⟩ := Option.bind_eq_some_iff.1 hp'
    exact hne ((reachable_inv G alg src hfit h).ports_distinct k' k r' r p hr' hr h2 h1)
  select_assigned _ e k d p e' _ hsel := by
    obtain ⟨st, r, s', -, -, h2⟩ := select_some G alg src hsel
    refine ⟨?_, ?_, ?_⟩ <;> simp [ports, h2, Call.spec]
  port_selected _ e e' k p _ hn heph hp := by
    change ((e'.rows k).map Row.ephemeral).getD false = true at heph
    change (e'.rows k).bind Row.port = some p at hp
    show ((e'.rows k).map Row.window = (e.rows k).map Row.window ∧
        ((e.rows k).map Row.ephemeral).getD false = true ∧ (e.rows k).bind Row.port = some p) ∨
      ∃ s d, (e.rows k).map Row.stream = some s ∧ select G alg src e k d = some (some p, e')
    rcases next_rows G alg src hn k with h1 | ⟨-, r', h2, -, -, h4, -⟩ | h1 |
        ⟨c, k2, a, r, s', hs, hjk, hr, hd, h2⟩
    · rw [h1] at heph hp
      exact Or.inl ⟨by rw [h1], heph, hp⟩
    · rw [h2] at heph; simp [h4] at heph
    · rw [h1] at heph; simp at heph
    · subst hjk
      have hwin : (e'.rows k).map Row.window = (e.rows k).map Row.window := by
        rw [h2, hr]; simp [(upd_stream G alg src c a _).2]
      rw [h2] at heph hp
      simp only [Option.map_some, Option.getD_some, Option.bind_some] at heph hp
      cases hc : c.isSelect
      · obtain ⟨h1, h3, -, -⟩ := upd_port G alg src c hc a { r with stream := s' }
        rw [h1] at hp
        rw [h3] at heph
        exact Or.inl ⟨hwin, by rw [hr]; exact heph, by rw [hr]; exact hp⟩
      · cases c with
        | select d =>
          obtain ⟨res, st⟩ := a
          cases res with
          | none => exact Or.inl ⟨hwin, by rw [hr]; exact heph, by rw [hr]; exact hp⟩
          | some q =>
            have hq : q = p := by simpa [Call.spec] using hp
            subst hq
            refine Or.inr ⟨r.stream, d, by rw [hr]; rfl, ?_⟩
            show (rowStep _ e k).map _ = _
            rw [hs]; rfl
        | _ => cases hc
  allowed := hallowed
  key1_drawn _ _ e h := ⟨32, rfl, (reachable_inv G alg src hfit h).key1⟩
  key2_drawn _ _ _ e h := ⟨64, rfl, (reachable_inv G alg src hfit h).key2⟩
  table_init n hn _ := by
    subst hn
    exact ⟨96, by simp [secretWindow, tableLen], rfl⟩
  start_init _ _ _ := ⟨startPos alg, rfl, rfl⟩
  state_kept _ e e' _ hn := by
    cases hn with
    | openRow k ho => obtain ⟨-, -, rfl⟩ := openRow_some G ho; exact Or.inl rfl
    | closeRow k hc => obtain ⟨-, -, rfl⟩ := closeRow_some hc; exact Or.inl rfl
    | statelessReset cid t hs => obtain ⟨rfl, -, -⟩ := statelessReset_some G alg src hs; exact Or.inl rfl
    | draw c k a hs =>
      obtain ⟨r, s', hr, -, -, he⟩ := rowStep_some hs
      cases hc : c.isSelect
      · left
        rw [he]
        show (Call.spec G alg src c).ports a e.ports = e.ports
        rw [(upd_port G alg src c hc a r).2.2.2]; rfl
      · cases c with
        | select d =>
          right
          refine ⟨k, r.stream, d, a.1, by show (e.rows k).map Row.stream = _; rw [hr]; rfl, ?_⟩
          show (rowStep _ e k).map _ = _
          rw [hs]; rfl
        | _ => cases hc
  select_spec d := by
    have h := realizes G alg src (.select d)
      (fun _ e k => selectPort G alg portRange (suitable e k d) d e.ports) (fun _ _ _ _ => rfl)
    have hfg : (fun e k => ((ports G alg src).select e k d).map
        fun r => ((r.1, (ports G alg src).portState r.2), r.2)) =
        rowStep (Call.spec G alg src (.select d)) :=
      funext fun e => funext fun k => select_map G alg src e k d
    rw [← hfg] at h
    exact h

/-- RFC 5452 9.2: one outgoing query attempt: select a port, then draw the
ID. -/
noncomputable def sendQuery (e : State) (k : Nat) (d : Option Destination) :
    Option ((Nat × Nat) × State) :=
  match select G alg src e k d with
  | some (some port, middle) =>
    (rowStep (Call.spec G alg src .queryId) middle k).map fun x => ((x.1, port), x.2)
  | _ => none

/-- The resolver: its query ID draw, and its query attempts. -/
noncomputable def resolver : ResolverImplementation (engine G alg src) :=
  { ports G alg src with
    queryId := rowStep (Call.spec G alg src .queryId)
    querySent := fun e k d id port e' => sendQuery G alg src e k d = some ((id, port), e') }

theorem resolver_obligations (config : PortConfig) (hallowed : alg.Allowed config)
    (hu : alg.Unpredictable) : ResolverObligations G (engine G alg src) config (resolver G alg src) := by
  have hfit : rootStart alg ≤ keystreamLength := by
    cases alg <;> simp [PortAlgorithm.Unpredictable] at hu <;>
      simp [rootStart, resetPos, startPos, tableLen, keystreamLength]
  exact
  { ports := port_obligations G alg src hfit config hallowed
    unpredictable := hu
    range := ⟨rfl, rfl⟩
    distinct := fun _ e h k k' p hp hp' => by
      obtain ⟨r, hr, h1⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨r', hr', h2⟩ := Option.bind_eq_some_iff.1 hp'
      exact (reachable_inv G alg src hfit h).ports_distinct k k' r r' p hr hr' h1 h2
    queryId := realizes G alg src .queryId _ fun _ _ _ _ => rfl
    query_selected := fun _ e k d id port e' _ hsent => by
      change sendQuery G alg src e k d = some ((id, port), e') at hsent
      unfold sendQuery at hsent
      split at hsent
      · rename_i port' middle hsel
        obtain ⟨⟨id', e2⟩, hq, he⟩ := Option.map_eq_some_iff.1 hsent
        obtain ⟨h1, h3⟩ := Prod.mk.inj he
        obtain ⟨h4, h5⟩ := Prod.mk.inj h1
        subst h3; subst h4; subst h5
        obtain ⟨st, r, s', -, hr, h2⟩ := select_some G alg src hsel
        obtain ⟨hp, hdst⟩ := keeps_port G alg src (c := .queryId) rfl hq
        refine ⟨r.stream, middle, by show (e.rows k).map Row.stream = _; rw [hr]; rfl, hsel, hq, ?_, ?_⟩
        · show (e2.rows k).bind Row.port = some port'
          rw [hp, h2]; rfl
        · show (e2.rows k).bind Row.dest = d
          rw [hdst, h2]; rfl
      · cases hsent }

/-- The QUIC draws of the engine. -/
noncomputable def quic : QuicEndpointImplementation (engine G alg src) where
  cidLength := cidLength
  issued := issued
  avoid := avoid src
  cidCapacity := cidCapacity
  issueConnectionId := rowStep (Call.spec G alg src .issueConnectionId)
  pathChallengeData := rowStep (Call.spec G alg src .pathChallengeData)
  resetTokens := src
  resetToken e k cid := rowStep (Call.spec G alg src (.resetToken cid)) e k
  suppliedResetToken e cid t := ∃ k r, e.rows k = some r ∧ (cid, t) ∈ r.tokens
  statelessReset := statelessReset G alg src
  revealed e := e.revealed
  resetFiller e k len := rowStep (Call.spec G alg src (.resetFiller len)) e k
  spinDenominator := spinDenominator
  spinDisabled := rowStep (Call.spec G alg src .spinDisabled)
  spinValue := rowStep (Call.spec G alg src .spinValue)

theorem upd_tokens (c : Call) (hc : ∀ cid, c ≠ .resetToken cid)
    (a : (Call.spec G alg src c).Out) (r : Row) :
    ((Call.spec G alg src c).upd a r).tokens = r.tokens := by
  cases c
  case resetToken cid => exact absurd rfl (hc cid)
  case select d => obtain ⟨p, st⟩ := a; cases p <;> rfl
  all_goals rfl

/-- Only configured-length IDs are retained, and each retained random
token consumes sixteen bytes. Keyed token calls retain no record. -/
theorem token_capacity {seed : Seed} {e : (engine G alg src).State}
    (hr : (engine G alg src).Reachable seed e) :
    ∀ k r, e.rows k = some r →
      r.tokens.length * 16 ≤ r.stream.pos ∧
      (∀ cid t, (cid, t) ∈ r.tokens → cid.length = cidLength) ∧
      (src = .keyed → r.tokens = []) := by
  induction hr with
  | create => intro k r hk; cases hk
  | @next e e' hr hn ih =>
    cases hn with
    | openRow j ho =>
      obtain ⟨-, -, rfl⟩ := openRow_some G ho
      intro k r hk
      simp only [Function.update_apply] at hk
      split_ifs at hk
      · cases hk; exact ⟨Nat.zero_le _, (fun _ _ hm => by cases hm), fun _ => rfl⟩
      · exact ih k r hk
    | closeRow j hc =>
      obtain ⟨-, -, rfl⟩ := closeRow_some hc
      intro k r hk
      simp only [Function.update_apply] at hk
      split_ifs at hk
      exact ih k r hk
    | statelessReset cid t hs =>
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      exact ih
    | draw c j a hs =>
      obtain ⟨r0, s', hj, hd, hb, rfl⟩ := rowStep_some hs
      intro k r hk
      rw [afterDraw_rows] at hk
      split_ifs at hk with hkj
      · cases hk
        obtain ⟨budget, lengths, keyed⟩ := ih j r0 hj
        rw [(upd_stream G alg src c a _).1]
        have forward := (draw_forward G alg src c e j r0.stream a s' hd).2
        by_cases hc : ∃ cid, c = .resetToken cid
        · obtain ⟨cid, rfl⟩ := hc
          cases src with
          | keyed => exact ⟨budget.trans forward, lengths, keyed⟩
          | random =>
            change drawBytes G 16 r0.stream = some (a, s') at hd
            have hstream : r0.stream.skip 16 = s' := congrArg Prod.snd (Option.some.inj hd)
            rw [← hstream]
            dsimp only [Call.spec]
            split_ifs with hlen
            · refine ⟨?_, ?_, fun h => by cases h⟩
              · simp only [List.length_append, List.length_singleton, Stream.skip]
                omega
              · intro id t hm
                rcases List.mem_append.1 hm with hm | hm
                · exact lengths id t hm
                · cases List.mem_singleton.1 hm; exact hlen
            · exact ⟨budget.trans (by simp [Stream.skip]), lengths, fun h => by cases h⟩
        · rw [upd_tokens G alg src c (by simpa using hc)]
          exact ⟨budget.trans forward, lengths, keyed⟩
      · exact ih k r hk

/-- Every retained random token was returned for this ID by an earlier
token call on the execution reaching the current state. -/
theorem tokens_supplied {seed : Seed} {e : (engine G alg src).State}
    (hr : (engine G alg src).Reachable seed e) :
    ∀ k r, e.rows k = some r → ∀ cid t, (cid, t) ∈ r.tokens →
      t.length = 16 ∧ ∃ before after j, (engine G alg src).Reachable seed before ∧
        (quic G alg src).resetToken before j cid = some (t, after) ∧
        Relation.ReflTransGen (Next G alg src) after e := by
  induction hr with
  | create => intro k r hk; cases hk
  | @next e e' hr hn ih =>
    have carry : ∀ k r cid t, e.rows k = some r → (cid, t) ∈ r.tokens →
        t.length = 16 ∧ ∃ before after j, (engine G alg src).Reachable seed before ∧
          (quic G alg src).resetToken before j cid = some (t, after) ∧
          Relation.ReflTransGen (Next G alg src) after e' := by
      intro k r cid t hk ht
      obtain ⟨hl, before, after, j, hb, hd, hp⟩ := ih k r hk cid t ht
      exact ⟨hl, before, after, j, hb, hd, hp.tail hn⟩
    cases hn with
    | openRow j ho =>
      obtain ⟨-, -, rfl⟩ := openRow_some G ho
      intro k r hk cid t ht
      simp only [Function.update_apply] at hk
      split_ifs at hk
      · cases hk; cases ht
      · exact carry k r cid t hk ht
    | closeRow j hc =>
      obtain ⟨-, -, rfl⟩ := closeRow_some hc
      intro k r hk cid t ht
      simp only [Function.update_apply] at hk
      split_ifs at hk
      exact carry k r cid t hk ht
    | statelessReset cid t hs =>
      obtain ⟨rfl, -⟩ := statelessReset_some G alg src hs
      exact fun k r hk cid t ht => carry k r cid t hk ht
    | draw c j a hs =>
      obtain ⟨r0, s', hj, hd, hb, rfl⟩ := rowStep_some hs
      intro k r hk cid t ht
      rw [afterDraw_rows] at hk
      split_ifs at hk with hkj
      · cases hk
        subst k
        have old : (cid, t) ∈ r0.tokens → _ := carry j r0 cid t hj
        cases c with
        | resetToken id =>
          cases src with
          | keyed => exact old ht
          | random =>
            dsimp only [Call.spec] at ht
            split_ifs at ht with hlen
            case neg => exact old ht
            rcases List.mem_append.1 ht with ht | ht
            · exact old ht
            · have he := List.mem_singleton.1 ht
              cases he
              exact ⟨resetToken_length G .random (keyAt G e.root.seed (resetPos alg)) cid _ _ _ hd,
                e, _, j, hr, hs, .refl⟩
        | select d => obtain ⟨p, st⟩ := a; cases p <;> exact old ht
        | _ => exact old ht
      · exact carry k r cid t hk ht

/-- Bounds the actual retained pairs, including their ID and token bytes.
The token-call interface still returns tokens for arbitrary input IDs;
only the configured ID length is retained for subsequent reset delivery. -/
theorem token_storage_bounded (hfit : rootStart alg ≤ keystreamLength) {seed : Seed}
    {e : (engine G alg src).State} (hr : (engine G alg src).Reachable seed e)
    {k : Nat} {r : Row} (hk : e.rows k = some r) :
    r.tokens.length ≤ keystreamLength / 16 ∧
      (r.tokens.map (fun p => p.1.length + p.2.length)).sum ≤
        keystreamLength / 16 * (cidLength + 16) ∧
      (src = .keyed → r.tokens = []) := by
  obtain ⟨budget, lengths, keyed⟩ := token_capacity G alg src hr k r hk
  have hb := (reachable_inv G alg src hfit hr).row_bounded k r hk
  have count : r.tokens.length ≤ keystreamLength / 16 := by omega
  have size : ∀ xs : List (Bytes × Bytes),
      (∀ p ∈ xs, p.1.length + p.2.length = cidLength + 16) →
      (xs.map (fun p => p.1.length + p.2.length)).sum = xs.length * (cidLength + 16) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p xs ih =>
      intro hp
      rw [List.map_cons, List.sum_cons, hp p (by simp),
        ih (fun q hq => hp q (by simp [hq])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  refine ⟨count, ?_, keyed⟩
  rw [size r.tokens (by
    intro p hp
    rw [lengths p.1 p.2 hp, (tokens_supplied G alg src hr k r hk p.1 p.2 hp).1])]
  exact Nat.mul_le_mul_right _ count

/-- Repeated reset requests cannot grow the endpoint record past its
limit, including requests for a CID already in the record. -/
theorem reset_refused_at_capacity (e : State) (cid : Bytes)
    (hfull : cidCapacity ≤ (e.history ++ e.revealed).length) :
    statelessReset G alg src e cid = none := by
  unfold statelessReset
  rw [ite_eq_right (by omega)]

theorem quic_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicEndpointObligations G (engine G alg src) (quic G alg src) where
  separate := separate G alg src hfit
  cid_length := by show CidLength 8; unfold CidLength; decide
  reset_cids := by cases src <;> simp [quic, ResetTokenSource.CidRule, cidLength]
  issueConnectionId := realizes G alg src .issueConnectionId _ fun _ _ _ _ => rfl
  avoid_bounded _ e k h _ := by
    have hi := reachable_inv G alg src hfit h
    show (avoid src e k).length ≤ cidCapacity
    cases src with
    | keyed => exact hi.recorded_le
    | random =>
      unfold avoid
      cases hr : e.rows k with
      | none => exact Nat.zero_le _
      | some r => exact hi.issued_le k r hr rfl
  avoid_own _ e k h _ := by
    show issued e k ⊆ avoid src e k
    cases src with
    | random => exact List.Subset.refl _
    | keyed =>
      unfold issued avoid
      cases hr : e.rows k with
      | none => exact List.nil_subset _
      | some r =>
        exact List.Subset.trans ((reachable_inv G alg _ hfit h).issued_history k r hr rfl)
          (List.subset_append_left _ _)
  avoid_others hkey _ before after e k k' cid _ hissued hpath _ := by
    change src = .keyed at hkey
    subst hkey
    obtain ⟨r, s', -, -, -, he⟩ := rowStep_some hissued
    have h0 : cid ∈ after.history := by
      rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hmono : ∀ x y, Relation.ReflTransGen (Next G alg .keyed) x y → x.history ⊆ y.history := by
      intro x y hxy
      induction hxy with
      | refl => exact List.Subset.refl _
      | tail _ hn ih => exact List.Subset.trans ih (next_history G alg _ hn)
    exact List.mem_append_left _ (hmono after e hpath h0)
  issued_grows := by
    have h := grows G alg src .issueConnectionId Row.issued id (fun _ _ => rfl)
      (fun c' hc' a r => (upd_issued G alg src c' hc' a r).1) (fun _ _ => rfl)
    have hf : (fun e k => (rowStep (Call.spec G alg src .issueConnectionId) e k).map
        fun x => (id x.1, x.2)) = rowStep (Call.spec G alg src .issueConnectionId) :=
      funext fun e => funext fun k => map_pair_id _
    show Grows (engine G alg src) (fun (e : State) (k : Nat) => ((e.rows k).map Row.issued).getD [])
      (rowStep (Call.spec G alg src .issueConnectionId))
    rw [← hf]
    exact h
  pathChallengeData := realizes G alg src .pathChallengeData _ fun _ _ _ _ => rfl
  reset_key _ _ _ _ := ⟨resetPos alg, rfl⟩
  reset_key_fixed _ _ _ _ _ _ _ h := h
  resetToken cid := realizes G alg src (.resetToken cid) _ fun _ e _ h => by
    show EntropySpec.resetToken G src (keyAt G _ (resetPos alg)) cid =
      EntropySpec.resetToken G src (keyAt G e.root.seed (resetPos alg)) cid
    rw [(reachable_inv G alg src hfit h).root_seed]
  statelessReset_spec _ e cid t e' h hs := by
    have rand : src = .random → (quic G alg src).suppliedResetToken e cid t := by
      intro hsrc
      subst src
      change statelessReset G alg .random e cid = some (t, e') at hs
      unfold statelessReset at hs
      split_ifs at hs with hc hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1]
      exact Classical.choose_spec hx
    have length : t.length = 16 := by
      cases src with
      | random =>
        obtain ⟨k, r, hk, hm⟩ := rand rfl
        exact (tokens_supplied G alg .random h k r hk cid t hm).1
      | keyed =>
        have ht := (statelessReset_some G alg .keyed hs).2.1 rfl
        rw [ht]
        simp [List.length_take, Seed.length_eq]
    obtain ⟨rfl, ht, -⟩ := statelessReset_some G alg src hs
    refine ⟨Next.statelessReset cid t hs, List.mem_append_right _ (List.mem_singleton_self _),
      length, ?_, fun hk => ?_⟩
    · intro hsrc
      obtain ⟨k, r, hk, hm⟩ := rand hsrc
      exact ⟨⟨k, r, hk, hm⟩, (tokens_supplied G alg src h k r hk cid t hm).2⟩
    refine ⟨resetPos alg, rfl, ?_⟩
    rw [ht hk, (reachable_inv G alg src hfit h).root_seed]
  revealed_grows _ _ _ _ hn := next_revealed G alg src hn
  avoid_revealed hkey _ e _ _ _ := by
    change src = .keyed at hkey
    subst hkey
    exact List.subset_append_right _ _
  resetFiller len := realizes G alg src (.resetFiller len) _ fun _ _ _ _ => rfl
  spin_denominator := by show SpinDenominator 16; unfold SpinDenominator; decide
  spinDisabled := realizes G alg src .spinDisabled _ fun _ _ _ _ => rfl
  spinValue := realizes G alg src .spinValue _ fun _ _ _ _ => rfl

noncomputable def quicClient : QuicClientImplementation (engine G alg src) where
  initialDcidLength := dcidLength
  initialDcid := rowStep (Call.spec G alg src .initialDcid)

theorem quic_client_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicClientObligations G (engine G alg src) (quicClient G alg src) where
  separate := separate G alg src hfit
  initial_length := by show InitialDcidLength 8; unfold InitialDcidLength; decide
  initialDcid := realizes G alg src .initialDcid _ fun _ _ _ _ => rfl

noncomputable def quicServer : QuicServerImplementation (engine G alg src) where
  tokenNonceLength := nonceLength
  tokenNonce := rowStep (Call.spec G alg src .tokenNonce)

theorem quic_server_obligations (hfit : rootStart alg ≤ keystreamLength) :
    QuicServerObligations G (engine G alg src) (quicServer G alg src) where
  separate := separate G alg src hfit
  token_length := by show TokenNonceLength 16; unfold TokenNonceLength; decide
  tokenNonce := realizes G alg src .tokenNonce _ fun _ _ _ _ => rfl

noncomputable def tlsClient : TlsClientImplementation (engine G alg src) where
  clientRandom := rowStep (Call.spec G alg src .clientRandom)
  legacySessionId := rowStep (Call.spec G alg src .legacySessionId)

theorem tls_client_obligations (hfit : rootStart alg ≤ keystreamLength) :
    TlsClientObligations G (engine G alg src) (tlsClient G alg src) where
  separate := separate G alg src hfit
  clientRandom := realizes G alg src .clientRandom _ fun _ _ _ _ => rfl
  legacySessionId := realizes G alg src .legacySessionId _ fun _ _ _ _ => rfl

noncomputable def tlsServer : TlsServerImplementation (engine G alg src) where
  serverRandom e k sentinel := rowStep (Call.spec G alg src (.serverRandom sentinel)) e k
  ticketAgeAdd := rowStep (Call.spec G alg src .ticketAgeAdd)
  contextLength := contextLength
  usedContexts := usedContexts
  certificateRequestContext := rowStep (Call.spec G alg src .certificateRequestContext)

theorem tls_server_obligations (hfit : rootStart alg ≤ keystreamLength) :
    TlsServerObligations G (engine G alg src) (tlsServer G alg src) where
  separate := separate G alg src hfit
  serverRandom sentinel := realizes G alg src (.serverRandom sentinel) _ fun _ _ _ _ => rfl
  ticketAgeAdd := realizes G alg src .ticketAgeAdd _ fun _ _ _ _ => rfl
  context_length := by show CertificateRequestContextLength 8; unfold CertificateRequestContextLength; decide
  certificateRequestContext := realizes G alg src .certificateRequestContext _ fun _ _ _ _ => rfl
  contexts_grow := by
    have h := grows G alg src .certificateRequestContext Row.contexts id (fun _ _ => rfl)
      (fun c' hc' a r => upd_contexts G alg src c' hc' a r) (fun _ _ => rfl)
    have hf : (fun e k => (rowStep (Call.spec G alg src .certificateRequestContext) e k).map
        fun x => (id x.1, x.2)) = rowStep (Call.spec G alg src .certificateRequestContext) :=
      funext fun e => funext fun k => map_pair_id _
    show Grows (engine G alg src) (fun (e : State) (k : Nat) => ((e.rows k).map Row.contexts).getD [])
      (rowStep (Call.spec G alg src .certificateRequestContext))
    rw [← hf]
    exact h

end

/-! ## Every obligation at once -/

/-- RFC 6056 3.3.4 with the finite keystream: any engine meeting
`PortObligations` with Algorithm 4 has a table that fits in its keystream,
two bytes an entry. So `ports_satisfiable` needs a bound on TABLE_LENGTH;
the one it takes, 2^64 entries, is far below this limit and far above any
table a 32-bit index (`portHash`) can address. -/
theorem table_fits {G : Generator} {E : Engine} {config : PortConfig} {i : PortImplementation E}
    (h : PortObligations G E config i) (n : Nat) (hn : i.algorithm = .doubleHashed n) :
    2 * n ≤ keystreamLength := by
  let seed : Seed := ⟨List.replicate 32 (byte 0), by simp⟩
  obtain ⟨q, hq, -⟩ := h.table_init n hn seed
  have h1 := h.separate.behind seed (E.create seed) _ q .create hq
  have h2 := h.separate.stream_bounded seed (E.create seed) .create
  simp only [WindowUse.length, Secret.length] at h1
  omega

theorem fits_of_table {alg : PortAlgorithm} (h : ∀ n, alg = .doubleHashed n → n ≤ 2 ^ 64) :
    rootStart alg ≤ keystreamLength := by
  cases alg with
  | doubleHashed n =>
    have := h n rfl
    simp only [rootStart, resetPos, startPos, tableLen, keystreamLength]
    omega
  | _ => simp [rootStart, resetPos, startPos, tableLen, keystreamLength]

/-- The entropy spec is satisfiable: one stream and one engine meet every
obligation of every role at once, for every generator, every world clock
rate, every port configuration that allows the engine's algorithm, both
stateless reset token designs, and any algorithm a resolver may use (RFC
5452 9.2: Algorithm 1 or 2), together with the record capacity and row
removal on close. -/
theorem satisfiable (G : Generator) (config : PortConfig) (alg : PortAlgorithm)
    (src : ResetTokenSource) (hallowed : alg.Allowed config) (hu : alg.Unpredictable)
    (ticksPerSecond : Nat) (hticks : 0 < ticksPerSecond) :
    StreamObligations G (streamModel G) ∧
      IsnObligations G (engine G alg src) ticksPerSecond isnRate (iss G ticksPerSecond) ∧
      PortObligations G (engine G alg src) config (ports G alg src) ∧
      ResolverObligations G (engine G alg src) config (resolver G alg src) ∧
      QuicEndpointObligations G (engine G alg src) (quic G alg src) ∧
      QuicClientObligations G (engine G alg src) (quicClient G alg src) ∧
      QuicServerObligations G (engine G alg src) (quicServer G alg src) ∧
      TlsClientObligations G (engine G alg src) (tlsClient G alg src) ∧
      TlsServerObligations G (engine G alg src) (tlsServer G alg src) ∧
      (∀ seed e, (engine G alg src).Reachable seed e →
        (e.history ++ e.revealed).length ≤ cidCapacity ∧
          ((e.history ++ e.revealed).map List.length).sum ≤ cidCapacity * cidLength) ∧
      (∀ seed e k r, (engine G alg src).Reachable seed e → e.rows k = some r →
        r.tokens.length ≤ keystreamLength / 16 ∧
        (r.tokens.map (fun p => p.1.length + p.2.length)).sum ≤
          keystreamLength / 16 * (cidLength + 16) ∧
        (src = .keyed → r.tokens = [])) ∧
      (∀ e e' k, closeRow e k = some e' →
        e'.rows k = none ∧ ∀ j, j ≠ k → e'.rows j = e.rows j) := by
  have hfit : rootStart alg ≤ keystreamLength :=
    fits_of_table fun n hn => by subst hn; exact absurd hu id
  exact ⟨stream_obligations G, isn_obligations G alg src hfit ticksPerSecond hticks,
    port_obligations G alg src hfit config hallowed, resolver_obligations G alg src config hallowed hu,
    quic_obligations G alg src hfit, quic_client_obligations G alg src hfit,
    quic_server_obligations G alg src hfit, tls_client_obligations G alg src hfit,
    tls_server_obligations G alg src hfit,
    fun _ _ hr => record_capacity G alg src hfit hr,
    fun _ _ _ _ hr hk => token_storage_bounded G alg src hfit hr hk,
    fun _ _ _ hc => close_removes_row hc⟩

/-- RFC 6056 3.3 and 5: the same engine meets `PortObligations` with every
algorithm RFC 6056 5 allows, Algorithms 3, 4 and 5 included, so their key,
table and start obligations are met, not vacuous. -/
theorem ports_satisfiable (G : Generator) (config : PortConfig) (alg : PortAlgorithm)
    (src : ResetTokenSource) (hallowed : alg.Allowed config)
    (htable : ∀ n, alg = .doubleHashed n → n ≤ 2 ^ 64) :
    PortObligations G (engine G alg src) config (ports G alg src) :=
  port_obligations G alg src (fits_of_table htable) config hallowed

/-! ## Runs: the engine does each thing

Each obligation that asks for a draw is met by a call that returns a value,
not by a call that never returns. The runs open connection 0 on a fresh
engine and make every call. Draws that cannot fail are shown for every
generator, algorithm, token design and seed. Port selection with Algorithm 1
or 2, a query attempt, and a second connection ID on the same connection
depend on the keystream's bytes, so they run on a concrete generator,
`counting`, whose keystream byte `i` is `i mod 256`. -/

section
variable (G : Generator) (alg : PortAlgorithm) (src : ResetTokenSource) (seed : Seed)

/-- Connection 0, just opened. -/
def row0 : Row :=
  ⟨Stream.new (childSeed G ⟨seed, rootStart alg⟩), rootStart alg, none, false, none, [], [], []⟩

/-- A fresh engine with connection 0 opened. -/
def opened : State :=
  { create G alg seed with
    root := ⟨seed, rootStart alg + 32⟩
    rows := Function.update (fun _ => none) 0 (some (row0 G alg seed)) }

theorem opened_row : (opened G alg seed).rows 0 = some (row0 G alg seed) := by simp [opened]

theorem small_pos {n : Nat} (h : n ≤ 2 ^ 32) : n ≤ keystreamLength := by
  unfold keystreamLength; omega

/-- Opening connection 0 on a fresh engine is a transition. -/
theorem run_open (hfit : rootStart alg + 32 ≤ keystreamLength) :
    openRow G (create G alg seed) 0 = some (opened G alg seed) ∧
      (engine G alg src).Reachable seed (opened G alg seed) := by
  have h : openRow G (create G alg seed) 0 = some (opened G alg seed) := by
    unfold openRow create
    dsimp only
    rw [ite_eq_left hfit]
    rfl
  exact ⟨h, .next .create (Next.openRow 0 h)⟩

/-- A live connection closes, leaves no row, and its key can immediately be
opened again with a fresh fork and empty per-connection records. -/
theorem run_close (hfit : rootStart alg + 64 ≤ keystreamLength) :
    ∃ closed reopened,
      (engine G alg src).Reachable seed (opened G alg seed) ∧
      closeRow (opened G alg seed) 0 = some closed ∧ closed.rows 0 = none ∧
      openRow G closed 0 = some reopened ∧
      (engine G alg src).Reachable seed reopened ∧
      ∃ r, reopened.rows 0 = some r ∧ r.issued = [] ∧ r.contexts = [] ∧ r.tokens = [] ∧
        r.window = rootStart alg + 32 := by
  have hr := (run_open G alg src seed (by omega)).2
  let closed := { opened G alg seed with rows := Function.update (opened G alg seed).rows 0 none }
  have hc : closeRow (opened G alg seed) 0 = some closed := by
    simp [closeRow, opened_row, closed]
  have hn : closed.rows 0 = none := by simp [closed]
  have hb : closed.root.pos + 32 ≤ keystreamLength := by
    simpa [closed, opened, Nat.add_assoc] using hfit
  let reopened := { closed with
    root := (fork G closed.root).2
    rows := Function.update closed.rows 0
      (some ⟨(fork G closed.root).1, closed.root.pos, none, false, none, [], [], []⟩) }
  have ho : openRow G closed 0 = some reopened := by
    simp only [openRow, hn, hb, ↓reduceIte]; rfl
  refine ⟨closed, reopened, hr, hc, hn, ho, .next (.next hr (Next.closeRow 0 hc))
    (Next.openRow 0 ho), ?_⟩
  refine ⟨⟨(fork G closed.root).1, closed.root.pos, none, false, none, [], [], []⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  simp [reopened]

theorem rowStep_of_some {c : Call} {e : State} {k : Nat} {r : Row} (hr : e.rows k = some r)
    {a : (Call.spec G alg src c).Out} {s' : Stream}
    (hd : (Call.spec G alg src c).draw e k r.stream = some (a, s')) (hb : s'.pos ≤ keystreamLength) :
    rowStep (Call.spec G alg src c) e k = some (a, afterDraw _ e k r a s') := by
  rw [rowStep_of_draw hr, hd]
  dsimp only
  rw [ite_eq_left hb]

theorem drawFresh_nil (len : Nat) (s : Stream) :
    drawFresh G [] len s = some (G.window s.seed s.pos len, s.skip len) := by
  have hx : ∃ k, G.window s.seed (s.pos + len * k) len ∉ ([] : List Bytes) := ⟨0, List.not_mem_nil⟩
  have h0 : Nat.find hx = 0 := (Nat.find_eq_zero hx).2 List.not_mem_nil
  unfold drawFresh
  rw [dite_eq_left hx, h0]
  simp

theorem within_of_lt (cap : Nat) (avoid : List Bytes) (len : Nat) (s : Stream)
    (h : avoid.length < cap) :
    issueConnectionIdWithin G cap avoid len s = drawFresh G avoid len s := by
  unfold issueConnectionIdWithin
  rw [ite_eq_left h]
  rfl

theorem bind_some {α β : Type} {d : Draw α} {f : α → Draw β} {s : Stream} {a : α} {s' : Stream}
    (h : d s = some (a, s')) : (d >>= f) s = f a s' := by
  simp [Bind.bind, StateT.bind, h]

open Classical in
/-- The rejection loop accepts its first word when that word is at least the
threshold. -/
theorem randomBelow_first (s : Stream) (bound : Nat) (h0 : bound ≠ 0)
    (h : threshold bound ≤ wordAt G s 0) :
    randomBelow G s bound = some (wordAt G s 0 % bound, s.skip 8) := by
  have hx : ∃ k, Accepts G s bound k := ⟨0, h⟩
  have hf : Nat.find hx = 0 := (Nat.find_eq_zero hx).2 h
  unfold randomBelow
  rw [ite_eq_right h0, dite_eq_left hx, hf]

/-- Every call on connection 0 that cannot fail returns its value: the
values of RFC 5452 9.2, RFC 9000 5.1, 7.2, 8.1.4, 8.2.1, 10.3, 10.3.2 and
17.4, and RFC 8446 4.1.2, 4.1.3, 4.3.2 and 4.6.1. -/
theorem run_draws :
    let e := opened G alg seed
    let s := (row0 G alg seed).stream
    (∃ e', (resolver G alg src).queryId e 0 = some (leNat (fill G s 2).1, e')) ∧
      (∃ e', (quic G alg src).issueConnectionId e 0 = some (G.window s.seed 0 cidLength, e')) ∧
      (∃ e', (quic G alg src).pathChallengeData e 0 = some ((fill G s 8).1, e')) ∧
      (∃ e', (quic G alg src).resetFiller e 0 16 = some ((fill G s 16).1, e')) ∧
      (∃ e', (quic G alg src).spinDisabled e 0 = some (decide (wordAt G s 0 % 16 = 0), e')) ∧
      (∃ e', (quic G alg src).spinValue e 0 =
        some (decide (((fill G s 1).1.headD (byte 0)).val % 2 = 1), e')) ∧
      (∀ cid, ∃ t e', (quic G alg src).resetToken e 0 cid = some (t, e') ∧ t.length = 16) ∧
      (∃ e', (quicClient G alg src).initialDcid e 0 = some ((fill G s 8).1, e')) ∧
      (∃ e', (quicServer G alg src).tokenNonce e 0 = some ((fill G s 16).1, e')) ∧
      (∃ e', (tlsClient G alg src).clientRandom e 0 = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsClient G alg src).legacySessionId e 0 = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsServer G alg src).serverRandom e 0 none = some ((fill G s 32).1, e')) ∧
      (∃ e', (tlsServer G alg src).ticketAgeAdd e 0 = some (leNat (fill G s 4).1, e')) ∧
      (∃ e', (tlsServer G alg src).certificateRequestContext e 0 =
        some (G.window s.seed 0 contextLength, e')) := by
  intro e s
  have hr := opened_row G alg seed
  have bytes : ∀ (c : Call) (n : Nat) {a : (Call.spec G alg src c).Out},
      (Call.spec G alg src c).draw e 0 s = some (a, s.skip n) → n ≤ 2 ^ 32 →
      ∃ e', rowStep (Call.spec G alg src c) e 0 = some (a, e') := by
    intro c n a hd hn
    exact ⟨_, rowStep_of_some G alg src hr hd (small_pos (by simp [s, row0, Stream.skip, Stream.new]; exact hn))⟩
  have havoid : avoid src e 0 = [] := by cases src <;> simp [avoid, e, opened, row0, create]
  refine ⟨bytes .queryId 2 rfl (by norm_num), bytes .issueConnectionId cidLength ?_ (by decide),
    bytes .pathChallengeData 8 rfl (by norm_num), bytes (.resetFiller 16) 16 rfl (by norm_num),
    bytes .spinDisabled 8 ?_ (by norm_num), bytes .spinValue 1 rfl (by norm_num), fun cid => ?_,
    bytes .initialDcid 8 rfl (by norm_num), bytes .tokenNonce 16 rfl (by norm_num),
    bytes .clientRandom 32 rfl (by norm_num), bytes .legacySessionId 32 rfl (by norm_num),
    bytes (.serverRandom none) 32 rfl (by norm_num), bytes .ticketAgeAdd 4 rfl (by norm_num),
    bytes .certificateRequestContext contextLength ?_ (by decide)⟩
  · show issueConnectionIdWithin G cidCapacity (avoid src e 0) cidLength s = _
    rw [havoid, within_of_lt G _ _ _ _ (by unfold cidCapacity; norm_num), drawFresh_nil]
    rfl
  · show (drawBelow G 16 >>= fun v => pure (decide (v = 0))) s = _
    have h16 : drawBelow G 16 s = some (wordAt G s 0 % 16, s.skip 8) :=
      randomBelow_first G s 16 (by decide) (by simp [threshold])
    rw [bind_some h16]
    rfl
  · cases src with
    | random =>
      obtain ⟨e', h⟩ := bytes (.resetToken cid) 16 rfl (by norm_num)
      exact ⟨_, e', h, by simp⟩
    | keyed =>
      obtain ⟨e', h⟩ := bytes (.resetToken cid) 0 rfl (by norm_num)
      exact ⟨_, e', h, by simp [(prf G _ cid).length_eq]⟩
  · show drawFresh G (usedContexts e 0) contextLength s = _
    have : usedContexts e 0 = [] := by simp [usedContexts, e, opened, row0]
    rw [this, drawFresh_nil]
    rfl

/-- RFC 9000 10.3 and 10.3.2: with a static key, a stateless reset is sent
with the keyed token and the connection ID is recorded as revealed. -/
theorem run_statelessReset (cid : Bytes) (hlen : cid.length = cidLength) :
    statelessReset G alg .keyed (opened G alg seed) cid =
      some ((prf G (keyAt G seed (resetPos alg)) cid).bytes.take 16,
        { opened G alg seed with revealed := [cid] }) := by
  unfold statelessReset
  rw [ite_eq_left (by simp [opened, create, cidCapacity, hlen])]
  rfl

/-- RFC 9000 10.3 and 10.3.2 with random tokens: connection 0 draws the token
for `cid` (16 bytes of its stream); a stateless reset for `cid` then carries
that token, and `cid` is recorded as revealed. -/
theorem run_statelessReset_random (cid : Bytes) (hlen : cid.length = cidLength) :
    let s := (row0 G alg seed).stream
    ∃ e1 e2, (quic G alg .random).resetToken (opened G alg seed) 0 cid = some ((fill G s 16).1, e1) ∧
      (quic G alg .random).statelessReset e1 cid = some ((fill G s 16).1, e2) ∧
      cid ∈ (quic G alg .random).revealed e2 := by
  intro s
  have hr := opened_row G alg seed
  have h1 := rowStep_of_some G alg .random (c := .resetToken cid) hr (a := (fill G s 16).1)
    (s' := s.skip 16) rfl (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  let e1 := afterDraw (Call.spec G alg .random (.resetToken cid)) (opened G alg seed) 0 (row0 G alg seed)
    (fill G s 16).1 (s.skip 16)
  have hrows : ∀ k r, e1.rows k = some r → r.tokens = [(cid, (fill G s 16).1)] := by
    intro k r hk
    simp only [e1, afterDraw, Function.update_apply] at hk
    split_ifs at hk with h0
    · cases hk; simp [Call.spec, hlen, row0]
    · simp [opened, h0] at hk
  have hex : ∃ t k r, e1.rows k = some r ∧ (cid, t) ∈ r.tokens :=
    ⟨(fill G s 16).1, 0,
      (Call.spec G alg .random (.resetToken cid)).upd (fill G s 16).1 { row0 G alg seed with stream := s.skip 16 },
      by simp [e1, afterDraw],
      by simp [Call.spec, hlen, row0]⟩
  have hchoose : Classical.choose hex = (fill G s 16).1 := by
    obtain ⟨k, r, hk, hm⟩ := Classical.choose_spec hex
    rw [hrows k r hk] at hm
    simpa using hm
  have hroom : (e1.history ++ e1.revealed).length < cidCapacity := by
    simp [e1, afterDraw, Call.spec, opened, create, cidCapacity]
  refine ⟨e1, { e1 with revealed := e1.revealed ++ [cid] }, h1, ?_, by simp [quic]⟩
  show statelessReset G alg .random e1 cid = _
  unfold statelessReset
  rw [ite_eq_left ⟨hroom, hlen⟩]
  dsimp only
  rw [dite_eq_left hex, hchoose]

theorem alg2_first (r : PortRange) (suitable : Nat → Bool) (c : Nat) (s : Stream) (i : Nat) (s' : Stream)
    (h : drawBelow G r.count s = some (i, s')) (hs : suitable (r.low + i) = true) :
    alg2 G r suitable (c + 1) s = some (some (r.low + i), s') := by
  simp [alg2, Bind.bind, StateT.bind, h, hs, Pure.pure, StateT.pure]

open Classical in
theorem suitable_opened (d : Option Destination) : suitable (opened G alg seed) 0 d = fun _ => true := by
  funext p
  unfold suitable
  rw [decide_eq_true_iff]
  intro k' hk' r hr
  simp [opened, hk'] at hr

/-- RFC 6056 3.3: a selection on connection 0 returns the port the
algorithm gives when every port is suitable. -/
theorem run_select {d : Option Destination} {p : Nat} {st : PortState} {s' : Stream}
    (hd : selectPort G alg portRange (fun _ => true) d (opened G alg seed).ports (row0 G alg seed).stream =
      some ((some p, st), s'))
    (hb : s'.pos ≤ keystreamLength) :
    ∃ e', (ports G alg src).select (opened G alg seed) 0 d = some (some p, e') ∧
      (ports G alg src).sourcePort e' 0 = some p ∧ (ports G alg src).destination e' 0 = d ∧
      ∃ r, e'.rows 0 = some r ∧ r.stream = s' := by
  have hd' : (Call.spec G alg src (.select d)).draw (opened G alg seed) 0 (row0 G alg seed).stream =
      some ((some p, st), s') := by
    show selectPort G alg portRange (suitable (opened G alg seed) 0 d) d _ _ = _
    rw [suitable_opened]
    exact hd
  have h := rowStep_of_some G alg src (opened_row G alg seed) hd' hb
  refine ⟨_, by show (rowStep _ _ 0).map _ = _; rw [h]; rfl, ?_, ?_, ?_⟩
  · simp [ports, afterDraw, Call.spec]
  · simp [ports, afterDraw, Call.spec]
  · exact ⟨(Call.spec G alg src (.select d)).upd (some p, st) { row0 G alg seed with stream := s' },
      by simp [afterDraw], (upd_stream G alg src (.select d) _ _).1⟩

/-- RFC 6056 3.3.3 and 3.3.4: Algorithms 3 and 4 select a port for
connection 0 toward a destination, for every generator. -/
theorem run_select_hashed (dst : Destination) :
    (∃ p e', (ports G .hashed src).select (opened G .hashed seed) 0 (some dst) = some (some p, e')) ∧
      ∃ p e', (ports G (.doubleHashed 8) src).select (opened G (.doubleHashed 8) seed) 0 (some dst) =
        some (some p, e') := by
  constructor
  · obtain ⟨e', h, -⟩ := run_select G .hashed src seed (d := some dst) rfl
      (small_pos (by simp [row0, Stream.new]))
    exact ⟨_, e', h⟩
  · obtain ⟨e', h, -⟩ := run_select G (.doubleHashed 8) src seed (d := some dst) rfl
      (small_pos (by simp [row0, Stream.new]))
    exact ⟨_, e', h⟩

theorem alg5_first (r : PortRange) (N c next : Nat) (s : Stream) (i : Nat) (s' : Stream)
    (h : drawBelow G N s = some (i, s')) :
    alg5 G r (fun _ => true) N (c + 1) next s =
      some ((some (r.low + (next + i + 1) % 2 ^ 32 % r.count), (next + i + 1) % 2 ^ 32), s') := by
  simp [alg5, Bind.bind, StateT.bind, h, Pure.pure, StateT.pure]

/-- RFC 6056 3.3.5: Algorithm 5 with N = 1 selects a port for connection 0,
for every generator. -/
theorem run_select_randomIncrements (dst : Option Destination) :
    ∃ p e', (ports G (.randomIncrements 1) src).select (opened G (.randomIncrements 1) seed) 0 dst =
      some (some p, e') := by
  have h1 : drawBelow G 1 (row0 G (.randomIncrements 1) seed).stream =
      some (wordAt G (row0 G _ seed).stream 0 % 1, (row0 G _ seed).stream.skip 8) :=
    randomBelow_first G _ 1 (by decide) (by simp [threshold])
  obtain ⟨e', h, -⟩ := run_select G (.randomIncrements 1) src seed (d := dst)
    (s' := (row0 G _ seed).stream.skip 8)
    (by
      simp only [selectPort]
      rw [show portRange.count = 64511 + 1 from rfl, bind_some (alg5_first G portRange 1 64511 _ _ _ _ h1)]
      rfl)
    (small_pos (by simp [row0, Stream.new, Stream.skip]))
  exact ⟨_, e', h⟩

end

/-- A concrete generator for the runs that depend on the keystream's bytes:
keystream byte `i` is `i mod 256` for every seed. It is a generator in the
spec's sense (64-byte blocks), not a secure one. -/
def counting : Generator where
  block _ c := (List.range 64).map fun i => byte (c * 64 + i)
  length_block _ _ := by simp

theorem counting_window (seed : Seed) (i n : Nat) :
    counting.window seed i n = (List.range n).map fun k => byte (i + k) := by
  unfold Generator.window
  congr 1
  funext k
  simp only [Generator.byteAt, counting]
  rw [List.getD_eq_getElem _ _ (by simp; exact Nat.mod_lt _ (by norm_num))]
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem counting_word (seed : Seed) : wordAt counting ⟨seed, 0⟩ 0 = 0x0706050403020100 := by
  simp only [wordAt, counting_window]
  rfl

section
variable (src : ResetTokenSource)

/-- The first draw below the range's size on connection 0 with the counting
generator: its first word is 0x0706050403020100. -/
theorem counting_below (alg : PortAlgorithm) :
    drawBelow counting portRange.count (row0 counting alg Examples.zeroSeed).stream =
      some (0x0706050403020100 % 64512, (row0 counting alg Examples.zeroSeed).stream.skip 8) := by
  have hw : wordAt counting (row0 counting alg Examples.zeroSeed).stream 0 = 0x0706050403020100 :=
    counting_word _
  have := randomBelow_first counting (row0 counting alg Examples.zeroSeed).stream 64512 (by decide)
    (by rw [hw]; decide)
  rw [hw] at this
  exact this

/-- RFC 6056 3.3 and RFC 5452 9.2: when the algorithm gives connection 0
port 1024 + 0x0706050403020100 mod 64512 with the counting generator, a
selection returns that port, and a query attempt on the connection selects
it and draws its ID. -/
theorem run_resolver_of (alg : PortAlgorithm) (dst : Destination)
    (hsel : selectPort counting alg portRange (fun _ => true) (some dst)
      (opened counting alg Examples.zeroSeed).ports (row0 counting alg Examples.zeroSeed).stream =
      some ((some (1024 + 0x0706050403020100 % 64512), (opened counting alg Examples.zeroSeed).ports),
        (row0 counting alg Examples.zeroSeed).stream.skip 8)) :
    (∃ e', (ports counting alg src).select (opened counting alg Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting alg src).querySent (opened counting alg Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' := by
  let s := (row0 counting alg Examples.zeroSeed).stream
  obtain ⟨e', h, -, -, r, hr, hrs⟩ := run_select counting alg src Examples.zeroSeed (d := some dst)
    hsel (small_pos (by simp [row0, Stream.new, Stream.skip]))
  refine ⟨⟨e', h⟩, ?_⟩
  have hq := rowStep_of_some counting alg src (c := .queryId) hr rfl
    (small_pos (by simp [hrs, row0, Stream.new, Stream.skip]))
  have hsend : sendQuery counting alg src (opened counting alg Examples.zeroSeed) 0 (some dst) =
      some ((leNat (counting.window r.stream.seed r.stream.pos 2), 1024 + 0x0706050403020100 % 64512),
        afterDraw (Call.spec counting alg src .queryId) e' 0 r
          (leNat (counting.window r.stream.seed r.stream.pos 2)) (r.stream.skip 2)) := by
    unfold sendQuery
    rw [show select counting alg src (opened counting alg Examples.zeroSeed) 0 (some dst) = _ from h]
    dsimp only
    rw [hq]
    rfl
  exact ⟨_, _, hsend⟩

/-- RFC 6056 3.3.2 and RFC 5452 9.2: with Algorithm 2 and the counting
generator, connection 0 is given port 1024 + 0x0706050403020100 mod 64512,
and a query attempt on it selects that port and draws its ID. -/
theorem run_resolver (dst : Destination) :
    (∃ e', (ports counting .redraw src).select (opened counting .redraw Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting .redraw src).querySent (opened counting .redraw Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' :=
  run_resolver_of src .redraw dst (by
    show (alg2 counting portRange (fun _ => true) portRange.count >>= fun p => pure (p, _)) _ = _
    rw [show portRange.count = 64511 + 1 from rfl,
      bind_some (alg2_first counting portRange (fun _ => true) 64511 _ _ _ (counting_below .redraw) rfl)]
    rfl)

/-- RFC 6056 3.3.1 and RFC 5452 9.2: with Algorithm 1 and the counting
generator, connection 0 is given port 1024 + 0x0706050403020100 mod 64512
(the drawn port is suitable, so the upward scan stops at once), and a query
attempt on it selects that port and draws its ID. -/
theorem run_resolver_simple (dst : Destination) :
    (∃ e', (ports counting .simple src).select (opened counting .simple Examples.zeroSeed) 0 (some dst) =
      some (some (1024 + 0x0706050403020100 % 64512), e')) ∧
    ∃ id e', (resolver counting .simple src).querySent (opened counting .simple Examples.zeroSeed) 0 (some dst) id
      (1024 + 0x0706050403020100 % 64512) e' :=
  run_resolver_of src .simple dst (by
    show (alg1 counting portRange (fun _ => true) >>= fun p => pure (p, _)) _ = _
    have h1 : alg1 counting portRange (fun _ => true) (row0 counting .simple Examples.zeroSeed).stream =
        some (scanUp portRange (fun _ => true) portRange.count (portRange.low + 0x0706050403020100 % 64512),
          (row0 counting .simple Examples.zeroSeed).stream.skip 8) := by
      unfold alg1
      rw [bind_some (counting_below .simple)]
      rfl
    rw [bind_some h1, show portRange.count = 64511 + 1 from rfl]
    rfl)

/-- RFC 9000 5.1: two connection IDs issued on connection 0 with the
counting generator are its keystream bytes 0-7 and 8-15, and differ. With a
static key the first is then in `avoid` for every live connection. -/
theorem run_two_cids :
    let e := opened counting .redraw Examples.zeroSeed
    let s := (row0 counting .redraw Examples.zeroSeed).stream
    ∃ e1 e2, (quic counting .redraw src).issueConnectionId e 0 = some (counting.window s.seed 0 8, e1) ∧
      (quic counting .redraw src).issueConnectionId e1 0 = some (counting.window s.seed 8 8, e2) ∧
      counting.window s.seed 0 8 ≠ counting.window s.seed 8 8 := by
  intro e s
  have hr := opened_row counting .redraw Examples.zeroSeed
  have hne : counting.window s.seed 0 8 ≠ counting.window s.seed 8 8 := by
    rw [counting_window, counting_window]; decide
  have h1 := rowStep_of_some counting .redraw src (c := .issueConnectionId) hr
    (a := counting.window s.seed 0 8) (s' := s.skip 8)
    (by
      show issueConnectionIdWithin counting cidCapacity (avoid src e 0) 8 s = _
      have : avoid src e 0 = [] := by cases src <;> simp [avoid, e, opened, row0, create]
      rw [this, within_of_lt counting _ _ _ _ (by unfold cidCapacity; norm_num), drawFresh_nil]
      rfl)
    (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  let e1 := afterDraw (Call.spec counting .redraw src .issueConnectionId) e 0 (row0 counting .redraw Examples.zeroSeed)
    (counting.window s.seed 0 8) (s.skip 8)
  have hr1 : e1.rows 0 = some { row0 counting .redraw Examples.zeroSeed with
      stream := s.skip 8, issued := [counting.window s.seed 0 8] } := by
    simp [e1, afterDraw, Call.spec, row0]
  have havoid : avoid src e1 0 ⊆ [counting.window s.seed 0 8] := by
    cases src
    · simp [avoid, hr1, row0]
    · simp [avoid, e1, afterDraw, Call.spec, e, opened, create]
  have hfresh : ∀ (used : List Bytes), used ⊆ [counting.window s.seed 0 8] →
      drawFresh counting used 8 (s.skip 8) = some (counting.window s.seed 8 8, (s.skip 8).skip 8) := by
    intro used hu
    have hnot : counting.window s.seed 8 8 ∉ used := fun hm => hne (List.mem_singleton.1 (hu hm)).symm
    have hx : ∃ k, counting.window (s.skip 8).seed ((s.skip 8).pos + 8 * k) 8 ∉ used :=
      ⟨0, by simpa [s, row0, Stream.new, Stream.skip] using hnot⟩
    have h0 : Nat.find hx = 0 :=
      (Nat.find_eq_zero hx).2 (by simpa [s, row0, Stream.new, Stream.skip] using hnot)
    unfold drawFresh
    rw [dite_eq_left hx, h0]
    simp [s, row0, Stream.new, Stream.skip]
  have hlen : (avoid src e1 0).length < cidCapacity := by
    cases src
    · simp [avoid, hr1, row0, cidCapacity]
    · simp [avoid, e1, afterDraw, Call.spec, e, opened, create, cidCapacity]
  have h2 := rowStep_of_some counting .redraw src (c := .issueConnectionId) hr1
    (by
      show issueConnectionIdWithin counting cidCapacity (avoid src e1 0) 8 (s.skip 8) = _
      rw [within_of_lt counting _ _ _ _ hlen]
      exact hfresh _ havoid)
    (small_pos (by simp [s, row0, Stream.new, Stream.skip]))
  exact ⟨_, _, h1, h2, hne⟩

end

/-- Core's stream returns its draws: 16 bytes, a fork, and a uniform value
below 16 (every word is accepted for a power of two), for every generator
and seed. -/
theorem run_stream (G : Generator) (seed : Seed) :
    (streamModel G).fill (Stream.new seed) 16 = some (fill G (Stream.new seed) 16) ∧
      (streamModel G).fork (Stream.new seed) = some (fork G (Stream.new seed)) ∧
      (streamModel G).randomBelow (Stream.new seed) 16 =
        some (wordAt G (Stream.new seed) 0 % 16, (Stream.new seed).skip 8) := by
  refine ⟨?_, ?_, ?_⟩
  · show (if (Stream.new seed).pos + 16 ≤ keystreamLength then some (fill G (Stream.new seed) 16)
      else none) = _
    exact ite_eq_left (small_pos (by simp [Stream.new]))
  · show (if (Stream.new seed).pos + 32 ≤ keystreamLength then some (fork G (Stream.new seed))
      else none) = _
    exact ite_eq_left (small_pos (by simp [Stream.new]))
  show (match randomBelow G (Stream.new seed) 16 with
    | some (v, s') => if s'.pos ≤ keystreamLength then some (v, s') else none
    | none => none) = _
  rw [randomBelow_first G _ 16 (by decide) (by simp [threshold])]
  exact ite_eq_left (small_pos (by simp [Stream.new, Stream.skip]))

/-- RFC 9293 3.4.1: on a microsecond world clock the engine's ISN at time
1000 is 250 counts past F() of the pair, for every generator. -/
theorem run_iss (G : Generator) (e : State) (p : SocketPair) :
    iss G 1000000 e 1000 p = (250 + isnHash G (keyAt G e.root.seed 0) p) % 2 ^ 32 := by
  simp [iss, isn, isnClock, isnRate]

/-! ## The conflict the RFC 9000 5.1.1 limit removes

Before the limit, `QuicEndpointObligations.issueConnectionId` was
`RealizesRow E i.issueConnectionId (fun _ e k => issueConnectionId G (i.avoid e k) i.cidLength)`:
an engine had to issue an ID whenever the draw gave one. With `avoid_own`
and `issued_grows`, unchanged, every issue adds an ID to `avoid` that was
not in it, so a peer that keeps retiring IDs on one live connection makes
`avoid` grow past any bound the engine sets. With a static key the IDs of
closed connections stay in `avoid` too (`avoid_others`, RFC 9000 10.3.2).
That is against the capacity rule: what an untrusted source can grow must
be bounded at a refusal the protocol has. RFC 9000 5.1.1 has that refusal
("An endpoint MAY limit the total number of connection IDs issued for each
connection"), and the fixed spec takes it (`issueConnectionIdWithin`,
`QuicEndpointObligations.avoid_bounded`). -/

/-- The old obligations admit no bound on `avoid`: for every engine, the old
`issueConnectionId` rule, `avoid_own`, `issued_grows` and a bound `C` on
`avoid` cannot all hold once a live row has room for `C + 1` issues and the
generator gives a new value within `B` bytes while `avoid` holds at most `C`
IDs. -/
theorem unbounded_before {G : Generator} {E : Engine}
    (avoid issued : E.State → E.Key → List Bytes) (f : E.State → E.Key → Option (Bytes × E.State))
    (len C B : Nat)
    (hissue : RealizesRow E f (fun _ e k => EntropySpec.issueConnectionId G (avoid e k) len))
    (hown : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → issued e k ⊆ avoid e k)
    (hgrows : Grows E issued f)
    (hbound : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → (avoid e k).length ≤ C)
    {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hspace : ∀ (used : List Bytes) (t : Stream), t.seed = s.seed → t.pos ≤ s.pos + C * B →
      used.length ≤ C → ∃ v t', drawFresh G used len t = some (v, t') ∧ t'.pos ≤ t.pos + B)
    (hroom : s.pos + (C + 1) * B ≤ keystreamLength) : False := by
  have step : ∀ n, n ≤ C + 1 → ∃ (e' : E.State) (t : Stream) (L : List Bytes), E.Reachable seed e' ∧
      E.row e' k = some t ∧ t.seed = s.seed ∧ t.pos ≤ s.pos + n * B ∧ L.length = n ∧ L.Nodup ∧
      L ⊆ issued e' k := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨e, s, [], hr, hs, rfl, by simp, rfl, List.nodup_nil, List.nil_subset _⟩
    | succ n ih =>
      intro hn
      obtain ⟨e1, t, L, hr1, ht, hseed, hpos, hlen, hnd, hsub⟩ := ih (by omega)
      have hlive : (E.row e1 k).isSome := by rw [ht]; rfl
      have hnB := Nat.mul_le_mul_right B (show n ≤ C by omega)
      have hsucc := Nat.mul_le_mul_right B (show n + 1 ≤ C + 1 by omega)
      have hmul : (n + 1) * B = n * B + B := Nat.succ_mul n B
      obtain ⟨v, t', hd, ht'⟩ := hspace (avoid e1 k) t hseed (by omega) (hbound seed e1 k hr1 hlive)
      have hb : t'.pos ≤ keystreamLength := by omega
      have hd' : EntropySpec.issueConnectionId G (avoid e1 k) len t = some (v, t') := hd
      have h0 := hissue seed e1 k t hr1 ht
      dsimp only at h0
      rw [hd'] at h0
      dsimp only at h0
      rw [ite_eq_left hb] at h0
      obtain ⟨e2, hf, hn2, ht2, hw, -⟩ := h0
      have hiss := (hgrows seed e1 e2 k hr1 hn2 hlive hw).1 v hf
      have hfresh := (drawFresh_fresh G _ _ _ _ _ hd).1
      have hvL : v ∉ L := fun hm => hfresh (hown seed e1 k hr1 hlive (hsub hm))
      have hfw := Forward.drawFresh G _ _ t v t' hd
      refine ⟨e2, t', L ++ [v], .next hr1 hn2, ht2, hfw.1.trans hseed, by omega, by simp [hlen], ?_, ?_⟩
      · rw [← List.concat_eq_append]
        exact List.Nodup.concat hvL hnd
      · intro x hx
        rw [hiss]
        rcases List.mem_append.1 hx with h1 | h1
        · exact List.mem_append_left _ (hsub h1)
        · exact List.mem_append_right _ h1
  obtain ⟨e', t, L, hr', ht, -, -, hlen, hnd, hsub⟩ := step (C + 1) le_rfl
  have hlive : (E.row e' k).isSome := by rw [ht]; rfl
  have h1 := hbound seed e' k hr' hlive
  have h2 := (hnd.subperm (List.Subset.trans hsub (hown seed e' k hr' hlive))).length_le
  omega

/-- The counting generator with one-byte connection IDs meets the premise of
`unbounded_before` for every `C` below 256: the next 256 keystream bytes take
every byte value, so one of them is not among `C` IDs. -/
theorem counting_space (C : Nat) (hC : C < 256) (s : Stream) :
    ∀ (used : List Bytes) (t : Stream), t.seed = s.seed → t.pos ≤ s.pos + C * 256 →
      used.length ≤ C → ∃ v t', drawFresh counting used 1 t = some (v, t') ∧ t'.pos ≤ t.pos + 256 := by
  intro used t _ _ hu
  have hwin : ∀ j, counting.window t.seed (t.pos + 1 * j) 1 = [byte (t.pos + j)] := by
    intro j
    rw [counting_window]
    simp
  have hex : ∃ j, j < 256 ∧ counting.window t.seed (t.pos + 1 * j) 1 ∉ used := by
    refine Classical.byContradiction fun hno => ?_
    have hall : ∀ j, j < 256 → counting.window t.seed (t.pos + 1 * j) 1 ∈ used := by
      intro j hj
      exact Classical.byContradiction fun hm => hno ⟨j, hj, hm⟩
    let L := (List.range 256).map fun j => counting.window t.seed (t.pos + 1 * j) 1
    have hnd : L.Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro x hx y hy hxy
      rw [hwin, hwin] at hxy
      have hv := congrArg (fun b : Bytes => (b.headD (byte 0)).val) hxy
      simp only [List.headD_cons, byte_val] at hv
      have := List.mem_range.1 hx
      have := List.mem_range.1 hy
      omega
    have hsub : L ⊆ used := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hall j (List.mem_range.1 hj)
    have := (hnd.subperm hsub).length_le
    simp only [L, List.length_map, List.length_range] at this
    omega
  obtain ⟨j, hj, hnot⟩ := hex
  have hx : ∃ q, counting.window t.seed (t.pos + 1 * q) 1 ∉ used := ⟨j, hnot⟩
  have hmin : Nat.find hx ≤ j := Nat.find_min' hx hnot
  refine ⟨counting.window t.seed (t.pos + 1 * Nat.find hx) 1, t.skip (1 * (Nat.find hx + 1)), ?_, ?_⟩
  · unfold drawFresh
    rw [dite_eq_left hx]
  · simp only [Stream.skip]
    omega

/-- `unbounded_before` with the counting generator and one-byte IDs: under
the old rule no engine with a live row bounds `avoid` below 256. -/
theorem unbounded_before_counting {E : Engine}
    (avoid issued : E.State → E.Key → List Bytes) (f : E.State → E.Key → Option (Bytes × E.State))
    (C : Nat) (hC : C < 256)
    (hissue : RealizesRow E f (fun _ e k => EntropySpec.issueConnectionId counting (avoid e k) 1))
    (hown : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → issued e k ⊆ avoid e k)
    (hgrows : Grows E issued f)
    (hbound : ∀ seed e k, E.Reachable seed e → (E.row e k).isSome → (avoid e k).length ≤ C)
    {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hroom : s.pos + (C + 1) * 256 ≤ keystreamLength) : False :=
  unbounded_before avoid issued f 1 C 256 hissue hown hgrows hbound hr hs (counting_space C hC s) hroom

/-- The fixed spec refuses the run `unbounded_before` builds: once `avoid` is
at the engine's limit, no connection ID is issued. -/
theorem refused_at_capacity {G : Generator} {E : Engine} {i : QuicEndpointImplementation E}
    (h : QuicEndpointObligations G E i) {seed : Seed} {e : E.State} {k : E.Key} {s : Stream}
    (hr : E.Reachable seed e) (hs : E.row e k = some s)
    (hfull : i.cidCapacity ≤ (i.avoid e k).length) : i.issueConnectionId e k = none := by
  have h0 := h.issueConnectionId seed e k s hr hs
  have hnone : issueConnectionIdWithin G i.cidCapacity (i.avoid e k) i.cidLength s = none := by
    unfold issueConnectionIdWithin
    rw [ite_eq_right (by omega)]
  dsimp only at h0
  rw [hnone] at h0
  exact h0

/-- Both token designs deliver a reset on a reachable run, for a concrete
eight-byte ID. The random design first draws and records the token. -/
theorem run_reset_delivery (src : ResetTokenSource) :
    ∃ before after cid t,
      (engine counting .simple src).Reachable Examples.zeroSeed before ∧
      (quic counting .simple src).statelessReset before cid = some (t, after) ∧
      (engine counting .simple src).Reachable Examples.zeroSeed after ∧
      cid.length = 8 ∧ cid ∈ (quic counting .simple src).revealed after := by
  let cid := counting.window Examples.zeroSeed 0 cidLength
  have hlen : cid.length = cidLength := Generator.length_window _ _ _ _
  have hr := (run_open counting .simple src Examples.zeroSeed (by decide)).2
  cases src with
  | keyed =>
    have hs := run_statelessReset counting .simple Examples.zeroSeed cid hlen
    refine ⟨_, _, cid, _, hr, hs, .next hr (Next.statelessReset cid _ hs), hlen, ?_⟩
    simp [quic]
  | random =>
    obtain ⟨before, after, hd, hs, hm⟩ :=
      run_statelessReset_random counting .simple Examples.zeroSeed cid hlen
    have hb : (engine counting .simple .random).Reachable Examples.zeroSeed before :=
      .next hr (Next.draw (.resetToken cid) 0 _ hd)
    exact ⟨before, after, cid, _, hb, hs, .next hb (Next.statelessReset cid _ hs), hlen, hm⟩

/-- Replace only the sent bytes, preserving the successful operation's
successor state. This is the old contract's output-substitution hole. -/
noncomputable def replaceResetOutput {E : Engine} (i : QuicEndpointImplementation E)
    (bad : Bytes) : QuicEndpointImplementation E :=
  { i with statelessReset := fun e cid => (i.statelessReset e cid).map fun p => (bad, p.2) }

/-- The former field, retained verbatim to exhibit its counterexample. -/
def OldResetObligation (G : Generator) (E : Engine) (i : QuicEndpointImplementation E) : Prop :=
  ∀ seed e cid t e', E.Reachable seed e → i.statelessReset e cid = some (t, e') →
    E.Next e e' ∧ cid ∈ i.revealed e' ∧
      (i.resetTokens = .keyed → ∃ q, E.window e (.secret .resetKey) = some q ∧
        t = (prf G (keyAt G seed q) cid).bytes.take 16)

/-- Every replacement, including empty or wrong sixteen-byte output,
satisfies the former random-mode reset field on all reachable inputs. -/
theorem old_random_reset_accepts_any_output (bad : Bytes) :
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) bad) := by
  intro seed e cid t e' hr hs
  obtain ⟨⟨original, after⟩, hd, heq⟩ := Option.map_eq_some_iff.1 hs
  cases heq
  have h := (quic_obligations counting .simple .random (by decide)).statelessReset_spec
    seed e cid original after hr hd
  exact ⟨h.1, h.2.1, fun hkey => by cases hkey⟩

/-- On the concrete random-token run, replacing the sent token by any
different bytes fails the fixed spec, even if the length remains sixteen. -/
theorem random_reset_rejects_substitution (bad : Bytes)
    (hne : bad ≠ (List.range 16).map byte) :
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) bad) := by
  intro obligations
  let cid := counting.window Examples.zeroSeed 0 cidLength
  have hlen : cid.length = cidLength := Generator.length_window _ _ _ _
  obtain ⟨before, after, hd, hs, -⟩ :=
    run_statelessReset_random counting .simple Examples.zeroSeed cid hlen
  let t := (fill counting (row0 counting .simple Examples.zeroSeed).stream 16).1
  have ht : t = (List.range 16).map byte := by
    simp [t, fill, row0, Stream.new, counting_window]
  have hr := (run_open counting .simple .random Examples.zeroSeed (by decide)).2
  have hb : (engine counting .simple .random).Reachable Examples.zeroSeed before :=
    .next hr (Next.draw (.resetToken cid) 0 _ hd)
  have hbad : (replaceResetOutput (quic counting .simple .random) bad).statelessReset
      before cid = some (bad, after) := by
    change ((quic counting .simple .random).statelessReset before cid).map _ = _
    rw [hs]; rfl
  have supplied := (obligations.statelessReset_spec _ _ _ _ _ hb hbad).2.2.2.1 rfl
  obtain ⟨k, r, hk, hm⟩ := supplied.1
  dsimp only [replaceResetOutput, quic] at hk hm hd
  obtain ⟨r0, s', hrow, -, -, he⟩ := rowStep_some hd
  rw [opened_row] at hrow
  cases hrow
  simp only [he, afterDraw, Function.update_apply] at hk
  split_ifs at hk with hzero
  · cases hk
    have heq : bad = t := by simpa [Call.spec, hlen, row0, t] using hm
    exact hne (heq.trans ht)
  · simp [opened, hzero] at hk

/-- Both bad outputs passed the old field; both are rejected now. The
second has the correct length, so identity is checked independently. -/
theorem random_reset_bad_outputs :
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) []) ∧
    OldResetObligation counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) (List.replicate 16 (byte 0))) ∧
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) []) ∧
    ¬ QuicEndpointObligations counting (engine counting .simple .random)
      (replaceResetOutput (quic counting .simple .random) (List.replicate 16 (byte 0))) := by
  exact ⟨old_random_reset_accepts_any_output _, old_random_reset_accepts_any_output _,
    random_reset_rejects_substitution _ (by decide), random_reset_rejects_substitution _ (by decide)⟩

#print axioms token_capacity
#print axioms token_storage_bounded
#print axioms reset_refused_at_capacity
#print axioms tokens_supplied
#print axioms old_random_reset_accepts_any_output
#print axioms random_reset_rejects_substitution
#print axioms random_reset_bad_outputs
#print axioms unbounded_before
#print axioms counting_space
#print axioms unbounded_before_counting
#print axioms refused_at_capacity
#print axioms record_capacity
#print axioms close_removes_row
#print axioms run_close
#print axioms run_reset_delivery
#print axioms run_statelessReset_random
#print axioms run_resolver_simple
#print axioms satisfiable
#print axioms ports_satisfiable
#print axioms table_fits
#print axioms run_stream
#print axioms run_iss
#print axioms run_open
#print axioms run_draws
#print axioms run_statelessReset
#print axioms run_select_hashed
#print axioms run_select_randomIncrements
#print axioms run_resolver
#print axioms run_two_cids

end EntropySpec.Satisfiable
