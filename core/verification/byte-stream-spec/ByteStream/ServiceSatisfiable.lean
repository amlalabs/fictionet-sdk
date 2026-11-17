module

public import ByteStream.ServiceProgress

@[expose] public section

/-!
# A plain provider meets the byte-stream service laws

`Provider` is a byte-stream provider written the way the code is: finite
live state and no history. It keeps the unsent bytes as one queue and each
unsent write by the bytes left until its end, the received bytes not yet
handed up as another queue, its grants, receive leases and release notices
as tables, and a counter for new lease ids. It decides like code: it grants
the smaller of the demand and the free storage, hands up every buffered byte
in one span, sends as much as the transport has room for, and offers events
in a fixed order (failure, release notices, grants, data, end, write
finished, closed).

`Provider.obligations` proves `Service.Obligations` for it, with the spec's
definitions unchanged, for every configuration and every input. The proof
relates each provider to the spec state its trace reaches (`Sim`): the
queues are the undelivered suffixes of the two histories, each write's
remaining count plus the delivered length is its end offset, and every live
lease id is below the counter.

The runs in `Runs` drive the provider through its operations from `create`
and replay each trace through the spec: bytes written, sent in two pieces
and released; FIN sent and `writeFinished`; bytes received, handed up and
ended cleanly; storage refusing what does not fit; invalid commands; a
transport failure that keeps the delivered prefix and abandons the rest; a
truncated end; an abort.

The model imports no translation.
-/

namespace ByteStream.Service.Satisfiable

open ByteStream.Service

/-- Split writes kept by the bytes left until their end, once `n` more bytes
went out: those still unsent, with `n` fewer left, and the ids of those now
sent. -/
def relSettle (n : Nat) : List (Nat × Nat) → List (Nat × Nat) × List Nat
  | [] => ([], [])
  | (k, r) :: rest =>
    if r ≤ n then ((relSettle n rest).1, k :: (relSettle n rest).2)
    else ((k, r - n) :: (relSettle n rest).1, (relSettle n rest).2)

/-- The provider's live state. -/
structure Provider where
  cfg : Config
  /-- Accepted bytes not yet sent. -/
  unsent : Bytes
  /-- Unsent writes: lease id and the unsent bytes up to its end. -/
  writes : List (Nat × Nat)
  demand : Option Nat
  grants : List (Nat × Nat)
  released : List Nat
  sealed : Bool
  finSent : Bool
  finReported : Bool
  sendDropped : Bool
  /-- Received bytes not yet handed up. -/
  held : Bytes
  leases : List (Nat × Nat)
  peerEnd : Option ReceiveEnd
  endReported : Bool
  recvClean : Bool
  recvDropped : Bool
  closing : Bool
  aborted : Bool
  failure : Option Failure
  failureReported : Bool
  closed : Bool
  /-- The next lease id. -/
  nextId : Nat
deriving DecidableEq, Repr

namespace Provider

def create (cfg : Config) : Provider :=
  ⟨cfg, [], [], none, [], [], false, false, false, false, [], [], none, false, false, false,
    false, false, none, false, false, 0⟩

def storage (p : Provider) : Nat :=
  p.unsent.length + sizes p.grants + p.held.length + sizes p.leases

def shut (p : Provider) : Bool := p.sealed || p.aborted || p.failure.isSome || p.closed

def recvOpen (p : Provider) : Bool :=
  p.peerEnd.isNone && !p.recvDropped && !p.aborted && p.failure.isNone && !p.closed

def txUsed (p : Provider) : Nat := p.grants.length + p.writes.length + p.released.length

def lease (p : Provider) (k : Nat) : Lease := ⟨p.cfg.incarnation, k⟩

/-- Seal and cancel the demand. -/
def sealSend (p : Provider) : Provider := { p with sealed := true, demand := none }

/-- Abort or failure: drop what is not delivered unless that direction
ended cleanly, release every unsent write, cancel the demand. -/
def drop (p : Provider) : Provider :=
  { p with
    unsent := if p.finSent then p.unsent else []
    sendDropped := p.sendDropped || !p.finSent
    demand := none
    writes := []
    released := p.released ++ p.writes.map Prod.fst
    held := if p.recvClean then p.held else []
    recvDropped := p.recvDropped || !p.recvClean }

def submit (p : Provider) : Command → Outcome × Provider
  | .requestWrite m =>
    if p.shut then (.closed, p)
    else if p.demand.isSome ∨ m = 0 then (if m = 0 then .invalid else .busy, p)
    else (.accepted, { p with demand := some m })
  | .write span g =>
    if g.incarnation ≠ p.cfg.incarnation then (.invalid, p) else
    match extract g.id p.grants with
    | none => (.invalid, p)
    | some (cap, rest) =>
      if span = [] ∨ cap < span.length then (.invalid, p)
      else if p.shut then (.closed, { p with grants := rest })
      else (.accepted, { p with
        grants := rest
        unsent := p.unsent ++ span
        writes := p.writes ++ [(g.id, p.unsent.length + span.length)] })
  | .returnWrite g =>
    if g.incarnation ≠ p.cfg.incarnation then (.invalid, p) else
    match extract g.id p.grants with
    | none => (.invalid, p)
    | some (_, rest) => (.accepted, { p with grants := rest })
  | .releaseRx l =>
    if l.incarnation ≠ p.cfg.incarnation then (.invalid, p) else
    match extract l.id p.leases with
    | none => (.invalid, p)
    | some (_, rest) => (.accepted, { p with leases := rest })
  | .finishWrite =>
    if p.aborted ∨ p.failure.isSome ∨ p.closed then (.closed, p) else (.accepted, p.sealSend)
  | .close =>
    if p.closed then (.closed, p)
    else (.accepted, { (if p.aborted ∨ p.failure.isSome then p else p.sealSend) with closing := true })
  | .abort =>
    if p.closed then (.closed, p) else (.accepted, { p.drop with aborted := true })

def tryFailed (p : Provider) : Option (Event × Provider) :=
  match p.failure with
  | some f => if p.failureReported then none else some (.failed f, { p with failureReported := true })
  | none => none

def tryReleased (p : Provider) : Option (Event × Provider) :=
  match p.released with
  | k :: rest => some (.writeReleased (p.lease k), { p with released := rest })
  | [] => none

def tryGrant (p : Provider) : Option (Event × Provider) :=
  match p.demand with
  | some m =>
    if p.shut = false ∧ 0 < m ∧ p.storage < p.cfg.budget ∧ p.txUsed < p.cfg.txSlots then
      some (.writeGrant (p.lease p.nextId) (min m (p.cfg.budget - p.storage)),
        { p with
          demand := none
          grants := p.grants ++ [(p.nextId, min m (p.cfg.budget - p.storage))]
          nextId := p.nextId + 1 })
    else none
  | none => none

def tryData (p : Provider) : Option (Event × Provider) :=
  if p.recvDropped = false ∧ p.held ≠ [] ∧ p.leases.length < p.cfg.rxSlots then
    some (.data p.held (p.lease p.nextId),
      { p with held := [], leases := p.leases ++ [(p.nextId, p.held.length)], nextId := p.nextId + 1 })
  else none

def tryEnded (p : Provider) : Option (Event × Provider) :=
  match p.peerEnd with
  | some e =>
    if p.endReported = false ∧ p.recvDropped = false ∧ p.held = [] then
      some (.ended e, match e with
        | .normal => { p with endReported := true, recvClean := true }
        | .truncated => { p with endReported := true, recvDropped := true })
    else none
  | none => none

def tryFinished (p : Provider) : Option (Event × Provider) :=
  if p.finSent = true ∧ p.finReported = false then
    some (.writeFinished, { p with finReported := true })
  else none

def tryClosed (p : Provider) : Option (Event × Provider) :=
  if p.closed = false ∧
      (p.aborted = true ∨ (p.failure.isSome ∧ p.failureReported = true) ∨
        (p.closing = true ∧ p.finReported = true)) then
    some (.closed, { p with
      closed := true
      held := if p.recvClean then p.held else []
      recvDropped := p.recvDropped || !p.recvClean })
  else none

def next (p : Provider) : Option Event × Provider :=
  match p.tryFailed <|> p.tryReleased <|> p.tryGrant <|> p.tryData <|> p.tryEnded <|>
      p.tryFinished <|> p.tryClosed with
  | some (e, p') => (some e, p')
  | none => (none, p)

def transmit (p : Provider) (room : Nat) : Option Wire × Provider :=
  if p.sendDropped = false ∧ p.unsent ≠ [] ∧ 0 < room then
    (some (.bytes (p.unsent.take room)), { p with
      unsent := p.unsent.drop room
      writes := (relSettle (p.unsent.take room).length p.writes).1
      released := p.released ++ (relSettle (p.unsent.take room).length p.writes).2 })
  else if p.sendDropped = false ∧ p.finSent = false ∧ p.sealed = true ∧ p.unsent = [] then
    (some .fin, { p with finSent := true })
  else (none, p)

def receive (p : Provider) : Arrival → Bool × Provider
  | .bytes b =>
    if p.recvOpen = true ∧ p.storage + b.length ≤ p.cfg.budget then (true, { p with held := p.held ++ b })
    else (false, p)
  | .peerEnd e => (true, if p.recvOpen then { p with peerEnd := some e } else p)
  | .fail f =>
    (true, if p.failure.isSome ∨ p.aborted ∨ p.closed then p else { p.drop with failure := some f })

def retire (p : Provider) : Option Provider :=
  if p.closed = true ∧ p.grants = [] ∧ p.writes = [] ∧ p.released = [] ∧ p.leases = [] then none
  else some p

end Provider

/-- The provider as an implementation of the service. -/
def impl : Implementation where
  Machine := Provider
  create cfg := some (Provider.create cfg)
  submit p c := some (p.submit c)
  next p := some p.next
  transmit p room := some (p.transmit room)
  receive p a := some (p.receive a)
  retire := Provider.retire

/-! ## The provider and the spec state -/

/-- The provider `p` keeps the live part of spec state `g`. -/
structure Sim (cfg : Config) (p : Provider) (g : State) : Prop where
  cfg : p.cfg = cfg
  unsent : p.unsent =
    if g.send.hist.failed then [] else g.send.hist.accepted.drop g.send.hist.delivered.length
  writes : g.send.writes = p.writes.map fun w => (w.1, w.2 + g.send.hist.delivered.length)
  demand : p.demand = g.send.demand
  grants : p.grants = g.send.grants
  released : p.released = g.send.released
  sealed : p.sealed = g.send.hist.finishAt.isSome
  finSent : p.finSent = g.send.hist.cleanEnd
  finReported : p.finReported = g.send.reported
  sendDropped : p.sendDropped = g.send.hist.failed
  held : p.held =
    if g.recv.hist.failed then [] else g.recv.hist.accepted.drop g.recv.hist.delivered.length
  leases : p.leases = g.recv.leases
  peerEnd : p.peerEnd = g.recv.peerEnd
  endReported : p.endReported = g.recv.reported
  recvClean : p.recvClean = g.recv.hist.cleanEnd
  recvDropped : p.recvDropped = g.recv.hist.failed
  closing : p.closing = g.closing
  aborted : p.aborted = g.aborted
  failure : p.failure = g.failure
  failureReported : p.failureReported = g.failureReported
  closed : p.closed = g.closed
  /-- Every live lease id is below the counter. -/
  fresh : ∀ k ∈ g.liveIds, k < p.nextId

theorem Sim.shut {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) : p.shut = g.shut := by
  simp [Provider.shut, State.shut, hs.sealed, hs.aborted, hs.failure, hs.closed]

theorem Sim.recvOpen {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) :
    p.recvOpen = g.recvOpen := by
  simp [Provider.recvOpen, State.recvOpen, hs.peerEnd, hs.recvDropped, hs.aborted, hs.failure,
    hs.closed]

theorem Sim.storage {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) :
    p.storage = g.retained + g.promised := by
  simp only [Provider.storage, State.retained, State.promised, DirectionHistory.held, hs.unsent,
    hs.held, hs.grants, hs.leases]
  split <;> split <;> simp <;> omega

theorem Sim.txUsed {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) :
    p.txUsed = g.txUsed := by
  simp [Provider.txUsed, State.txUsed, hs.grants, hs.writes, hs.released]

theorem extract_mem {id : Nat} : ∀ {l : List (Nat × Nat)} {v rest},
    extract id l = some (v, rest) → (id, v) ∈ l ∧ ∀ x ∈ rest, x ∈ l
  | [], _, _, h => by simp [extract] at h
  | (k, w) :: l, v, rest, h => by
    unfold extract at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rename_i hk
      subst hk
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨v', r'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have := extract_mem h1
      refine ⟨List.mem_cons_of_mem _ this.1, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (this.2 x hx)

theorem settle_map (d n : Nat) : ∀ ws : List (Nat × Nat),
    settle (d + n) (ws.map fun w => (w.1, w.2 + d)) =
      ((relSettle n ws).1.map fun w => (w.1, w.2 + (d + n)), (relSettle n ws).2)
  | [] => by simp [settle, relSettle]
  | (k, r) :: ws => by
    have ih := settle_map d n ws
    simp only [List.map_cons]
    unfold settle relSettle
    by_cases hr : r ≤ n
    · have : r + d ≤ d + n := by omega
      simp [hr, this, ih]
    · have : ¬ r + d ≤ d + n := by omega
      simp only [this, hr, ↓reduceIte, ih, List.map_cons]
      rw [show r - n + (d + n) = r + d by omega]

theorem settle_mem1 (d : Nat) : ∀ {ws : List (Nat × Nat)} {x}, x ∈ (settle d ws).1 → x ∈ ws
  | [], _, h => by simp [settle] at h
  | (k, e) :: ws, x, h => by
    unfold settle at h
    split at h
    · exact List.mem_cons_of_mem _ (settle_mem1 d h)
    · simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (settle_mem1 d h)

theorem settle_mem2 (d : Nat) : ∀ {ws : List (Nat × Nat)} {k}, k ∈ (settle d ws).2 → k ∈ ws.map Prod.fst
  | [], _, h => by simp [settle] at h
  | (k', e) :: ws, k, h => by
    unfold settle at h
    split at h
    · simp only [List.mem_cons, List.map_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (settle_mem2 d h)
    · simp only [List.map_cons, List.mem_cons]
      exact Or.inr (settle_mem2 d h)

theorem drop_append_le {a b : Bytes} {n : Nat} (h : n ≤ a.length) :
    (a ++ b).drop n = a.drop n ++ b := List.drop_append_of_le_length h

theorem Sim.create (cfg : Config) : Sim cfg (Provider.create cfg) State.initial := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, ?_⟩
  simp [State.liveIds, State.initial]

theorem ifp {c : Prop} [Decidable c] {α : Type} {t e : α} (h : c) : (if c then t else e) = t := by
  simp [h]

theorem ifn {c : Prop} [Decidable c] {α : Type} {t e : α} (h : ¬c) : (if c then t else e) = e := by
  simp [h]

/-- Close `(if c then some x else none) = some ?z`, given a proof of `c`. -/
theorem ite_some_of {c : Prop} [Decidable c] {α : Type} {x : α} (h : c) :
    (if c then some x else none) = some x := by simp [h]

theorem ite_fst_true {c : Prop} [Decidable c] {α : Type} {x y : α} (h : c) :
    (if c then (true, x) else (false, y)).1 = true := by simp [h]

macro "take_if " t:term : tactic => `(tactic| (apply ite_some_of; exact $t))

@[simp] theorem abandon_accepted (d : DirectionHistory) : d.abandon.accepted = d.accepted := by
  unfold DirectionHistory.abandon; split <;> rfl

@[simp] theorem abandon_delivered (d : DirectionHistory) : d.abandon.delivered = d.delivered := by
  unfold DirectionHistory.abandon; split <;> rfl

@[simp] theorem abandon_finishAt (d : DirectionHistory) : d.abandon.finishAt = d.finishAt := by
  unfold DirectionHistory.abandon; split <;> rfl

@[simp] theorem abandon_cleanEnd (d : DirectionHistory) : d.abandon.cleanEnd = d.cleanEnd := by
  unfold DirectionHistory.abandon; split <;> rfl

@[simp] theorem abandon_failed (d : DirectionHistory) : d.abandon.failed = (d.failed || !d.cleanEnd) := by
  unfold DirectionHistory.abandon; split <;> simp_all

/-- `p.drop` keeps the live part of `g.drop`. -/
theorem Sim.drop {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) :
    Sim cfg p.drop g.drop := by
  refine { hs with unsent := ?_, writes := ?_, demand := rfl, released := ?_, sealed := ?_, finSent := ?_, sendDropped := ?_, held := ?_, recvClean := ?_, recvDropped := ?_, fresh := ?_ }
  · simp only [Provider.drop, State.drop, abandon_failed, abandon_accepted, abandon_delivered,
      hs.finSent, hs.unsent]
    cases g.send.hist.cleanEnd <;> cases g.send.hist.failed <;> simp
  · simp [Provider.drop, State.drop]
  · simp [Provider.drop, State.drop, hs.released, hs.writes, Function.comp_def]
  · simp [Provider.drop, State.drop, hs.sealed]
  · simp [Provider.drop, State.drop, hs.finSent]
  · simp [Provider.drop, State.drop, hs.sendDropped, hs.finSent]
  · simp only [Provider.drop, State.drop, abandon_failed, abandon_accepted, abandon_delivered,
      hs.recvClean, hs.held]
    cases g.recv.hist.cleanEnd <;> cases g.recv.hist.failed <;> simp
  · simp [Provider.drop, State.drop, hs.recvClean]
  · simp [Provider.drop, State.drop, hs.recvDropped, hs.recvClean]
  · intro k hk
    apply hs.fresh
    simp only [State.liveIds, State.drop, List.map_nil, List.append_nil, List.mem_append,
      List.mem_map] at hk ⊢
    grind

/-! ## Each operation matches a legal spec step -/

/-- A new state whose live lease ids all were live before keeps them below the counter. -/
theorem fresh_sub {g g' : State} {n : Nat} (h : ∀ k ∈ g.liveIds, k < n)
    (sub : ∀ k ∈ g'.liveIds, k ∈ g.liveIds) : ∀ k ∈ g'.liveIds, k < n :=
  fun k hk => h k (sub k hk)

/-- A new state whose live lease ids were live before or are the counter
keeps them below the next counter. -/
theorem fresh_new {g g' : State} {n : Nat} (h : ∀ k ∈ g.liveIds, k < n)
    (sub : ∀ k ∈ g'.liveIds, k ∈ g.liveIds ∨ k = n) : ∀ k ∈ g'.liveIds, k < n + 1 := by
  intro k hk
  rcases sub k hk with h' | h'
  · have := h k h'; omega
  · omega

theorem sim_submit {cfg : Config} {p : Provider} {g : State} (inv : Inv cfg g) (hs : Sim cfg p g)
    (c : Command) : (p.submit c).1 = (g.submit cfg c).1 ∧ Sim cfg (p.submit c).2 (g.submit cfg c).2 := by
  have einc : p.cfg.incarnation = cfg.incarnation := by rw [hs.cfg]
  cases c with
  | requestWrite m =>
    simp only [Provider.submit, State.submit]
    rw [hs.shut, hs.demand]
    by_cases h1 : g.shut = true
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    · simp only [ifn h1]
      by_cases h2 : g.send.demand.isSome = true ∨ m = 0
      · simp only [ifp h2]; exact ⟨by trivial, hs⟩
      · simp only [ifn h2]
        exact ⟨by trivial, { hs with demand := rfl }⟩
  | write span l =>
    simp only [Provider.submit, State.submit]
    rw [einc, hs.grants, hs.shut]
    by_cases h1 : l.incarnation ≠ cfg.incarnation
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    simp only [ifn h1]
    cases hx : extract l.id g.send.grants with
    | none => exact ⟨by trivial, hs⟩
    | some r =>
      obtain ⟨cap, rest⟩ := r
      obtain ⟨hmem, hrest⟩ := extract_mem hx
      simp only
      by_cases h2 : span = [] ∨ cap < span.length
      · simp only [ifp h2]; exact ⟨by trivial, hs⟩
      simp only [ifn h2]
      by_cases h3 : g.shut = true
      · simp only [ifp h3]
        refine ⟨by trivial, { hs with grants := rfl, fresh := fresh_sub hs.fresh ?_ }⟩
        intro k hk
        simp only [State.liveIds, List.mem_append, List.mem_map] at hk ⊢
        grind
      · simp only [ifn h3]
        obtain ⟨hfin, hclean, hfail⟩ := inv.open_send (by simpa using h3)
        have hp := inv.send.1.length_le
        refine ⟨by trivial, { hs with grants := rfl, unsent := ?_, writes := ?_, fresh := fresh_sub hs.fresh ?_ }⟩
        · rw [hs.unsent]; simp only [hfail, Bool.false_eq_true, ↓reduceIte]
          exact (drop_append_le hp).symm
        · rw [hs.writes, hs.unsent]
          simp only [hfail, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons,
            List.map_nil, List.length_drop]
          rw [show g.send.hist.accepted.length - g.send.hist.delivered.length + span.length +
            g.send.hist.delivered.length = g.send.hist.accepted.length + span.length by omega]
        · intro k hk
          simp only [State.liveIds, List.mem_append, List.mem_map, List.mem_cons,
            List.not_mem_nil] at hk ⊢
          grind
  | returnWrite l =>
    simp only [Provider.submit, State.submit]
    rw [einc, hs.grants]
    by_cases h1 : l.incarnation ≠ cfg.incarnation
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    simp only [ifn h1]
    cases hx : extract l.id g.send.grants with
    | none => exact ⟨by trivial, hs⟩
    | some r =>
      obtain ⟨cap, rest⟩ := r
      obtain ⟨-, hrest⟩ := extract_mem hx
      refine ⟨by trivial, { hs with grants := rfl, fresh := fresh_sub hs.fresh ?_ }⟩
      intro k hk
      simp only [State.liveIds, List.mem_append, List.mem_map] at hk ⊢
      grind
  | releaseRx l =>
    simp only [Provider.submit, State.submit]
    rw [einc, hs.leases]
    by_cases h1 : l.incarnation ≠ cfg.incarnation
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    simp only [ifn h1]
    cases hx : extract l.id g.recv.leases with
    | none => exact ⟨by trivial, hs⟩
    | some r =>
      obtain ⟨cap, rest⟩ := r
      obtain ⟨-, hrest⟩ := extract_mem hx
      refine ⟨by trivial, { hs with leases := rfl, fresh := fresh_sub hs.fresh ?_ }⟩
      intro k hk
      simp only [State.liveIds, List.mem_append, List.mem_map] at hk ⊢
      grind
  | finishWrite =>
    simp only [Provider.submit, State.submit]
    rw [hs.aborted, hs.failure, hs.closed]
    by_cases h1 : g.aborted = true ∨ g.failure.isSome = true ∨ g.closed = true
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    · simp only [ifn h1]
      exact ⟨by trivial, { hs with demand := rfl, sealed := by simp [State.seal, Provider.sealSend] }⟩
  | close =>
    simp only [Provider.submit, State.submit]
    rw [hs.aborted, hs.failure, hs.closed]
    by_cases h1 : g.closed = true
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    · simp only [ifn h1]
      by_cases h2 : g.aborted = true ∨ g.failure.isSome = true
      · simp only [ifp h2]
        exact ⟨by trivial, { hs with closing := rfl }⟩
      · simp only [ifn h2]
        exact ⟨by trivial, { hs with demand := rfl, sealed := by simp [State.seal, Provider.sealSend], closing := rfl }⟩
  | abort =>
    simp only [Provider.submit, State.submit]
    rw [hs.closed]
    by_cases h1 : g.closed = true
    · simp only [ifp h1]; exact ⟨by trivial, hs⟩
    · simp only [ifn h1]
      exact ⟨by trivial, { hs.drop with aborted := rfl }⟩

theorem orElse_some {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) :
    a = some x ∨ b = some x := by
  cases a with
  | none => exact Or.inr h
  | some y => exact Or.inl h

theorem isSome_orElse_left {α : Type} {a b : Option α} (h : a.isSome) : (a <|> b).isSome := by
  cases a with
  | none => simp at h
  | some y => rfl

theorem isSome_orElse_right {α : Type} {a b : Option α} (h : b.isSome) : (a <|> b).isSome := by
  cases a with
  | none => exact h
  | some y => rfl

/-- The received bytes still held are the undelivered suffix: empty once
the direction is abandoned. -/
theorem held_eq_nil_iff {cfg : Config} {p : Provider} {g : State} (inv : Inv cfg g) (hs : Sim cfg p g)
    (hf : g.recv.hist.failed = false) :
    p.held = [] ↔ g.recv.hist.delivered.length = g.recv.hist.accepted.length := by
  have hp := inv.recv.1.length_le
  rw [hs.held]; simp only [hf, Bool.false_eq_true, ↓reduceIte, List.drop_eq_nil_iff]
  omega

theorem sim_tryFailed {cfg : Config} {p p' : Provider} {g : State} {e : Event} (hs : Sim cfg p g)
    (h : p.tryFailed = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryFailed at h
  cases hf : p.failure with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    by_cases hr : p.failureReported = true
    · simp [hr] at h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      apply Exists.intro; refine ⟨?_, ?_⟩
      · simp only [State.pull]
        take_if ⟨by rw [← hs.failure, hf], by rw [← hs.failureReported]; simpa using hr⟩
      · exact { hs with failureReported := rfl, failure := by rw [← hs.failure, hf] }

theorem sim_tryReleased {cfg : Config} {p p' : Provider} {g : State} {e : Event} (hs : Sim cfg p g)
    (h : p.tryReleased = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryReleased at h
  cases hr : p.released with
  | nil => simp [hr] at h
  | cons k rest =>
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk : k ∈ g.send.released := by rw [← hs.released, hr]; exact List.mem_cons_self
    apply Exists.intro; refine ⟨?_, ?_⟩
    · simp only [State.pull, Provider.lease]
      take_if ⟨by rw [hs.cfg], hk⟩
    refine { hs with released := ?_, fresh := fresh_sub hs.fresh ?_ }
    · simp [← hs.released, hr]
    · intro j hj
      simp only [State.liveIds, List.mem_append, List.mem_map] at hj ⊢
      grind [List.mem_of_mem_erase]

theorem sim_tryGrant {cfg : Config} {p p' : Provider} {g : State} {e : Event} (hs : Sim cfg p g)
    (h : p.tryGrant = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryGrant at h
  cases hd : p.demand with
  | none => simp [hd] at h
  | some m =>
    simp only [hd] at h
    by_cases hc : p.shut = false ∧ 0 < m ∧ p.storage < p.cfg.budget ∧ p.txUsed < p.cfg.txSlots
    · rw [ifp hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hsh, hm, hst, htx⟩ := hc
      have hst' := hs.storage
      have htx' := hs.txUsed
      rw [hs.cfg] at hst htx
      apply Exists.intro; refine ⟨?_, ?_⟩
      · simp only [State.pull, Provider.lease]
        rw [← hs.demand, hd]
        simp only
        take_if ⟨by rw [hs.cfg], fun hk => Nat.lt_irrefl _ (hs.fresh _ hk), by rw [← hs.shut, hsh],
          by rw [hs.cfg]; omega, Nat.min_le_left _ _, by rw [hs.cfg]; omega,
          by rw [← htx']; exact htx⟩
      refine { hs with demand := rfl, grants := ?_, fresh := fresh_new hs.fresh ?_ }
      · simp [hs.grants, hs.cfg]
      · intro k hk
        simp only [State.liveIds, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil] at hk ⊢
        grind
    · rw [ifn hc] at h; cases h

theorem sim_tryData {cfg : Config} {p p' : Provider} {g : State} {e : Event} (inv : Inv cfg g)
    (hs : Sim cfg p g) (h : p.tryData = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryData at h
  by_cases hc : p.recvDropped = false ∧ p.held ≠ [] ∧ p.leases.length < p.cfg.rxSlots
  · rw [ifp hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hd, hne, hrx⟩ := hc
    have hf : g.recv.hist.failed = false := by rw [← hs.recvDropped, hd]
    have hheld : p.held = g.recv.hist.accepted.drop g.recv.hist.delivered.length := by
      rw [hs.held]; simp [hf]
    have hp := inv.recv.1.length_le
    apply Exists.intro; refine ⟨?_, ?_⟩
    · simp only [State.pull, Provider.lease]
      take_if ⟨by rw [hs.cfg], fun hk => Nat.lt_irrefl _ (hs.fresh _ hk), hf, hne,
        by rw [hheld]; simp, by rw [← hs.leases, ← hs.cfg]; exact hrx⟩
    refine { hs with held := ?_, leases := ?_, fresh := fresh_new hs.fresh ?_ }
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_append]
      rw [hheld, List.length_drop, List.drop_eq_nil_of_le]; omega
    · simp [hs.leases]
    · intro k hk
      simp only [State.liveIds, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil] at hk ⊢
      grind
  · rw [ifn hc] at h; cases h

theorem sim_tryEnded {cfg : Config} {p p' : Provider} {g : State} {e : Event} (inv : Inv cfg g)
    (hs : Sim cfg p g) (h : p.tryEnded = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryEnded at h
  cases hpe : p.peerEnd with
  | none => simp [hpe] at h
  | some r =>
    simp only [hpe] at h
    by_cases hc : p.endReported = false ∧ p.recvDropped = false ∧ p.held = []
    · rw [ifp hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hr, hd, hh⟩ := hc
      have hf : g.recv.hist.failed = false := by rw [← hs.recvDropped, hd]
      have hlen := (held_eq_nil_iff inv hs hf).mp hh
      apply Exists.intro; refine ⟨?_, ?_⟩
      · simp only [State.pull]
        take_if ⟨by rw [← hs.peerEnd, hpe], by rw [← hs.endReported, hr], hf, hlen⟩
      · cases r with
        | normal => exact { hs with endReported := rfl, recvClean := rfl, peerEnd := by rw [← hs.peerEnd, hpe] }
        | truncated =>
          refine { hs with endReported := rfl, recvDropped := rfl, held := ?_, peerEnd := by rw [← hs.peerEnd, hpe] }
          simpa using hh
    · rw [ifn hc] at h; cases h

theorem sim_tryFinished {cfg : Config} {p p' : Provider} {g : State} {e : Event} (hs : Sim cfg p g)
    (h : p.tryFinished = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryFinished at h
  by_cases hc : p.finSent = true ∧ p.finReported = false
  · rw [ifp hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply Exists.intro; refine ⟨?_, ?_⟩
    · simp only [State.pull]
      take_if ⟨by rw [← hs.finSent, hc.1], by rw [← hs.finReported, hc.2]⟩
    · exact { hs with finReported := rfl }
  · rw [ifn hc] at h; cases h

theorem sim_tryClosed {cfg : Config} {p p' : Provider} {g : State} {e : Event} (hs : Sim cfg p g)
    (h : p.tryClosed = some (e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.tryClosed at h
  by_cases hc : p.closed = false ∧ (p.aborted = true ∨ (p.failure.isSome ∧ p.failureReported = true) ∨
      (p.closing = true ∧ p.finReported = true))
  · rw [ifp hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply Exists.intro; refine ⟨?_, ?_⟩
    · simp only [State.pull]
      take_if (by rw [← hs.closed, ← hs.aborted, ← hs.failure, ← hs.failureReported, ← hs.closing,
        ← hs.finReported]; exact hc)
    refine { hs with closed := rfl, held := ?_, recvClean := ?_, recvDropped := ?_ }
    · simp only [abandon_failed, abandon_accepted, abandon_delivered, hs.recvClean, hs.held]
      cases g.recv.hist.cleanEnd <;> cases g.recv.hist.failed <;> simp
    · simp [hs.recvClean]
    · simp [hs.recvDropped, hs.recvClean]
  · rw [ifn hc] at h; cases h

/-- Every event the provider offers is one the spec allows. -/
theorem sim_next {cfg : Config} {p p' : Provider} {g : State} {e : Event} (inv : Inv cfg g)
    (hs : Sim cfg p g) (h : p.next = (some e, p')) : ∃ g', g.pull cfg e = some g' ∧ Sim cfg p' g' := by
  unfold Provider.next at h
  split at h
  · rename_i e' q hq
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases orElse_some hq with hq | hq
    · exact sim_tryFailed hs hq
    rcases orElse_some hq with hq | hq
    · exact sim_tryReleased hs hq
    rcases orElse_some hq with hq | hq
    · exact sim_tryGrant hs hq
    rcases orElse_some hq with hq | hq
    · exact sim_tryData inv hs hq
    rcases orElse_some hq with hq | hq
    · exact sim_tryEnded inv hs hq
    rcases orElse_some hq with hq | hq
    · exact sim_tryFinished hs hq
    · exact sim_tryClosed hs hq
  · simp at h

theorem next_none {p p' : Provider} (h : p.next = (none, p')) : p' = p := by
  unfold Provider.next at h
  split at h
  · simp at h
  · simp only [Prod.mk.injEq, true_and] at h; exact h.symm

/-- Whenever the spec allows some event, the provider offers one. -/
theorem next_progress {cfg : Config} {p : Provider} {g : State} (inv : Inv cfg g) (hs : Sim cfg p g)
    (h : ∃ e, (g.pull cfg e).isSome) : p.next.1.isSome := by
  obtain ⟨e, he⟩ := h
  have chain : (p.tryFailed <|> p.tryReleased <|> p.tryGrant <|> p.tryData <|> p.tryEnded <|>
      p.tryFinished <|> p.tryClosed).isSome := by
    cases e with
    | failed f =>
      apply isSome_orElse_left
      simp only [State.pull] at he
      by_cases hc : g.failure = some f ∧ g.failureReported = false
      · simp [Provider.tryFailed, hs.failure, hs.failureReported, hc.1, hc.2]
      · rw [ifn hc] at he; simp at he
    | writeReleased l =>
      apply isSome_orElse_right; apply isSome_orElse_left
      simp only [State.pull] at he
      by_cases hc : l.incarnation = cfg.incarnation ∧ l.id ∈ g.send.released
      · cases hr : p.released with
        | nil => rw [hs.released] at hr; rw [hr] at hc; simp at hc
        | cons k rest => simp [Provider.tryReleased, hr]
      · rw [ifn hc] at he; simp at he
    | writeGrant l cap =>
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_left
      simp only [State.pull] at he
      cases hd : g.send.demand with
      | none => rw [hd] at he; simp at he
      | some m =>
        rw [hd] at he
        simp only at he
        by_cases hc : l.incarnation = cfg.incarnation ∧ g.Fresh l.id ∧ g.shut = false ∧ 0 < cap ∧
            cap ≤ m ∧ g.retained + g.promised + cap ≤ cfg.budget ∧ g.txUsed < cfg.txSlots
        · obtain ⟨-, -, hsh, hc0, hcm, hmem, htx⟩ := hc
          have : p.shut = false ∧ 0 < m ∧ p.storage < p.cfg.budget ∧ p.txUsed < p.cfg.txSlots :=
            ⟨by rw [hs.shut, hsh], by omega, by rw [hs.storage, hs.cfg]; omega,
              by rw [hs.txUsed, hs.cfg]; exact htx⟩
          simp only [Provider.tryGrant, hs.demand, hd]
          rw [ifp this]; rfl
        · rw [ifn hc] at he; simp at he
    | data b l =>
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_right
      apply isSome_orElse_left
      simp only [State.pull] at he
      by_cases hc : l.incarnation = cfg.incarnation ∧ g.Fresh l.id ∧ g.recv.hist.failed = false ∧
          b ≠ [] ∧ b.isPrefixOf (g.recv.hist.accepted.drop g.recv.hist.delivered.length) = true ∧
          g.recv.leases.length < cfg.rxSlots
      · obtain ⟨-, -, hf, hb0, hb, hrx⟩ := hc
        have hne : p.held ≠ [] := by
          rw [hs.held]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
          intro h0; rw [h0] at hb
          cases b with
          | nil => exact hb0 rfl
          | cons x xs => simp at hb
        have : p.recvDropped = false ∧ p.held ≠ [] ∧ p.leases.length < p.cfg.rxSlots :=
          ⟨by rw [hs.recvDropped, hf], hne, by rw [hs.leases, hs.cfg]; exact hrx⟩
        simp only [Provider.tryData]
        rw [ifp this]; rfl
      · rw [ifn hc] at he; simp at he
    | ended r =>
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_right
      apply isSome_orElse_right; apply isSome_orElse_left
      simp only [State.pull] at he
      by_cases hc : g.recv.peerEnd = some r ∧ g.recv.reported = false ∧ g.recv.hist.failed = false ∧
          g.recv.hist.delivered.length = g.recv.hist.accepted.length
      · obtain ⟨hpe, hr, hf, hlen⟩ := hc
        have : p.endReported = false ∧ p.recvDropped = false ∧ p.held = [] :=
          ⟨by rw [hs.endReported, hr], by rw [hs.recvDropped, hf], (held_eq_nil_iff inv hs hf).mpr hlen⟩
        simp only [Provider.tryEnded, hs.peerEnd, hpe]
        rw [ifp this]; rfl
      · rw [ifn hc] at he; simp at he
    | writeFinished =>
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_right
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_left
      simp only [State.pull] at he
      by_cases hc : g.send.hist.cleanEnd = true ∧ g.send.reported = false
      · have : p.finSent = true ∧ p.finReported = false :=
          ⟨by rw [hs.finSent, hc.1], by rw [hs.finReported, hc.2]⟩
        simp only [Provider.tryFinished]
        rw [ifp this]; rfl
      · rw [ifn hc] at he; simp at he
    | closed =>
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_right
      apply isSome_orElse_right; apply isSome_orElse_right; apply isSome_orElse_right
      simp only [State.pull] at he
      by_cases hc : g.closed = false ∧ (g.aborted = true ∨ (g.failure.isSome ∧ g.failureReported = true) ∨
          (g.closing = true ∧ g.send.reported = true))
      · have : p.closed = false ∧ (p.aborted = true ∨ (p.failure.isSome ∧ p.failureReported = true) ∨
            (p.closing = true ∧ p.finReported = true)) := by
          rw [hs.closed, hs.aborted, hs.failure, hs.failureReported, hs.closing, hs.finReported]
          exact hc
        simp only [Provider.tryClosed]
        rw [ifp this]; rfl
      · rw [ifn hc] at he; simp at he
  unfold Provider.next
  split
  · rfl
  · rename_i hn; rw [hn] at chain; simp at chain

/-- Every transmission is one the spec allows. -/
theorem sim_transmit {cfg : Config} {p p' : Provider} {g : State} {room : Nat} {w : Option Wire}
    (inv : Inv cfg g) (hs : Sim cfg p g) (h : p.transmit room = (w, p')) :
    match w with
    | some w => ∃ g', g.transmit room w = some g' ∧ Sim cfg p' g'
    | none => p' = p := by
  unfold Provider.transmit at h
  have hp := inv.send.1.length_le
  by_cases c1 : p.sendDropped = false ∧ p.unsent ≠ [] ∧ 0 < room
  · rw [ifp c1] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hd, hne, hroom⟩ := c1
    have hf : g.send.hist.failed = false := by rw [← hs.sendDropped, hd]
    have hu : p.unsent = g.send.hist.accepted.drop g.send.hist.delivered.length := by
      rw [hs.unsent]; simp [hf]
    have hb0 : p.unsent.take room ≠ [] := by
      simp only [ne_eq, List.take_eq_nil_iff, not_or]; exact ⟨by omega, hne⟩
    have hlen : (p.unsent.take room).length = min room (g.send.hist.accepted.length -
        g.send.hist.delivered.length) := by rw [List.length_take, hu, List.length_drop]
    apply Exists.intro; refine ⟨?_, ?_⟩
    · simp only [State.transmit]
      take_if ⟨hf, hb0, by rw [List.length_take]; omega, by rw [← hu]; simp [List.take_prefix]⟩
    refine { hs with unsent := ?_, writes := ?_, released := ?_, fresh := fresh_sub hs.fresh ?_ }
    · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_append, hlen]
      rw [hu, List.drop_drop]
      by_cases hr : room ≤ g.send.hist.accepted.length - g.send.hist.delivered.length
      · rw [Nat.min_eq_left hr]
      · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega),
          List.drop_eq_nil_of_le (by omega)]
    · simp only [hs.writes, List.length_append]
      rw [settle_map]
    · simp only [hs.writes, hs.released]
      rw [settle_map]
    · intro k hk
      simp only [State.liveIds, List.mem_append, List.mem_map] at hk ⊢
      rcases hk with ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | hk | hk) | hk
      · exact Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨x, settle_mem1 _ hx, rfl⟩))
      · exact Or.inl (Or.inr hk)
      · have := settle_mem2 _ hk
        simp only [List.mem_map] at this
        exact Or.inl (Or.inl (Or.inr this))
      · exact Or.inr hk
  · rw [ifn c1] at h
    by_cases c2 : p.sendDropped = false ∧ p.finSent = false ∧ p.sealed = true ∧ p.unsent = []
    · rw [ifp c2] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hd, hfs, hsl, hu⟩ := c2
      have hf : g.send.hist.failed = false := by rw [← hs.sendDropped, hd]
      have hfin : g.send.hist.finishAt = some g.send.hist.delivered.length := by
        have hsome : g.send.hist.finishAt.isSome := by rw [← hs.sealed, hsl]
        obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
        have h1 := inv.send.2.1 n hn
        rw [hs.unsent] at hu; simp only [hf, Bool.false_eq_true, ↓reduceIte, List.drop_eq_nil_iff] at hu
        rw [hn]; congr; omega
      apply Exists.intro; refine ⟨?_, ?_⟩
      · simp only [State.transmit]
        take_if ⟨hf, by rw [← hs.finSent, hfs], hfin⟩
      · exact { hs with finSent := rfl }
    · rw [ifn c2] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- Whenever the transport has room and the spec allows sending, the provider sends. -/
theorem transmit_progress {cfg : Config} {p : Provider} {g : State} {room : Nat} (inv : Inv cfg g)
    (hs : Sim cfg p g) (h : ∃ w, (g.transmit room w).isSome) : (p.transmit room).1.isSome := by
  obtain ⟨w, hw⟩ := h
  have hp := inv.send.1.length_le
  unfold Provider.transmit
  by_cases c1 : p.sendDropped = false ∧ p.unsent ≠ [] ∧ 0 < room
  · rw [ifp c1]; rfl
  rw [ifn c1]
  by_cases c2 : p.sendDropped = false ∧ p.finSent = false ∧ p.sealed = true ∧ p.unsent = []
  · rw [ifp c2]; rfl
  exfalso
  cases w with
  | bytes b =>
    simp only [State.transmit] at hw
    by_cases hc : g.send.hist.failed = false ∧ b ≠ [] ∧ b.length ≤ room ∧
        b.isPrefixOf (g.send.hist.accepted.drop g.send.hist.delivered.length) = true
    · obtain ⟨hf, hb0, hroom, hb⟩ := hc
      apply c1
      refine ⟨by rw [hs.sendDropped, hf], ?_, ?_⟩
      · rw [hs.unsent]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        intro h0; rw [h0] at hb
        cases b with
        | nil => exact hb0 rfl
        | cons x xs => simp at hb
      · cases b with
        | nil => exact absurd rfl hb0
        | cons x xs => simp at hroom; omega
    · rw [ifn hc] at hw; simp at hw
  | fin =>
    simp only [State.transmit] at hw
    by_cases hc : g.send.hist.failed = false ∧ g.send.hist.cleanEnd = false ∧
        g.send.hist.finishAt = some g.send.hist.delivered.length
    · obtain ⟨hf, hcl, hfin⟩ := hc
      apply c2
      have h1 := inv.send.2.1 _ hfin
      refine ⟨by rw [hs.sendDropped, hf], by rw [hs.finSent, hcl], by rw [hs.sealed, hfin]; rfl, ?_⟩
      rw [hs.unsent]; simp only [hf, Bool.false_eq_true, ↓reduceIte, List.drop_eq_nil_iff]; omega
    · rw [ifn hc] at hw; simp at hw

/-- Every take or refusal is one the spec allows. -/
theorem sim_receive {cfg : Config} {p : Provider} {g : State} (inv : Inv cfg g) (hs : Sim cfg p g)
    (a : Arrival) : ∃ g', g.receive cfg a (p.receive a).1 = some g' ∧ Sim cfg (p.receive a).2 g' := by
  cases a with
  | bytes b =>
    simp only [Provider.receive]
    by_cases hc : p.recvOpen = true ∧ p.storage + b.length ≤ p.cfg.budget
    · rw [ifp hc]
      obtain ⟨ho, hst⟩ := hc
      have ho' : g.recvOpen = true := by rw [← hs.recvOpen, ho]
      obtain ⟨-, -, -, hf⟩ := inv.open_recv ho'
      have hp := inv.recv.1.length_le
      apply Exists.intro; refine ⟨?_, ?_⟩
      · simp only [State.receive]
        take_if ⟨ho', by rw [← hs.storage, ← hs.cfg]; exact hst⟩
      refine { hs with held := ?_ }
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [hs.held]; simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact (drop_append_le hp).symm
    · rw [ifn hc]
      exact ⟨g, rfl, hs⟩
  | peerEnd e =>
    simp only [Provider.receive, State.receive]
    rw [← hs.recvOpen]
    by_cases ho : p.recvOpen = true
    · rw [ifp ho, ifp ho]
      exact ⟨_, rfl, { hs with peerEnd := rfl }⟩
    · rw [ifn ho, ifn ho]
      exact ⟨_, rfl, hs⟩
  | fail f =>
    simp only [Provider.receive, State.receive]
    rw [hs.failure, hs.aborted, hs.closed]
    by_cases hc : g.failure.isSome = true ∨ g.aborted = true ∨ g.closed = true
    · rw [ifp hc, ifp hc]
      exact ⟨_, rfl, hs⟩
    · rw [ifn hc, ifn hc]
      exact ⟨_, rfl, { hs.drop with failure := rfl }⟩

/-- The provider takes every arrival the spec lets it take. -/
theorem receive_progress {cfg : Config} {p : Provider} {g : State} (hs : Sim cfg p g) (a : Arrival)
    (h : (g.receive cfg a true).isSome) : (p.receive a).1 = true := by
  cases a with
  | bytes b =>
    simp only [State.receive] at h
    by_cases hc : g.recvOpen = true ∧ g.retained + g.promised + b.length ≤ cfg.budget
    · simp only [Provider.receive]
      apply ite_fst_true; exact ⟨by rw [hs.recvOpen, hc.1], by rw [hs.storage, hs.cfg]; exact hc.2⟩
    · rw [ifn hc] at h; simp at h
  | peerEnd e => rfl
  | fail f => rfl

/-! ## Every run of the provider -/

/-- Every run's trace is legal, and the provider keeps the live part of the
spec state it reaches. -/
theorem run_sim {cfg : Config} {p : impl.Machine} {tr : List Action} (h : impl.Run cfg p tr) :
    ∃ g, replay cfg tr = some g ∧ Inv cfg g ∧ Sim cfg p g := by
  induction h with
  | create hc =>
    obtain rfl : Provider.create cfg = _ := Option.some.inj hc
    exact ⟨_, rfl, Inv.initial cfg, Sim.create cfg⟩
  | @submit s tr c o s' _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    obtain ⟨ho, hsim⟩ := sim_submit inv hs c
    rw [hc] at ho hsim
    have ha : g.apply cfg (.submit c o) = some (g.submit cfg c).2 := by
      simp only [State.apply]; rw [ifp ho.symm]
    exact ⟨_, by rw [replay_append, hg]; exact ha, inv.apply _ ha, hsim⟩
  | @pull s tr e s' _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    obtain ⟨g', hg', hs'⟩ := sim_next inv hs hc
    exact ⟨g', by rw [replay_append, hg]; exact hg', inv.apply (.pull e) hg', hs'⟩
  | idle _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    rw [next_none hc]
    exact ⟨g, hg, inv, hs⟩
  | @transmit s tr room w s' _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    obtain ⟨g', hg', hs'⟩ := sim_transmit inv hs hc
    exact ⟨g', by rw [replay_append, hg]; exact hg', inv.apply (.transmit room w) hg', hs'⟩
  | wait _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    have := sim_transmit inv hs hc
    simp only at this
    rw [this]
    exact ⟨g, hg, inv, hs⟩
  | @receive s tr a t s' _ hc ih =>
    obtain ⟨g, hg, inv, hs⟩ := ih
    simp only [impl, Option.some.injEq] at hc
    obtain ⟨g', hg', hs'⟩ := sim_receive inv hs a
    rw [hc] at hg' hs'
    exact ⟨g', by rw [replay_append, hg]; exact hg', inv.apply (.receive a t) hg', hs'⟩

theorem submit_counter (p : Provider) (c : Command) : (p.submit c).2.nextId = p.nextId := by
  cases c <;> simp only [Provider.submit] <;> (repeat' split) <;> rfl

theorem transmit_counter (p : Provider) (room : Nat) : (p.transmit room).2.nextId = p.nextId := by
  simp only [Provider.transmit]; (repeat' split) <;> rfl

theorem receive_counter (p : Provider) (a : Arrival) : (p.receive a).2.nextId = p.nextId := by
  cases a <;> simp only [Provider.receive] <;> (repeat' split) <;> rfl

def CounterStep (p : Provider) (r : Event × Provider) : Prop :=
  p.nextId ≤ r.2.nextId ∧
    ∀ l ∈ issued [.pull r.1], l.id = p.nextId ∧ p.nextId < r.2.nextId

theorem next_counter {p q : Provider} {e : Event} (h : p.next = (some e, q)) :
    CounterStep p (e, q) := by
  unfold Provider.next at h
  split at h
  · rename_i e' q' hq
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryFailed] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      simp [CounterStep, issued]
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryReleased] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      simp [CounterStep, issued]
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryGrant] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      simp [CounterStep, issued, Provider.lease]
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryData] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      simp [CounterStep, issued, Provider.lease]
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryEnded] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      all_goals rcases hq with ⟨rfl, rfl⟩; simp [CounterStep, issued]
    rcases orElse_some hq with hq | hq
    · simp only [Provider.tryFinished] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      simp [CounterStep, issued]
    · simp only [Provider.tryClosed] at hq
      (repeat' split at hq) <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      all_goals rcases hq with ⟨rfl, rfl⟩; simp [CounterStep, issued]
  · simp at h

/-- Issued identities never recur, even after their leases have ended. -/
theorem run_leases {cfg : Config} {p : impl.Machine} {tr : List Action} (h : impl.Run cfg p tr) :
    (issued tr).Nodup ∧ ∀ l ∈ issued tr, l.id < p.nextId := by
  dsimp only [impl] at h
  induction h with
  | create hc => simp [issued]
  | @submit s tr c o s' _ hc ih =>
    change Provider at s
    change Provider at s'
    have he : s' = (s.submit c).2 := (congrArg Prod.snd (Option.some.inj hc)).symm
    rw [he]
    change (issued (tr ++ [.submit c o])).Nodup ∧ ∀ l ∈ issued (tr ++ [.submit c o]),
      l.id < (s.submit c).2.nextId
    rw [submit_counter]
    simpa only [issued, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] using ih
  | @pull s tr e s' _ hc ih =>
    have hp := next_counter (Option.some.inj hc)
    have small : ∀ l ∈ issued [.pull e], ∀ old ∈ issued tr, old ≠ l := by
      intro l hl old ho heq
      have := ih.2 old ho
      have := (hp.2 l hl).1
      subst heq
      omega
    refine ⟨?_, ?_⟩
    · rw [issued, List.filterMap_append]
      apply List.nodup_append.mpr
      refine ⟨ih.1, ?_, ?_⟩
      · cases e <;> simp
      · intro old ho l hl
        exact small l hl old ho
    · intro l hl
      have hm : l ∈ issued tr ∨ l ∈ issued [.pull e] := by
        simpa [issued, List.filterMap_append] using hl
      rcases hm with hm | hm
      · exact Nat.lt_of_lt_of_le (ih.2 l hm) hp.1
      · rw [(hp.2 l hm).1]; exact (hp.2 l hm).2
  | idle _ hc ih =>
    rw [next_none (Option.some.inj hc)]
    exact ih
  | @transmit s tr room w s' _ hc ih =>
    change Provider at s
    change Provider at s'
    have he : s' = (s.transmit room).2 := (congrArg Prod.snd (Option.some.inj hc)).symm
    rw [he]
    change (issued (tr ++ [.transmit room w])).Nodup ∧ ∀ l ∈ issued (tr ++ [.transmit room w]),
      l.id < (s.transmit room).2.nextId
    rw [transmit_counter]
    simpa only [issued, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] using ih
  | @wait s tr room s' _ hc ih =>
    change Provider at s
    change Provider at s'
    have he : (s.transmit room).2.nextId = s'.nextId :=
      congrArg (fun r => r.2.nextId) (Option.some.inj hc)
    rw [transmit_counter] at he
    simpa [he] using ih
  | @receive s tr a t s' _ hc ih =>
    change Provider at s
    change Provider at s'
    have he : s' = (s.receive a).2 := (congrArg Prod.snd (Option.some.inj hc)).symm
    rw [he]
    change (issued (tr ++ [.receive a t])).Nodup ∧ ∀ l ∈ issued (tr ++ [.receive a t]),
      l.id < (s.receive a).2.nextId
    rw [receive_counter]
    simpa only [issued, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.append_nil] using ih

theorem provider_leases (cfg : Config) (p : impl.Machine) (tr : List Action)
    (h : impl.Run cfg p tr) : (issued tr).Nodup := (run_leases h).1

/-- The provider meets the byte-stream service laws. -/
theorem Provider.obligations : Obligations impl where
  initial := fun cfg => ⟨_, rfl⟩
  total := fun _ _ _ _ =>
    ⟨fun c => ⟨_, rfl⟩, ⟨_, rfl⟩, fun room => ⟨_, rfl⟩, fun a => ⟨_, rfl⟩⟩
  safety := fun cfg s tr hr => by
    obtain ⟨g, hg, -, -⟩ := run_sim hr
    unfold BoundaryLegal; rw [hg]; rfl
  leases := by
    exact provider_leases
  retirement := fun cfg s tr g hr hg => by
    obtain ⟨g0, hg0, _, hs⟩ := run_sim hr
    rw [hg] at hg0
    cases hg0
    simp [impl, Provider.retire, State.Retirable, State.liveIds,
      hs.closed, hs.grants, hs.writes, hs.released, hs.leases]
  progress := fun cfg s tr g hr hg => by
    obtain ⟨g0, hg0, inv, hs⟩ := run_sim hr
    rw [hg] at hg0
    cases hg0
    refine ⟨fun he => ?_, fun room hw => ?_, fun a ha => ?_⟩
    · have := next_progress inv hs he
      cases hn : (s : Provider).next with
      | mk e q =>
        rw [hn] at this
        cases e with
        | none => simp at this
        | some e => exact ⟨e, q, by simp [impl, hn]⟩
    · have := transmit_progress inv hs hw
      cases hn : (s : Provider).transmit room with
      | mk w q =>
        rw [hn] at this
        cases w with
        | none => simp at this
        | some w => exact ⟨w, q, by simp [impl, hn]⟩
    · refine ⟨((s : Provider).receive a).2, ?_⟩
      show some ((s : Provider).receive a) = some (true, ((s : Provider).receive a).2)
      rw [← receive_progress hs a ha]

#print axioms Provider.obligations

/-- The implementation's actual queues, promises and live references obey
the configured bounds, independently of the ghost history's size. -/
theorem Provider.memory {cfg : Config} {p : Provider} {tr : List Action} (hr : impl.Run cfg p tr) :
    p.storage ≤ cfg.budget ∧ p.leases.length ≤ cfg.rxSlots ∧ p.txUsed ≤ cfg.txSlots := by
  obtain ⟨g, _, inv, hs⟩ := run_sim hr
  exact ⟨by rw [hs.storage]; exact inv.memory,
    by rw [hs.leases]; exact inv.rx, by rw [hs.txUsed]; exact inv.tx⟩

#print axioms Provider.memory

/-- Scheduled pulls exhaust enabled work for every reachable provider state. -/
theorem Provider.scheduled {cfg : Config} {p : Provider} {tr : List Action} {g : State}
    (hr : impl.Run cfg p tr) (hg : replay cfg tr = some g) :
    ∃ es q g', impl.Pulls p es q ∧ es.length ≤ g.pending ∧
      impl.Run cfg q (tr ++ es.map Action.pull) ∧
      replay cfg (tr ++ es.map Action.pull) = some g' ∧ ∀ e, g'.pull cfg e = none :=
  Provider.obligations.drain hr hg

#print axioms Provider.scheduled

/-- Transport opportunities advance and exhaust the pending send work. -/
theorem Provider.transported {cfg : Config} {p : Provider} {tr : List Action} {g : State}
    (room : Nat) (hr : impl.Run cfg p tr) (hg : replay cfg tr = some g) :
    ∃ ws q g', impl.Transmits room p ws q ∧ ws.length ≤ g.sendPending ∧
      impl.Run cfg q (tr ++ ws.map (Action.transmit room)) ∧
      replay cfg (tr ++ ws.map (Action.transmit room)) = some g' ∧ ∀ w, g'.transmit room w = none :=
  Provider.obligations.flush room hr hg

#print axioms Provider.transported

/-! ## Runs -/

/-- What the user or the transport does next. -/
inductive Step where
  | cmd (c : Command)
  | pull
  | tx (room : Nat)
  | rx (a : Arrival)

/-- Drive the provider through steps; the provider after, and the boundary
actions in order. -/
def drive : Provider → List Step → Provider × List Action
  | p, [] => (p, [])
  | p, .cmd c :: rest =>
    ((drive (p.submit c).2 rest).1, .submit c (p.submit c).1 :: (drive (p.submit c).2 rest).2)
  | p, .pull :: rest =>
    match p.next with
    | (some e, q) => ((drive q rest).1, .pull e :: (drive q rest).2)
    | (none, q) => drive q rest
  | p, .tx room :: rest =>
    match p.transmit room with
    | (some w, q) => ((drive q rest).1, .transmit room w :: (drive q rest).2)
    | (none, q) => drive q rest
  | p, .rx a :: rest =>
    ((drive (p.receive a).2 rest).1, .receive a (p.receive a).1 :: (drive (p.receive a).2 rest).2)

/-- Every drive is a run of the implementation. -/
theorem drive_run {cfg : Config} : ∀ (steps : List Step) {p : Provider} {tr : List Action},
    impl.Run cfg p tr → impl.Run cfg (drive p steps).1 (tr ++ (drive p steps).2)
  | [], p, tr, h => by simpa [drive] using h
  | .cmd c :: rest, p, tr, h => by
    have h1 : impl.Run cfg (p.submit c).2 (tr ++ [.submit c (p.submit c).1]) := .submit h rfl
    have := drive_run rest h1
    simpa [drive] using this
  | .pull :: rest, p, tr, h => by
    simp only [drive]
    cases hn : p.next with
    | mk e q =>
      cases e with
      | some e =>
        have h1 : impl.Run cfg q (tr ++ [.pull e]) := .pull h (by simp [impl, hn])
        simpa using drive_run rest h1
      | none => exact drive_run rest (.idle h (by simp [impl, hn]))
  | .tx room :: rest, p, tr, h => by
    simp only [drive]
    cases hn : p.transmit room with
    | mk w q =>
      cases w with
      | some w =>
        have h1 : impl.Run cfg q (tr ++ [.transmit room w]) := .transmit h (by simp [impl, hn])
        simpa using drive_run rest h1
      | none => exact drive_run rest (.wait (room := room) h (by simp [impl, hn]))
  | .rx a :: rest, p, tr, h => by
    have h1 : impl.Run cfg (p.receive a).2 (tr ++ [.receive a (p.receive a).1]) := .receive h rfl
    have := drive_run rest h1
    simpa [drive] using this

/-- Driving a new provider is a run from `create`: each trace below is the
trace of a real run, so `Provider.obligations` covers it. -/
theorem drive_create (cfg : Config) (steps : List Step) :
    impl.Run cfg (drive (Provider.create cfg) steps).1 (drive (Provider.create cfg) steps).2 := by
  simpa using drive_run (cfg := cfg) steps (p := Provider.create cfg) (.create rfl)

namespace Runs

/-- Incarnation 7, 16 bytes of storage, two receive handles, two write slots. -/
def cfg : Config := ⟨7, 16, 2, 2⟩

def L (k : Nat) : Lease := ⟨7, k⟩

/-- Both directions, start to clean end. The user asks for room and gets a
10-byte grant, writes 3 bytes, the transport takes them 2 then 1, the write
is released, the user finishes, FIN goes out, `writeFinished`. The peer's
bytes arrive in two pieces and its FIN; the user takes them in one span and
then the clean end; it releases the span and closes. -/
def echo : List Step :=
  [.cmd (.requestWrite 10), .pull, .cmd (.write [1, 2, 3] (L 0)), .tx 2, .tx 8, .pull,
   .cmd .finishWrite, .tx 8, .pull,
   .rx (.bytes [9, 8]), .rx (.bytes [7]), .rx (.peerEnd .normal), .pull, .pull,
   .cmd (.releaseRx (L 1)), .cmd .close, .pull]

theorem echo_trace : (drive (Provider.create cfg) echo).2 =
    [.submit (.requestWrite 10) .accepted, .pull (.writeGrant (L 0) 10),
     .submit (.write [1, 2, 3] (L 0)) .accepted, .transmit 2 (.bytes [1, 2]), .transmit 8 (.bytes [3]),
     .pull (.writeReleased (L 0)), .submit .finishWrite .accepted, .transmit 8 .fin,
     .pull .writeFinished,
     .receive (.bytes [9, 8]) true, .receive (.bytes [7]) true, .receive (.peerEnd .normal) true,
     .pull (.data [9, 8, 7] (L 1)), .pull (.ended .normal),
     .submit (.releaseRx (L 1)) .accepted, .submit .close .accepted, .pull .closed] := by decide

theorem echo_histories : ((replay cfg (drive (Provider.create cfg) echo).2).map fun g => (g.send.hist, g.recv.hist)) =
    some (⟨[1, 2, 3], [1, 2, 3], some 3, true, false⟩, ⟨[9, 8, 7], [9, 8, 7], some 3, true, false⟩) := by
  decide

/-- Storage and slots refuse what does not fit, and invalid commands change
nothing. With 4 bytes of storage, one receive handle and one write slot: 5
arriving bytes are refused and 3 taken; the grant is the 1 byte left; a
second demand while one is pending is busy; the only write slot is in use,
so the next demand gets no grant; a write longer than its grant, a release
with another incarnation's lease and a second release of the same lease are
invalid. -/
def refuse : List Step :=
  [.rx (.bytes [1, 2, 3, 4, 5]), .rx (.bytes [1, 2, 3]), .cmd (.requestWrite 10), .pull,
   .cmd (.requestWrite 5), .cmd (.requestWrite 5), .pull, .pull, .cmd (.write [9, 9] (L 0)),
   .cmd (.releaseRx ⟨8, 1⟩), .cmd (.releaseRx (L 1)), .cmd (.releaseRx (L 1)), .pull]

theorem refuse_trace : (drive (Provider.create ⟨7, 4, 1, 1⟩) refuse).2 =
    [.receive (.bytes [1, 2, 3, 4, 5]) false, .receive (.bytes [1, 2, 3]) true,
     .submit (.requestWrite 10) .accepted, .pull (.writeGrant (L 0) 1),
     .submit (.requestWrite 5) .accepted, .submit (.requestWrite 5) .busy,
     .pull (.data [1, 2, 3] (L 1)), .submit (.write [9, 9] (L 0)) .invalid,
     .submit (.releaseRx ⟨8, 1⟩) .invalid, .submit (.releaseRx (L 1)) .accepted,
     .submit (.releaseRx (L 1)) .invalid] := by decide

theorem refuse_legal : (replay ⟨7, 4, 1, 1⟩ (drive (Provider.create ⟨7, 4, 1, 1⟩) refuse).2).isSome := by decide

/-- A transport failure keeps what was delivered and abandons the rest. Of
4 bytes written, 2 went out; of 3 bytes received, the user took 2. Then the
transport fails: `failed`, the unsent write released, `closed`. A late write
under a grant issued before the failure is answered `closed` and retires the
grant, so returning it afterwards is invalid. Both histories keep their
delivered prefixes and are marked abandoned. -/
def failure : List Step :=
  [.cmd (.requestWrite 8), .pull, .cmd (.write [1, 2, 3, 4] (L 0)), .tx 2,
   .rx (.bytes [5, 6]), .pull, .cmd (.requestWrite 2), .pull, .rx (.bytes [7]), .rx (.fail ⟨1⟩),
   .pull, .pull, .pull, .pull, .cmd (.write [9] (L 2)), .cmd (.returnWrite (L 2)), .tx 8]

theorem failure_trace : (drive (Provider.create cfg) failure).2 =
    [.submit (.requestWrite 8) .accepted, .pull (.writeGrant (L 0) 8),
     .submit (.write [1, 2, 3, 4] (L 0)) .accepted, .transmit 2 (.bytes [1, 2]),
     .receive (.bytes [5, 6]) true, .pull (.data [5, 6] (L 1)),
     .submit (.requestWrite 2) .accepted, .pull (.writeGrant (L 2) 2),
     .receive (.bytes [7]) true, .receive (.fail ⟨1⟩) true,
     .pull (.failed ⟨1⟩), .pull (.writeReleased (L 0)), .pull .closed,
     .submit (.write [9] (L 2)) .closed, .submit (.returnWrite (L 2)) .invalid] := by decide

theorem failure_histories : ((replay cfg (drive (Provider.create cfg) failure).2).map fun g => (g.send.hist, g.recv.hist)) =
    some (⟨[1, 2, 3, 4], [1, 2], none, false, true⟩, ⟨[5, 6, 7], [5, 6], none, false, true⟩) := by
  decide

/-- A failure after a clean end does not revoke it. The peer sends one byte
and FIN; the user takes the byte and the clean end; then the transport fails.
The receiving history keeps its clean end. -/
def lateFailure : List Step :=
  [.rx (.bytes [4]), .rx (.peerEnd .normal), .pull, .pull, .rx (.fail ⟨2⟩), .pull, .pull]

theorem lateFailure_trace : (drive (Provider.create cfg) lateFailure).2 =
    [.receive (.bytes [4]) true, .receive (.peerEnd .normal) true, .pull (.data [4] (L 0)),
     .pull (.ended .normal), .receive (.fail ⟨2⟩) true, .pull (.failed ⟨2⟩), .pull .closed] := by
  decide

theorem lateFailure_history : ((replay cfg (drive (Provider.create cfg) lateFailure).2).map fun g => g.recv.hist) =
    some ⟨[4], [4], some 1, true, false⟩ := by decide

/-- An end without proof of a clean end: the byte before it is still handed
up, a byte after it is refused, and the end is reported truncated. -/
def truncated : List Step :=
  [.rx (.bytes [1]), .rx (.peerEnd .truncated), .rx (.bytes [2]), .pull, .pull, .pull]

theorem truncated_trace : (drive (Provider.create cfg) truncated).2 =
    [.receive (.bytes [1]) true, .receive (.peerEnd .truncated) true, .receive (.bytes [2]) false,
     .pull (.data [1] (L 0)), .pull (.ended .truncated)] := by decide

theorem truncated_history : ((replay cfg (drive (Provider.create cfg) truncated).2).map fun g => g.recv.hist) =
    some ⟨[1], [1], none, false, true⟩ := by decide

/-- An abort drops unsent bytes at once: nothing goes to the transport, the
write is released, `closed` follows, and a second abort is answered `closed`. -/
def abort : List Step :=
  [.cmd (.requestWrite 4), .pull, .cmd (.write [1, 2, 3] (L 0)), .cmd .abort, .tx 8, .pull, .pull,
   .cmd .abort]

theorem abort_trace : (drive (Provider.create cfg) abort).2 =
    [.submit (.requestWrite 4) .accepted, .pull (.writeGrant (L 0) 4),
     .submit (.write [1, 2, 3] (L 0)) .accepted, .submit .abort .accepted,
     .pull (.writeReleased (L 0)), .pull .closed, .submit .abort .closed] := by decide

theorem abort_history : ((replay cfg (drive (Provider.create cfg) abort).2).map fun g => g.send.hist) =
    some ⟨[1, 2, 3], [], none, false, true⟩ := by decide

/-- Graceful disposal removes the closed instance after its leases end. -/
theorem echo_retires : (drive (Provider.create cfg) echo).1.retire = none := by decide

/-- Failure does not revoke the user's receive lease. Releasing it permits
immediate removal of the closed instance. -/
theorem failure_retires_after_release :
    (drive (Provider.create cfg) failure).1.retire = some (drive (Provider.create cfg) failure).1 ∧
    (drive (Provider.create cfg) (failure ++ [.cmd (.releaseRx (L 1))])).1.retire = none := by decide

/-- A returned identity was previously reusable under the transition
relation alone. The full service contract now rejects that trace. -/
def reusedLease : List Action :=
  [.submit (.requestWrite 1) .accepted, .pull (.writeGrant (L 0) 1),
   .submit (.returnWrite (L 0)) .accepted, .submit (.requestWrite 1) .accepted,
   .pull (.writeGrant (L 0) 1)]

theorem reusedLease_replays : (replay cfg reusedLease).isSome := by decide

theorem reusedLease_rejected {i : Implementation} (laws : Obligations i) (p : i.Machine) :
    ¬ i.Run cfg p reusedLease := by
  intro hr
  have hn := laws.leases cfg p reusedLease hr
  have : ¬ (issued reusedLease).Nodup := by decide
  exact this hn

/-- The configuration is trusted: budgets and slot counts beyond a machine
word do not prevent a nonempty transfer in this mathematical witness. -/
theorem unlimited_configuration :
    (drive (Provider.create ⟨7, 2 ^ 80, 2 ^ 80, 2 ^ 80⟩)
      [.rx (.bytes [1]), .pull]).2 =
        [.receive (.bytes [1]) true, .pull (.data [1] (L 0))] := by decide

/-- Close waits for all previously accepted bytes and the ordered barrier.
Even zero byte capacity can carry the final control barrier. -/
def gracefulPending : List Step :=
  [.cmd (.requestWrite 4), .pull, .cmd (.write [1, 2, 3] (L 0)), .cmd .close,
   .tx 1, .tx 2, .tx 0, .pull, .pull, .pull]

theorem gracefulPending_trace : (drive (Provider.create cfg) gracefulPending).2 =
    [.submit (.requestWrite 4) .accepted, .pull (.writeGrant (L 0) 4),
     .submit (.write [1, 2, 3] (L 0)) .accepted, .submit .close .accepted,
     .transmit 1 (.bytes [1]), .transmit 2 (.bytes [2, 3]), .transmit 0 .fin,
     .pull (.writeReleased (L 0)), .pull .writeFinished, .pull .closed] := by decide

theorem gracefulPending_retires : (drive (Provider.create cfg) gracefulPending).1.retire = none := by decide

theorem premature_end_rejected : replay cfg
    [.receive (.bytes [1]) true, .receive (.peerEnd .normal) true, .pull (.ended .normal)] = none := by decide

theorem skipped_byte_rejected : replay cfg
    [.receive (.bytes [1, 2]) true, .pull (.data [2] (L 0))] = none := by decide

/-- The other endpoint takes the bytes emitted by echo's sender, then its
ordered end barrier. It uses a different connection incarnation. -/
def receiver : List Step :=
  [.rx (.bytes [1, 2]), .rx (.bytes [3]), .rx (.peerEnd .normal), .pull, .pull]

theorem paired_delivery :
    ∃ a b,
      replay cfg (drive (Provider.create cfg) echo).2 = some a ∧
      replay ⟨8, 16, 2, 2⟩ (drive (Provider.create ⟨8, 16, 2, 2⟩) receiver).2 = some b ∧
      b.recv.hist.cleanEnd = true ∧ b.recv.hist.delivered = a.send.hist.accepted := by
  let a := (replay cfg (drive (Provider.create cfg) echo).2).getD State.initial
  let b := (replay ⟨8, 16, 2, 2⟩ (drive (Provider.create ⟨8, 16, 2, 2⟩) receiver).2).getD State.initial
  have ha : replay cfg (drive (Provider.create cfg) echo).2 = some a := by decide
  have hb : replay ⟨8, 16, 2, 2⟩ (drive (Provider.create ⟨8, 16, 2, 2⟩) receiver).2 = some b := by decide
  refine ⟨a, b, ha, hb, by decide, ?_⟩
  exact paired_cleanEnd (Inv.replay ha).send (Inv.replay hb).recv (by decide) (by decide)

#print axioms echo_trace
#print axioms echo_histories
#print axioms refuse_trace
#print axioms refuse_legal
#print axioms failure_trace
#print axioms failure_histories
#print axioms lateFailure_trace
#print axioms lateFailure_history
#print axioms truncated_trace
#print axioms truncated_history
#print axioms abort_trace
#print axioms abort_history
#print axioms echo_retires
#print axioms failure_retires_after_release
#print axioms reusedLease_replays
#print axioms reusedLease_rejected
#print axioms unlimited_configuration
#print axioms gracefulPending_trace
#print axioms gracefulPending_retires
#print axioms premature_end_rejected
#print axioms skipped_byte_rejected
#print axioms paired_delivery

end Runs

#print axioms drive_create

end ByteStream.Service.Satisfiable
