import QuicStreamsOwned

/-!
# QUIC streams: send storage and receive capacity (RFC 9000 sections 4.1 and 21.7)

RFC 9000 section 21.7 names two ways a peer can make an endpoint store data: by
withholding acknowledgements, so the sender keeps what it wrote, and by
receive windows larger than the receiver's memory. Each has its refusal point
in the reference machine:

* Send: a write is taken only with core `ByteStream.Ownership.offer`'s room over
  the writes still owed (`WriteRoom`, `sendOwners`), and an owner is released
  exactly when its last byte is acknowledged, or at reset.
* Receive: MAX_STREAM_DATA is at most `read` plus the stream window, and
  MAX_DATA at most the released offsets plus the connection window
  (`StreamStep.advertiseStreamData`, `MachineStep.maxData`).

This file holds the owner list's algebra. The send-side store
(`QuicStreamsStorage`) is related to it by `Represents.owners`.
-/

namespace QuicStreamSpec

open scoped Classical
open ByteStream.Ownership

noncomputable section

theorem fits_sublist {c : Limits} {xs ys : List Footprint} (sub : xs.Sublist ys)
    (bounded : Fits c ys) : Fits c xs := by
  refine ⟨sub.length_le.trans bounded.1, ?_, ?_⟩
  · exact (List.Sublist.sum_le_sum (sub.map Footprint.size) (by intros; omega)).trans bounded.2.1
  · intro f member
    exact bounded.2.2 f (sub.subset member)

/-- The bytes the writes cover, from `offset`. -/
def writesSize (ws : List Footprint) : Nat := (ws.map (·.size)).sum

/-- The owner list reads only the acknowledgements. -/
theorem ownedFrom_congr {s t : Stream} (h : s.acknowledged = t.acknowledged) :
    ∀ o ws, ownedFrom s o ws = ownedFrom t o ws := by
  intro o ws
  induction ws generalizing o with
  | nil => rfl
  | cons f rest ih =>
    have e : Owed s o f ↔ Owed t o f := by simp only [Owed, h]
    simp only [ownedFrom, ih]
    by_cases hs : Owed s o f
    · simp [hs, e.mp hs]
    · simp [hs, mt e.mpr hs]

/-- Appending a write appends its owner exactly when it is owed. -/
theorem ownedFrom_append (s : Stream) (f : Footprint) :
    ∀ o ws, ownedFrom s o (ws ++ [f]) =
      ownedFrom s o ws ++ (if Owed s (o + writesSize ws) f then [(o + writesSize ws, f)] else []) := by
  intro o ws
  induction ws generalizing o with
  | nil => simp [ownedFrom, writesSize]
  | cons g rest ih =>
    have shift : o + g.size + writesSize rest = o + writesSize (g :: rest) := by
      simp [writesSize, Nat.add_assoc]
    simp only [List.cons_append, ownedFrom, ih, shift]
    split <;> simp

/-- Acknowledgements only remove owners: the owners after are those before
that are still owed. -/
theorem ownedFrom_filter {s t : Stream} (mono : ∀ i, s.acknowledged i → t.acknowledged i) :
    ∀ o ws, ownedFrom t o ws = (ownedFrom s o ws).filter (fun p => decide (Owed t p.1 p.2)) := by
  intro o ws
  induction ws generalizing o with
  | nil => rfl
  | cons f rest ih =>
    simp only [ownedFrom]
    by_cases owedT : Owed t o f
    · have owedS : Owed s o f := by
        obtain ⟨i, lo, hi, notAck⟩ := owedT
        exact ⟨i, lo, hi, fun ack => notAck (mono i ack)⟩
      simp [owedT, owedS, ih]
    · by_cases owedS : Owed s o f
      · simp [owedT, owedS, ih]
      · simp [owedT, owedS, ih]

/-- Writes whose every byte is acknowledged own nothing. -/
theorem ownedFrom_none (s : Stream) :
    ∀ o ws, (∀ i, o ≤ i → i < o + writesSize ws → s.acknowledged i) → ownedFrom s o ws = [] := by
  intro o ws
  induction ws generalizing o with
  | nil => intro _; rfl
  | cons f rest ih =>
    intro all
    have notOwed : ¬ Owed s o f := by
      rintro ⟨i, lo, hi, notAck⟩
      exact notAck (all i lo (by simp [writesSize] at hi ⊢; omega))
    simp only [ownedFrom, notOwed, ite_false]
    exact ih _ (fun i lo hi => all i (by omega) (by simp [writesSize] at hi ⊢; omega))

/-- Every owner covers a stretch of the writes: its offset and size lie within
the bytes the writes cover. -/
theorem ownedFrom_range (s : Stream) :
    ∀ o ws p, p ∈ ownedFrom s o ws → o ≤ p.1 ∧ p.1 + p.2.size ≤ o + writesSize ws := by
  intro o ws
  induction ws generalizing o with
  | nil => intro p mem; simp [ownedFrom] at mem
  | cons f rest ih =>
    intro p mem
    simp only [ownedFrom] at mem
    split at mem
    · rcases List.mem_cons.mp mem with e | mem
      · subst e; simp [writesSize]
      · have := ih _ p mem
        simp only [writesSize, List.map_cons, List.sum_cons] at this ⊢
        omega
    · have := ih _ p mem
      simp only [writesSize, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- A byte that is written, not acknowledged and not at a reset has an owner. -/
theorem ownedFrom_covers (s : Stream) :
    ∀ o ws i, o ≤ i → i < o + writesSize ws → ¬ s.acknowledged i →
      ∃ p ∈ ownedFrom s o ws, p.1 ≤ i ∧ i < p.1 + p.2.size := by
  intro o ws
  induction ws generalizing o with
  | nil => intro i lo hi _; simp [writesSize] at hi; omega
  | cons f rest ih =>
    intro i lo hi notAck
    simp only [ownedFrom]
    by_cases here : i < o + f.size
    · have owed : Owed s o f := ⟨i, lo, here, notAck⟩
      simp only [owed, ite_true]
      exact ⟨(o, f), by simp, lo, here⟩
    · obtain ⟨p, mem, range⟩ := ih (o + f.size) i (by omega)
        (by simp [writesSize] at hi ⊢; omega) notAck
      split
      · exact ⟨p, List.mem_cons_of_mem _ mem, range⟩
      · exact ⟨p, mem, range⟩

/-- The owner list reads only the phase, the writes and the acknowledgements. -/
theorem sendOwners_congr {s t : Stream} (send : t.send = s.send) (writes : t.writes = s.writes)
    (ack : t.acknowledged = s.acknowledged) : sendOwners t = sendOwners s := by
  unfold sendOwners
  rw [send, writes, ownedFrom_congr ack]

/-- Away from a reset, the owners are those of the whole write history. -/
theorem sendOwners_live {s : Stream} (live : ¬ SendReset s.send) :
    sendOwners s = ownedFrom s 0 s.writes := by
  unfold sendOwners
  split
  · exact absurd ‹_› live
  · rfl

/-- An acknowledgement report keeps the write history and final size, and
moves the sending part only to Data Recvd. -/
theorem acknowledgeStream_fields (s : Stream) (o : Nat) (b : List UInt8) (f : Bool) :
    (acknowledgeStream s o b f).writes = s.writes ∧
      (acknowledgeStream s o b f).sendBytes = s.sendBytes ∧
      (acknowledgeStream s o b f).sendFinal = s.sendFinal ∧
      ((acknowledgeStream s o b f).send = s.send ∨
        (acknowledgeStream s o b f).send = .dataReceived) := by
  by_cases hs : ∀ j, o ≤ j → j < o + b.length → s.sent j
  · rw [acknowledgeStream, ite_eq_left hs]
    refine ⟨rfl, rfl, rfl, ?_⟩
    show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split
    · exact .inr rfl
    · exact .inl rfl
  · rw [acknowledgeStream, ite_eq_right hs]
    exact ⟨rfl, rfl, rfl, .inl rfl⟩

/-- A report that moves the sending part leaves every written byte acknowledged. -/
theorem acknowledgeStream_moved {s : Stream} {o : Nat} {b : List UInt8} {f : Bool}
    (moved : (acknowledgeStream s o b f).send ≠ s.send) :
    ∀ i, i < s.sendBytes.length → (acknowledgeStream s o b f).acknowledged i := by
  by_cases hs : ∀ j, o ≤ j → j < o + b.length → s.sent j
  · rw [acknowledgeStream, ite_eq_left hs] at moved ⊢
    change (if _ then _ else _) ≠ _ at moved
    split at moved
    · rename_i complete
      exact complete.2.2
    · exact absurd rfl moved
  · rw [acknowledgeStream, ite_eq_right hs] at moved
    exact absurd rfl moved

/-- Acknowledgement reports only add acknowledged bytes. -/
theorem acknowledgeStream_grows (s : Stream) (o : Nat) (b : List UInt8) (f : Bool) :
    ∀ i, s.acknowledged i → (acknowledgeStream s o b f).acknowledged i := by
  intro i hi
  unfold acknowledgeStream
  split_ifs
  · exact Or.inl hi
  · exact hi

/-- An acknowledgement report changes only the sending part. -/
theorem acknowledgeStream_receive (s : Stream) (o : Nat) (b : List UInt8) (f : Bool) :
    (acknowledgeStream s o b f).read = s.read ∧
      (acknowledgeStream s o b f).receiveLimit = s.receiveLimit ∧
      (acknowledgeStream s o b f).receiveWindow = s.receiveWindow ∧
      (acknowledgeStream s o b f).stopped = s.stopped ∧
      (acknowledgeStream s o b f).delivered = s.delivered ∧
      (acknowledgeStream s o b f).receive = s.receive ∧
      (acknowledgeStream s o b f).high = s.high ∧
      (acknowledgeStream s o b f).sendLimits = s.sendLimits := by
  unfold acknowledgeStream
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writesSize_append (ws : List Footprint) (f : Footprint) :
    writesSize (ws ++ [f]) = writesSize ws + f.size := by
  simp [writesSize, List.sum_append]

/-! ## The fitted invariant

What every reachable state keeps within its configuration (RFC 9000 sections
4.1 and 21.7). -/

/-- One stream: its limits and window are the machine's, its writes cover
exactly its written bytes, its live owners fit the send limits, the credit it
advertised is within the receive window past `read`, and while it accepts
data every offset below `read` was delivered. -/
structure StreamFits (m : Machine) (s : Stream) : Prop where
  limits : s.sendLimits = m.sendLimits
  window : s.receiveWindow = m.receiveWindow
  cover : writesSize s.writes = s.sendBytes.length
  owners : Fits s.sendLimits (sendFootprints s)
  credit : s.receiveLimit ≤ s.read + s.receiveWindow.toNat
  readDelivered : s.stopped = false → ∀ i, i < s.read → s.delivered i

/-- The machine keeps its configuration, every stream fits, and the connection
credit is within the released offsets plus the connection window. -/
structure Fitted (m : Machine) : Prop where
  configured : Configured m.localParameters m.receiveWindow m.connectionWindow m.sendLimits
  streams : ∀ id s, m.streams id = some s → StreamFits m s
  connection : m.receiveMaxData ≤ total m released + m.connectionWindow.toNat

theorem sendFootprints_reset {s : Stream} (reset : SendReset s.send) : sendFootprints s = [] := by
  simp [sendFootprints, sendOwners, reset]

/-- With the same write history, acknowledgements that only grow, and a reset
that stays a reset, owners only leave. -/
theorem sendFootprints_sublist {s t : Stream} (writes : t.writes = s.writes)
    (ack : ∀ i, s.acknowledged i → t.acknowledged i) (reset : SendReset s.send → SendReset t.send) :
    (sendFootprints t).Sublist (sendFootprints s) := by
  by_cases ht : SendReset t.send
  · rw [sendFootprints_reset ht]
    exact List.nil_sublist _
  · have hs : ¬ SendReset s.send := fun h => ht (reset h)
    unfold sendFootprints
    rw [sendOwners_live ht, sendOwners_live hs, writes, ownedFrom_filter ack]
    exact (List.filter_sublist).map _

theorem StreamFits.machine {m m' : Machine} {s : Stream} (h : StreamFits m s)
    (limits : m'.sendLimits = m.sendLimits) (window : m'.receiveWindow = m.receiveWindow) :
    StreamFits m' s :=
  ⟨h.limits.trans limits.symm, h.window.trans window.symm, h.cover, h.owners, h.credit,
    h.readDelivered⟩

/-- A stream keeps fitting when its history is the same, its owners only
leave, and its receive half fits again. -/
theorem StreamFits.of {m : Machine} {s t : Stream} (h : StreamFits m s)
    (limits : t.sendLimits = s.sendLimits) (window : t.receiveWindow = s.receiveWindow)
    (writes : t.writes = s.writes) (bytes : t.sendBytes = s.sendBytes)
    (owners : (sendFootprints t).Sublist (sendFootprints s))
    (credit : t.receiveLimit ≤ t.read + t.receiveWindow.toNat)
    (readDelivered : t.stopped = false → ∀ i, i < t.read → t.delivered i) : StreamFits m t := by
  refine ⟨limits.trans h.limits, window.trans h.window, ?_, ?_, credit, readDelivered⟩
  · rw [writes, bytes]
    exact h.cover
  · rw [limits]
    exact fits_sublist owners h.owners

/-- `released` does not fall when nothing stops being stopped or reset-read,
the highest offset does not fall, and `read` does not fall while it counts. -/
theorem released_mono {s t : Stream} (readBelow : s.read ≤ s.high)
    (stopped : s.stopped = true → t.stopped = true)
    (term : s.receive = .resetRead → t.receive = .resetRead) (high : s.high ≤ t.high)
    (read : (t.stopped = true ∨ t.receive = .resetRead) ∨ s.read ≤ t.read) :
    released s ≤ released t := by
  unfold released
  by_cases hs : s.stopped = true ∨ s.receive = .resetRead
  · have ht : t.stopped = true ∨ t.receive = .resetRead := by
      rcases hs with h | h
      · exact .inl (stopped h)
      · exact .inr (term h)
    rw [ite_eq_left hs, ite_eq_left ht]
    exact high
  · rw [ite_eq_right hs]
    by_cases ht : t.stopped = true ∨ t.receive = .resetRead
    · rw [ite_eq_left ht]
      omega
    · rw [ite_eq_right ht]
      rcases read with r | r
      · exact absurd r ht
      · exact r

theorem released_le_high {s : Stream} (b : StreamBounded s) : released s ≤ s.high := by
  unfold released
  split_ifs
  · exact le_refl _
  · exact b.readBelow

/-- Every offset below `read` delivered gives `read` at most the first offset
not delivered. -/
theorem read_le_prefix {delivered : Nat → Prop} {read high : Nat} (below : read ≤ high)
    (all : ∀ i, i < read → delivered i) : read ≤ readPrefix delivered high := by
  unfold readPrefix
  rw [Nat.le_find_iff]
  intro i lt
  simp only [not_or, not_not]
  exact ⟨by omega, all i lt⟩

/-- Every offset below the first one not delivered is delivered. -/
theorem prefix_delivered {delivered : Nat → Prop} {high i : Nat}
    (lt : i < readPrefix delivered high) : delivered i := by
  unfold readPrefix at lt
  have := Nat.find_min _ lt
  simp only [not_or, not_not] at this
  exact this.2

/-- A local stream operation keeps the stream fitting and does not lower its
released offsets. -/
theorem streamStep_fits {m : Machine} {s t : Stream} {a : Action} {e : List Effect}
    (step : StreamStep s a e t) (f : StreamFits m s) (b : StreamBounded s) :
    StreamFits m t ∧ released s ≤ released t := by
  cases step
  case deliveryMode =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered, le_refl _⟩
  case priority =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered, le_refl _⟩
  case write span live notFinished range room =>
    have notReset : ¬ SendReset s.send := by
      unfold SendReset
      rcases live with h | h <;> rw [h] <;> simp
    let t : Stream :=
      { s with sendBytes := s.sendBytes ++ span.bytes,
               writes := s.writes ++ [span.footprint], writeBlockedNotified := false }
    have tLive : ¬ SendReset t.send := notReset
    have footprints : sendFootprints t = sendFootprints s ++
        (if Owed s s.sendBytes.length span.footprint then [span.footprint] else []) := by
      unfold sendFootprints
      rw [sendOwners_live tLive, sendOwners_live notReset]
      show (ownedFrom t 0 (s.writes ++ [span.footprint])).map _ = _
      rw [show ownedFrom t 0 (s.writes ++ [span.footprint]) =
          ownedFrom s 0 (s.writes ++ [span.footprint]) from ownedFrom_congr (s := t) (t := s) rfl _ _,
        ownedFrom_append, Nat.zero_add, f.cover]
      split_ifs <;> simp
    refine ⟨⟨f.limits, f.window, ?_, ?_, f.credit, f.readDelivered⟩, le_refl _⟩
    · show writesSize (s.writes ++ [span.footprint]) = (s.sendBytes ++ span.bytes).length
      rw [writesSize_append, f.cover, List.length_append]
      rfl
    · show Fits s.sendLimits (sendFootprints t)
      rw [footprints]
      split_ifs
      · have offered : offer s.sendLimits (sendFootprints s) span.footprint =
            some (sendFootprints s ++ [span.footprint]) := by
          unfold offer
          exact ite_eq_left room
        exact offer_fits f.owners offered
      · rw [List.append_nil]
        exact f.owners
  case finish =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered, le_refl _⟩
  case transmit offset bytes fin next content empty unacknowledged unacknowledgedFin permission
      credit final range finished resend phase =>
    have notReset : ¬ SendReset s.send := by
      simp only [MaySend] at permission
      unfold SendReset
      rcases permission with h | h | h <;> rw [h] <;> simp
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h)
      (fun h => absurd h notReset)) f.credit f.readDelivered, le_refl _⟩
  case blocked phase atLimit waiting =>
    have notReset : ¬ SendReset s.send := by
      generalize s.send = st at phase ⊢
      cases phase with
      | blocked h =>
        unfold SendReset
        rcases h with h | h <;> subst h <;> simp
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h)
      (fun h => absurd h notReset)) f.credit f.readDelivered, le_refl _⟩
  case reset error live code =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun _ => .inl rfl))
      f.credit f.readDelivered, le_refl _⟩
  case retransmitReset => exact ⟨f, le_refl _⟩
  case notifyReadable =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered, le_refl _⟩
  case deliver span live ordered accepting nonempty content range =>
    refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) ?_ ?_, ?_⟩
    · show s.receiveLimit ≤ s.read + span.bytes.length + s.receiveWindow.toNat
      have := f.credit
      omega
    · intro stopped i lt
      show s.delivered i ∨ s.read ≤ i ∧ i < s.read + span.bytes.length
      by_cases below : i < s.read
      · exact .inl (f.readDelivered stopped i below)
      · exact .inr ⟨by omega, lt⟩
    · exact released_mono b.readBelow id id (le_refl _) (.inr (Nat.le_add_right _ _))
  case deliverAt offset span live unordered accepting nonempty range content unread =>
    have up : s.read ≤ readPrefix
        (fun i => s.delivered i ∨ offset ≤ i ∧ i < offset + span.bytes.length) s.high :=
      read_le_prefix b.readBelow
        (fun i lt => .inl (f.readDelivered ‹s.stopped = false› i lt))
    refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) ?_ ?_, ?_⟩
    · show s.receiveLimit ≤ readPrefix _ s.high + s.receiveWindow.toNat
      have := f.credit
      omega
    · intro _ i lt
      exact prefix_delivered lt
    · exact released_mono b.readBelow id id (le_refl _) (.inr up)
  case endRead phase complete =>
    refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered, ?_⟩
    refine released_mono b.readBelow id (fun h => ?_) (le_refl _) (.inr (le_refl _))
    rw [phase] at h
    cases h
  case readReset phase =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit f.readDelivered,
      released_mono b.readBelow id (fun _ => rfl) (le_refl _) (.inl (.inr rfl))⟩
  case stop =>
    refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) ?_ ?_, ?_⟩
    · show s.receiveLimit ≤ (if s.receive = .dataReceived then s.high else s.read) +
        s.receiveWindow.toNat
      have := f.credit
      have := b.readBelow
      split_ifs <;> omega
    · intro h
      simp at h
    · exact released_mono b.readBelow (fun _ => rfl) (fun h => by simp [h]) (le_refl _)
        (.inl (.inl rfl))
  case retransmitStop => exact ⟨f, le_refl _⟩
  case discard =>
    refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) ?_ ?_, ?_⟩
    · show s.receiveLimit ≤ (if s.receive = .dataReceived then s.high else s.read) +
        s.receiveWindow.toNat
      have := f.credit
      have := b.readBelow
      split_ifs
      omega
    · intro h
      simp at h
    · exact released_mono b.readBelow (fun _ => rfl) (fun h => by simp [h]) (le_refl _)
        (.inl (.inl rfl))
  case advertiseStreamData maximum phase range window =>
    exact ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) (max_le f.credit window) f.readDelivered, le_refl _⟩

theorem le_ite {p : Prop} [Decidable p] {x a b : Nat} (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ if p then a else b := by
  split
  · exact ha
  · exact hb

theorem le_getD {o : Option Nat} {x : Nat} (h : ∀ v, o = some v → x ≤ v) : x ≤ o.getD x := by
  cases o with
  | none => exact le_refl _
  | some v => exact h v rfl

/-- An accepted STREAM frame keeps the stream fitting: the send half and the
credit are untouched, `read` only moves to the final size of a stopped stream. -/
theorem receiveData_fits {c : Choice} {m : Machine} {s t : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (h : receiveData c s offset bytes fin = .ok t)
    (f : StreamFits m s) (b : StreamBounded s) : StreamFits m t ∧ released s ≤ released t := by
  unfold receiveData at h
  split_ifs at h with h1 h2 h3 h4
  have consistent : ConsistentSize s (offset + bytes.length) fin := h3
  obtain rfl := Except.ok.inj h
  have final : ∀ size, (if fin = true then some (offset + bytes.length) else s.finalSize) =
      some size → s.read ≤ size := by
    intro size known
    have := b.readBelow
    cases fin with
    | true =>
      have := consistent.2 rfl
      simp only [ite_true, Option.some.injEq] at known
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at known
      have := b.finalHigh size known
      omega
  have up : s.read ≤ (dataStream c s offset bytes fin).read := by
    show s.read ≤ (if _ then _ else _)
    exact le_ite (le_getD final) (le_refl _)
  refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) ?_ ?_, ?_⟩
  · show s.receiveLimit ≤ (dataStream c s offset bytes fin).read + s.receiveWindow.toNat
    have := f.credit
    omega
  · intro stopped i lt
    have st : s.stopped = false := stopped
    have same : (dataStream c s offset bytes fin).read = s.read := by
      simp [dataStream, st]
    rw [same] at lt
    exact f.readDelivered st i lt
  · refine released_mono b.readBelow id (fun h => ?_) ?_ (.inr up)
    · simp [dataStream, dataPhase, h]
    · show s.high ≤ max s.high (offset + bytes.length)
      exact le_max_left _ _

/-- An accepted RESET_STREAM keeps the stream fitting. -/
theorem receiveReset_fits {c : Choice} {m : Machine} {s t : Stream} {error size : Nat}
    (h : receiveReset c s error size = .ok t) (f : StreamFits m s) (b : StreamBounded s) :
    StreamFits m t ∧ released s ≤ released t := by
  unfold receiveReset at h
  split_ifs at h with h1 h2 h3
  have consistent : ConsistentSize s size true := h2
  obtain rfl := Except.ok.inj h
  refine ⟨f.of rfl rfl rfl rfl (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) f.credit
    f.readDelivered, ?_⟩
  refine released_mono b.readBelow id (fun h => ?_) (consistent.2 rfl) (.inr (le_refl _))
  simp [resetStream, EntersReset, h]

/-- The released offsets of a stream nothing has been received on. -/
theorem released_initial (m : Machine) (j : Nat) : released (initial m j) = 0 := by
  have notRead : (initial m j).receive ≠ .resetRead := by
    simp only [initial]
    split <;> simp
  have notStopped : (initial m j).stopped = false := rfl
  unfold released
  rw [ite_eq_right (by rintro (h | h) <;> simp_all)]
  rfl

theorem initial_fits {m : Machine}
    (config : Configured m.localParameters m.receiveWindow m.connectionWindow m.sendLimits)
    (j : Nat) : StreamFits m (initial m j) := by
  obtain ⟨c1, c2, c3, -, -⟩ := config
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have : sendFootprints (initial m j) = [] := by
      unfold sendFootprints sendOwners
      split <;> rfl
    rw [this]
    exact empty_fits _
  · show initialReceiveLimit m j ≤ 0 + m.receiveWindow.toNat
    unfold initialReceiveLimit
    split_ifs <;> omega
  · intro _ i lt
    exact absurd lt (Nat.not_lt_zero _)

theorem total_replace_le {m : Machine} {id : Nat} {s t : Stream} {f : Stream → Nat}
    (member : m.streams id = some s) (grows : f s ≤ f t) :
    total m f ≤ total (replace m id t) f := by
  unfold total
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i = id
  · subst h
    simp [replace, member, grows]
  · simp [replace, Function.update, h]

theorem fitted_of_same {m m' : Machine} (f : Fitted m)
    (h1 : m'.localParameters = m.localParameters) (h2 : m'.receiveWindow = m.receiveWindow)
    (h3 : m'.connectionWindow = m.connectionWindow) (h4 : m'.sendLimits = m.sendLimits)
    (h5 : m'.streams = m.streams) (h6 : m'.receiveMaxData = m.receiveMaxData)
    (h7 : m'.retiredTotal = m.retiredTotal) : Fitted m' := by
  have sum : total m' released = total m released := by unfold total; rw [h5, h7]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, h3, h4]
    exact f.configured
  · intro id s hs
    rw [h5] at hs
    exact (f.streams id s hs).machine h4 h2
  · rw [sum, h6, h3]
    exact f.connection

theorem replace_fitted {m : Machine} {id : Nat} {s t : Stream} (f : Fitted m)
    (member : m.streams id = some s) (tf : StreamFits m t) (grows : released s ≤ released t) :
    Fitted (replace m id t) := by
  refine ⟨f.configured, ?_, ?_⟩
  · intro j u hu
    by_cases hj : j = id
    · subst hj
      simp only [replace, Function.update_self, Option.some.injEq] at hu
      subst hu
      exact tf.machine rfl rfl
    · simp only [replace, Function.update_of_ne hj] at hu
      exact (f.streams j u hu).machine rfl rfl
  · exact le_trans f.connection (Nat.add_le_add_right (total_replace_le member grows) _)

theorem openThrough_fitted {m : Machine} (f : Fitted m) (id : Nat) : Fitted (openThrough m id) := by
  refine ⟨f.configured, ?_, ?_⟩
  · intro j u hu
    simp only [openThrough] at hu
    cases old : m.streams j with
    | some v =>
      simp only [old, Option.some.injEq] at hu
      subst hu
      exact (f.streams j v old).machine rfl rfl
    | none =>
      simp only [old] at hu
      split at hu
      · obtain rfl := Option.some.inj hu
        exact (initial_fits f.configured j).machine rfl rfl
      · cases hu
  · have same : total (openThrough m id) released = total m released := by
      refine total_congr (m := m) (m' := openThrough m id) (f := released) ?_ rfl
      intro i
      cases h : m.streams i with
      | some s => simp [openThrough, h]
      | none =>
        simp only [openThrough, h]
        split <;> simp [released_initial]
    rw [same]
    exact f.connection

theorem prepare_machine {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (h : prepare m id sending = .ok (p, s, events)) :
    p = m ∨ p = openThrough m id := by
  unfold prepare at h
  by_cases h1 : id ≥ bound
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (id % 4 ≥ 2 ∧ Local m id ≠ sending)
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  cases old : m.streams id with
  | some v =>
    simp only [old, Except.ok.injEq, Prod.mk.injEq] at h
    exact .inl h.1.symm
  | none =>
    simp only [old] at h
    by_cases h3 : Local m id = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : id / 4 ≥ m.nameLimit (id % 4)
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact .inr h.1.symm

theorem prepare_fitted {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (f : Fitted m) (h : prepare m id sending = .ok (p, s, events)) :
    Fitted p := by
  rcases prepare_machine h with rfl | rfl
  · exact f
  · exact openThrough_fitted f id

theorem commit_fitted {p m' : Machine} {id : Nat} {s : Stream} {events out : List Effect}
    {r : Except Error Stream} (f : Fitted p) (member : p.streams id = some s)
    (ok : ∀ t, r = .ok t → StreamFits p t ∧ released s ≤ released t)
    (h : commit p id events r = .ok (m', out)) : Fitted m' := by
  cases r with
  | error e => simp [commit] at h
  | ok t =>
    simp only [commit] at h
    split_ifs at h with fits
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨tf, grows⟩ := ok t rfl
    exact replace_fitted f member tf grows

/-- Every accepted frame keeps the machine fitted. -/
theorem receiveFrame_fitted {c : Choice} {m m' : Machine} {f : Frame} {out : List Effect}
    (b : Bounded m) (fm : Fitted m) (h : receiveFrame c m f = .ok (m', out)) : Fitted m' := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact fm
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b retired prepared
      have pf := prepare_fitted fm prepared
      exact commit_fitted pf member
        (fun t ht => receiveData_fits ht (pf.streams id s member) (pb.streams id s member)) h
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact fm
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split_ifs at h with ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact fm
    · split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨pb, member, -⟩ := prepare_bounded b retired prepared
        have pf := prepare_fitted fm prepared
        exact commit_fitted pf member
          (fun t ht => receiveReset_fits ht (pf.streams id s member) (pb.streams id s member)) h
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact fm
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b retired prepared
      have pf := prepare_fitted fm prepared
      have sf := pf.streams id s member
      have outcome :
          m' = replace p id (resetSend { s with peerStop := s.peerStop.or (some error) }
            (c.resetCode.getD error)) ∨
          m' = replace p id { ({ s with peerStop := s.peerStop.or (some error) } : Stream) with
            resetRequested := some (c.resetCode.getD error) } ∨
          m' = replace p id { s with peerStop := s.peerStop.or (some error) } := by
        split_ifs at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, -⟩ := h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      rcases outcome with rfl | rfl | rfl
      · exact replace_fitted pf member (sf.of rfl rfl rfl rfl
          (sendFootprints_sublist rfl (fun _ h => h) (fun _ => .inl rfl)) sf.credit sf.readDelivered)
          (le_refl _)
      · exact replace_fitted pf member (sf.of rfl rfl rfl rfl
          (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
      · exact replace_fitted pf member (sf.of rfl rfl rfl rfl
          (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      exact fm
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b retired prepared
      have pf := prepare_fitted fm prepared
      have sf := pf.streams id s member
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact replace_fitted pf member (sf.of rfl rfl rfl rfl
        (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> exact fm
    simp only [receiveFrame, ite_eq_right retired] at h
    split_ifs at h with large ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact fm
    · split at h
      · cases h
      · rename_i p s events prepared
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact prepare_fitted fm prepared
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fitted_of_same fm rfl rfl rfl rfl rfl rfl rfl
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fitted_of_same fm rfl rfl rfl rfl rfl rfl rfl
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fm
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact fm

theorem input_fitted (c : Choice) {m : Machine} (f : Frame) (b : Bounded m) (fm : Fitted m) :
    Fitted (input c m f).1 := by
  unfold input
  split_ifs with closed
  · exact fm
  · split
    · rename_i result ok
      exact receiveFrame_fitted b fm (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split_ifs
      · exact fm
      · exact fitted_of_same fm rfl rfl rfl rfl rfl rfl rfl

theorem acknowledge_fitted {m : Machine} (f : Frame) (fm : Fitted m) :
    Fitted (acknowledge m f) := by
  unfold acknowledge
  split_ifs with closed
  · exact fm
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact fm
      | some s =>
        simp only
        have sf := fm.streams id s member
        obtain ⟨writes, sendBytes, -, phase⟩ := acknowledgeStream_fields s offset bytes fin
        obtain ⟨read, limit, window, stopped, delivered, receive, high, limits⟩ :=
          acknowledgeStream_receive s offset bytes fin
        have owners : (sendFootprints (acknowledgeStream s offset bytes fin)).Sublist
            (sendFootprints s) := by
          by_cases moved : (acknowledgeStream s offset bytes fin).send = s.send
          · exact sendFootprints_sublist writes (acknowledgeStream_grows s offset bytes fin)
              (fun h => by rw [moved]; exact h)
          · have received : (acknowledgeStream s offset bytes fin).send = .dataReceived :=
              phase.resolve_left moved
            have notReset : ¬ SendReset (acknowledgeStream s offset bytes fin).send := by
              rw [received]
              simp [SendReset]
            have none : sendFootprints (acknowledgeStream s offset bytes fin) = [] := by
              unfold sendFootprints
              rw [sendOwners_live notReset, writes,
                ownedFrom_none _ 0 s.writes (fun i _ hi =>
                  acknowledgeStream_moved moved i (by rw [← sf.cover]; omega))]
              rfl
            rw [none]
            exact List.nil_sublist _
        refine replace_fitted fm member (sf.of limits window writes sendBytes owners ?_ ?_) ?_
        · rw [limit, read, window]
          exact sf.credit
        · rw [stopped, read, delivered]
          exact sf.readDelivered
        · unfold released
          rw [stopped, receive, high, read]
    | resetStream id error size =>
      simp only
      cases member : m.streams id with
      | none => exact fm
      | some s =>
        simp only
        have sf := fm.streams id s member
        split_ifs
        · exact replace_fitted fm member (sf.of rfl rfl rfl rfl
            (sendFootprints_sublist rfl (fun _ h => h) (fun _ => .inr rfl)) sf.credit
            sf.readDelivered) (le_refl _)
        · exact fm
    | stopSending id error =>
      simp only
      cases member : m.streams id with
      | none => exact fm
      | some s =>
        simp only
        have sf := fm.streams id s member
        split_ifs
        · exact replace_fitted fm member (sf.of rfl rfl rfl rfl
            (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
        · exact fm
    | maxStreamData id maximum =>
      simp only
      cases member : m.streams id with
      | none => exact fm
      | some s =>
        have sf := fm.streams id s member
        exact replace_fitted fm member (sf.of rfl rfl rfl rfl
          (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
    | maxData maximum => exact fitted_of_same fm rfl rfl rfl rfl rfl rfl rfl
    | maxStreams dir maximum => exact fitted_of_same fm rfl rfl rfl rfl rfl rfl rfl
    | dataBlocked maximum => exact fm
    | streamDataBlocked id maximum => exact fm
    | streamsBlocked dir maximum => exact fm

theorem lose_fitted {m : Machine} (f : Frame) (fm : Fitted m) : Fitted (lose m f).1 := by
  unfold lose
  split_ifs with closed
  · exact fm
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact fm
      | some s =>
        simp only
        have sf := fm.streams id s member
        split_ifs
        · exact replace_fitted fm member (sf.of rfl rfl rfl rfl
            (sendFootprints_sublist rfl (fun _ h => h) (fun _ => .inl rfl)) sf.credit
            sf.readDelivered) (le_refl _)
        · exact replace_fitted fm member (sf.of rfl rfl rfl rfl
            (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
    | resetStream id error size => exact fm
    | stopSending id error => exact fm
    | maxStreamData id maximum => exact fm
    | maxData maximum => exact fm
    | maxStreams dir maximum => exact fm
    | dataBlocked maximum => exact fm
    | streamDataBlocked id maximum => exact fm
    | streamsBlocked dir maximum => exact fm

theorem initial_fitted {m : Machine} (h : Initial m) : Fitted m := by
  obtain ⟨server, lp, pp, period, window, cw, sl, -, -, -, config, rfl⟩ := h
  refine ⟨config, ?_, ?_⟩
  · intro id s hs
    simp [init] at hs
  · exact le_trans config.2.2.2.1 (Nat.le_add_left _ _)

/-- Every transition keeps the machine fitted. -/
theorem step_fitted {m m' : Machine} {a : Action} {e : List Effect}
    (h : MachineStep m a e m') (b : Bounded m) (f : Fitted m) : Fitted m' := by
  cases h with
  | receive valid => exact input_fitted _ _ b f
  | stream live member step priority sendCredit reserved =>
    obtain ⟨tf, grows⟩ := streamStep_fits step (f.streams _ _ member) (b.streams _ _ member)
    exact replace_fitted f member tf grows
  | «open» live kind credit name =>
    exact fitted_of_same (openThrough_fitted f _) rfl rfl rfl rfl rfl rfl rfl
  | blocked live kind limit => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl
  | cancelOpen => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl
  | notifyWriteBlocked live member waiting blocked first =>
    have sf := f.streams _ _ member
    exact replace_fitted f member (sf.of rfl rfl rfl rfl
      (sendFootprints_sublist rfl (fun _ h => h) (fun h => h)) sf.credit sf.readDelivered) (le_refl _)
  | accept live kind => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl
  | maxData live range window =>
    refine ⟨f.configured, fun id s hs => (f.streams id s hs).machine rfl rfl, ?_⟩
    exact max_le f.connection window
  | maxStreams live kind range accepted room => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl
  | dataBlocked live atLimit waiting => exact f
  | streamsBlocked live kind atLimit waiting => exact f
  | retire live member send receive =>
    refine ⟨f.configured, ?_, ?_⟩
    · intro j u hu
      simp only [Function.update_apply] at hu
      split_ifs at hu
      exact (f.streams j u hu).machine rfl rfl
    · change m.receiveMaxData ≤ total _ released + m.connectionWindow.toNat
      rw [total_retire (b.names.keyed _ _ member).2.1 member]
      exact f.connection
  | closed => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl
  | acknowledge => exact acknowledge_fitted _ f
  | lost => exact lose_fitted _ f
  | tick => exact fitted_of_same f rfl rfl rfl rfl rfl rfl rfl

/-- RFC 9000 sections 4.1 and 21.7: every reachable state is fitted. -/
theorem reachable_fitted {m : Machine} (r : Reachable m) : Fitted m := by
  induction r with
  | start h => exact initial_fitted h
  | step r h ih => exact step_fitted h (reachable_bounded r) ih

/-! ## Send: what a peer withholding acknowledgements can make the sender store -/

variable {m : Machine} {id : Nat} {s : Stream}

/-- RFC 9000 section 21.7: the writes a stream still owns never exceed the
configured slots, bytes and pinned backing, whatever the peer acknowledges. -/
theorem send_store_bound (r : Reachable m) (member : m.streams id = some s) :
    (sendFootprints s).length ≤ m.sendLimits.slots ∧
    visible (sendFootprints s) ≤ m.sendLimits.bytes ∧
    pinned (sendFootprints s) ≤ m.sendLimits.slots * m.sendLimits.backing := by
  have fs := (reachable_fitted r).streams id s member
  rw [← fs.limits]
  exact memory fs.owners

/-- Every written byte the peer has not acknowledged lies in an owner, so the
owner list is what the sender must store (RFC 9000 sections 3.1 and 13.3). -/
theorem unacknowledged_owned {i : Nat} (r : Reachable m) (member : m.streams id = some s)
    (live : ¬ SendReset s.send) (written : i < s.sendBytes.length) (owed : ¬ s.acknowledged i) :
    ∃ p ∈ sendOwners s, p.1 ≤ i ∧ i < p.1 + p.2.size := by
  have fs := (reachable_fitted r).streams id s member
  rw [sendOwners_live live]
  exact ownedFrom_covers s 0 s.writes i (Nat.zero_le _) (by rw [Nat.zero_add, fs.cover]; exact written)
    owed

/-- The offsets the owners cover. -/
def ownerSpan : List (Nat × Footprint) → Finset Nat
  | [] => ∅
  | p :: l => Finset.Ico p.1 (p.1 + p.2.size) ∪ ownerSpan l

theorem ownerSpan_card : ∀ l : List (Nat × Footprint), (ownerSpan l).card ≤ visible (l.map (·.2))
  | [] => by simp [ownerSpan]
  | p :: l => by
    have tail := ownerSpan_card l
    have union := Finset.card_union_le (Finset.Ico p.1 (p.1 + p.2.size)) (ownerSpan l)
    simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at union
    simp only [ownerSpan, List.map_cons, visible, List.sum_cons] at tail ⊢
    omega

theorem mem_ownerSpan {l : List (Nat × Footprint)} {p : Nat × Footprint} (mem : p ∈ l) {i : Nat}
    (lo : p.1 ≤ i) (hi : i < p.1 + p.2.size) : i ∈ ownerSpan l := by
  induction l with
  | nil => simp at mem
  | cons q l ih =>
    simp only [ownerSpan, Finset.mem_union, Finset.mem_Ico]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inl ⟨lo, hi⟩
    · exact .inr (ih mem)

/-- RFC 9000 section 21.7: the written bytes the peer has not acknowledged
never outnumber the configured byte budget. -/
theorem unacknowledged_bytes_bound (r : Reachable m) (member : m.streams id = some s)
    (live : ¬ SendReset s.send) :
    Set.ncard {i | i < s.sendBytes.length ∧ ¬ s.acknowledged i} ≤ m.sendLimits.bytes := by
  have fs := (reachable_fitted r).streams id s member
  have sub : {i | i < s.sendBytes.length ∧ ¬ s.acknowledged i} ⊆
      (ownerSpan (sendOwners s) : Set Nat) := by
    rintro i ⟨written, owed⟩
    obtain ⟨p, mem, lo, hi⟩ := unacknowledged_owned r member live written owed
    exact mem_ownerSpan mem lo hi
  calc Set.ncard {i | i < s.sendBytes.length ∧ ¬ s.acknowledged i}
      ≤ Set.ncard (ownerSpan (sendOwners s) : Set Nat) :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = (ownerSpan (sendOwners s)).card := Set.ncard_coe_finset _
    _ ≤ visible (sendFootprints s) := ownerSpan_card _
    _ ≤ m.sendLimits.bytes := by
        rw [← fs.limits]
        exact fs.owners.2.1

/-- RFC 9000 sections 2.4 and 21.7: an application write is taken exactly when
the stream is open for writing, below the offset ceiling, and its range is
admitted by the owners' room. `flow` gives the connection credit the write
does not change. -/
theorem write_enabled_iff {span : ByteStream.Service.Range} (r : Reachable m)
    (flow : FlowControl m) :
    (∃ e m', MachineStep m (.write id span) e m') ↔
      m.closed = false ∧ ∃ s, m.streams id = some s ∧ (s.send = .ready ∨ s.send = .send) ∧
        s.sendFinal = none ∧ s.sendBytes.length + span.bytes.length < bound ∧
        WriteRoom s span.footprint := by
  constructor
  · rintro ⟨e, m', step⟩
    cases step with
    | stream live member step _ _ _ =>
      cases step with
      | write l n rg room => exact ⟨live, _, member, l, n, rg, room⟩
  · rintro ⟨live, s, member, l, n, rg, room⟩
    have name : s.id = id := ((reachable_bounded r).names.keyed id s member).1
    subst name
    exact ⟨_, _, (owned_write_taken span live member l n rg room flow.emittedLimit
      flow.claimedLimit).1⟩

/-- The item-independent room producers poll admits every range that fits. -/
theorem room_admits {f : Footprint} (free : room s.sendLimits (sendFootprints s))
    (fits : f.Fits s.sendLimits) : WriteRoom s f :=
  ⟨fits, free.1, by have := free.2; have := fits.2.1; omega⟩

/-- RFC 9000 section 19.8: a maximum segment of offset space is left below
2^62. -/
def OffsetRoom (s : Stream) : Prop := s.sendBytes.length + s.sendLimits.segment < bound

/-- Review S11: ownership room, offset room and a fitting range give a write
step of the machine on an open, sendable stream. -/
theorem room_admits_step {span : ByteStream.Service.Range} (r : Reachable m)
    (flow : FlowControl m) (open_ : m.closed = false) (member : m.streams id = some s)
    (live : s.send = .ready ∨ s.send = .send) (notFinished : s.sendFinal = none)
    (free : room s.sendLimits (sendFootprints s)) (offsets : OffsetRoom s)
    (fits : span.footprint.Fits s.sendLimits) :
    ∃ e m', MachineStep m (.write id span) e m' := by
  have size := fits.2.1
  simp only [ByteStream.Transfer.Range.footprint] at size
  exact (write_enabled_iff r flow).mpr ⟨open_, s, member, live, notFinished,
    by unfold OffsetRoom at offsets; omega, room_admits free fits⟩

/-- RFC 9000 section 21.7: once the peer acknowledges every written byte, the
stream owns nothing and has room again. -/
theorem acknowledged_restores_write_room (r : Reachable m) (member : m.streams id = some s)
    (live : ¬ SendReset s.send) (all : ∀ i, i < s.sendBytes.length → s.acknowledged i) :
    sendOwners s = [] ∧ room s.sendLimits (sendFootprints s) := by
  have f := reachable_fitted r
  have fs := f.streams id s member
  have none : sendOwners s = [] := by
    rw [sendOwners_live live]
    exact ownedFrom_none s 0 s.writes (fun i _ hi => all i (by rw [← fs.cover]; omega))
  refine ⟨none, ?_⟩
  unfold sendFootprints
  rw [none, fs.limits]
  exact empty_room f.configured.2.2.2.2

/-! ## Receive: what the receiver must buffer -/

/-- RFC 9000 sections 4.1 and 21.7: every byte a stream holds lies in
`[read, read + window)`, so a stream holds at most its window past `read`. -/
theorem stream_window_bound (r : Reachable m) (member : m.streams id = some s) :
    (∀ i b, s.receiveBytes i = some b → i < s.read + m.receiveWindow.toNat) ∧
    Set.ncard {i | s.read ≤ i ∧ (s.receiveBytes i).isSome} ≤ m.receiveWindow.toNat := by
  have fs := (reachable_fitted r).streams id s member
  have sb := (reachable_bounded r).streams id s member
  have inside : ∀ i b, s.receiveBytes i = some b → i < s.read + m.receiveWindow.toNat := by
    intro i b hb
    have := sb.buffered i b hb
    have := sb.highBelow
    have := fs.credit
    rw [fs.window] at this
    omega
  refine ⟨inside, ?_⟩
  have sub : {i | s.read ≤ i ∧ (s.receiveBytes i).isSome} ⊆
      (Finset.Ico s.read (s.read + m.receiveWindow.toNat) : Set Nat) := by
    rintro i ⟨lo, present⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp present
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨lo, inside i b hb⟩
  calc Set.ncard {i | s.read ≤ i ∧ (s.receiveBytes i).isSome}
      ≤ Set.ncard (Finset.Ico s.read (s.read + m.receiveWindow.toNat) : Set Nat) :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = m.receiveWindow.toNat := by
        rw [Set.ncard_coe_finset, Nat.card_Ico]
        omega

/-- RFC 9000 sections 4.1 and 21.7: all streams together hold at most the
connection window past their released offsets. -/
theorem connection_held_bound (r : Reachable m) :
    total m (fun s => Set.ncard {i | released s ≤ i ∧ (s.receiveBytes i).isSome})
      ≤ m.connectionWindow.toNat := by
  have f := reachable_fitted r
  have b := reachable_bounded r
  have per : ∀ s, StreamBounded s →
      Set.ncard {j | released s ≤ j ∧ (s.receiveBytes j).isSome} + released s ≤ s.high := by
    intro s sb
    have relHigh := released_le_high sb
    have sub : {j | released s ≤ j ∧ (s.receiveBytes j).isSome} ⊆
        (Finset.Ico (released s) s.high : Set Nat) := by
      rintro j ⟨lo, present⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp present
      simp only [Finset.coe_Ico, Set.mem_Ico]
      exact ⟨lo, sb.buffered j x hx⟩
    have held := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Nat.card_Ico] at held
    omega
  have key : total m (fun s => Set.ncard {i | released s ≤ i ∧ (s.receiveBytes i).isSome}) +
      total m released ≤ total m (·.high) := by
    rw [← total_add b]
    exact total_le b per
  have hr := b.received
  unfold received at hr
  have connection := f.connection
  omega

/-- No write step without room: the application keeps its range. -/
theorem write_refused {span : ByteStream.Service.Range} (member : m.streams id = some s)
    (full : ¬ WriteRoom s span.footprint) : ¬ ∃ e m', MachineStep m (.write id span) e m' := by
  rintro ⟨e, m', step⟩
  cases step with
  | stream live member' step _ _ _ =>
    cases step with
    | write l n rg room =>
      rw [member] at member'
      obtain rfl := Option.some.inj member'
      exact full room

/-- How a STREAM frame past the window fails: the frame is an error, and
FLOW_CONTROL_ERROR is among its violations (RFC 9000 section 4.1). -/
theorem beyond_window_fails {c : Choice} {offset : Nat} {bytes : List UInt8} {fin : Bool}
    (r : Reachable m) (member : m.streams id = some s)
    (receiving : ¬ (id % 4 ≥ 2 ∧ Local m id = true))
    (beyond : s.read + m.receiveWindow.toNat < offset + bytes.length) :
    (∃ e, receiveFrame c m (.stream id offset bytes fin) = .error e) ∧
      Violation m (.stream id offset bytes fin) .flowControl := by
  have fs := (reachable_fitted r).streams id s member
  have key := (reachable_bounded r).names.keyed id s member
  have excess : s.receiveLimit < offset + bytes.length := by
    have := fs.credit
    rw [fs.window] at this
    omega
  have violation : Violation m (.stream id offset bytes fin) .flowControl := by
    refine .inr (.inl ⟨key.2.1, receiving, .inr ⟨rfl, .inl ?_⟩⟩)
    simp only [target, member, Option.getD_some]
    exact excess
  have notSend : ¬ (id % 4 ≥ 2 ∧ Local m id ≠ false) := by
    rintro ⟨h1, h2⟩
    exact receiving ⟨h1, by simpa using h2⟩
  have prepared : prepare m id false = .ok (m, s, []) := by
    unfold prepare
    rw [ite_eq_right (by omega), ite_eq_right notSend]
    simp [member]
  have failed : ∃ e, receiveFrame c m (.stream id offset bytes fin) = .error e := by
    have active : ¬ RetiredName m id false := by
      rintro ⟨_, _, _, empty⟩
      rw [member] at empty
      cases empty
    simp only [receiveFrame, ite_eq_right active, prepared]
    unfold receiveData
    split_ifs <;> exact ⟨_, rfl⟩
  exact ⟨failed, violation⟩

/-- RFC 9000 section 4.1, the receive refusal point: a STREAM frame reaching
past the window closes the connection (FLOW_CONTROL_ERROR is applicable). -/
theorem beyond_window_closes {c : Choice} {offset : Nat} {bytes : List UInt8} {fin : Bool}
    (r : Reachable m) (live : m.closed = false) (member : m.streams id = some s)
    (receiving : ¬ (id % 4 ≥ 2 ∧ Local m id = true))
    (beyond : s.read + m.receiveWindow.toNat < offset + bytes.length) :
    (input c m (.stream id offset bytes fin)).1.closed = true := by
  obtain ⟨⟨e, he⟩, violation⟩ := beyond_window_fails (c := c) (fin := fin) r member receiving beyond
  exact must_errors_close live he violation (by decide)

/-- A step that changes no stream's emitted offset or charge keeps the
connection send credit. -/
theorem emitted_kept {s t : Stream} (flow : FlowControl m) (member : m.streams s.id = some s)
    (sent : t.emitted = s.emitted) : emitted (replace m s.id t) ≤ m.peerMaxData := by
  unfold emitted
  rw [total_replace_same member sent]
  exact flow.emittedLimit

theorem claimed_kept {s t : Stream} (flow : FlowControl m) (member : m.streams s.id = some s)
    (charged : charge t = charge s) : claimed (replace m s.id t) ≤ m.peerMaxData := by
  unfold claimed
  rw [total_replace_same member charged]
  exact flow.claimedLimit

/-- RFC 9000 sections 4.1 and 4.2: a starved stream can always be given more
credit, up to its window past `read`. -/
theorem stream_extension_enabled (r : Reachable m) (flow : FlowControl m)
    (need : StreamStarved id m) :
    ∃ s v m', m.streams id = some s ∧ s.receiveLimit < v ∧
      MachineStep m (.transmit (.maxStreamData id v)) [.wire (.maxStreamData id v)] m' := by
  obtain ⟨live, s, member, phase, -, starved⟩ := need
  have name : s.id = id := ((reachable_bounded r).names.keyed id s member).1
  subst name
  have positive : 0 < bound := by unfold bound; positivity
  refine ⟨s, min (bound - 1) (s.read + s.receiveWindow.toNat), _, member, starved,
    .stream live member (.advertiseStreamData phase (by omega) (min_le_right _ _))
      (fun _ _ _ h => by cases h)
      (emitted_kept flow member rfl) (claimed_kept flow member rfl)⟩

/-- RFC 9000 sections 4.1 and 4.2: a starved connection can always be given
more credit, up to its window past the released offsets. -/
theorem connection_extension_enabled (need : ConnectionStarved m) :
    ∃ v m', m.receiveMaxData < v ∧
      MachineStep m (.transmit (.maxData v)) [.wire (.maxData v)] m' := by
  obtain ⟨live, starved⟩ := need
  have positive : 0 < bound := by unfold bound; positivity
  exact ⟨_, _, starved, .maxData live (by omega) (min_le_right _ _)⟩

/-- RFC 9000 section 13.3: the current stream limit is always an allowed
advertisement, so its repair stays enabled. -/
theorem stream_limit_resendable (r : Reachable m) (flow : FlowControl m)
    (need : StreamLimitNeeded id m) :
    ∃ s m', m.streams id = some s ∧
      MachineStep m (.transmit (.maxStreamData id s.receiveLimit))
        [.wire (.maxStreamData id s.receiveLimit)] m' := by
  obtain ⟨live, s, member, phase, -⟩ := need
  have fs := (reachable_fitted r).streams id s member
  have sb := (reachable_bounded r).streams id s member
  have name : s.id = id := ((reachable_bounded r).names.keyed id s member).1
  subst name
  refine ⟨s, _, member, .stream live member
    (.advertiseStreamData phase sb.receiveLimitBound fs.credit) (fun _ _ _ h => by cases h)
      (emitted_kept flow member rfl) (claimed_kept flow member rfl)⟩

/-- RFC 9000 section 13.3: the current connection limit is always an allowed
advertisement, so its repair stays enabled. -/
theorem data_limit_resendable (r : Reachable m) (need : DataLimitNeeded m) :
    ∃ m', MachineStep m (.transmit (.maxData m.receiveMaxData))
      [.wire (.maxData m.receiveMaxData)] m' :=
  ⟨_, .maxData need.1 (reachable_bounded r).receiveMaxBound (reachable_fitted r).connection⟩

/-- RFC 9000 section 4.1: no MAX_STREAM_DATA past the stream window. -/
theorem advertise_beyond_window_refused {v : Nat} (member : m.streams id = some s)
    (beyond : s.read + s.receiveWindow.toNat < v) :
    ¬ ∃ e m', MachineStep m (.transmit (.maxStreamData id v)) e m' := by
  rintro ⟨e, m', step⟩
  cases step with
  | stream live member' step _ _ _ =>
    cases step with
    | advertiseStreamData phase range window =>
      rw [member] at member'
      obtain rfl := Option.some.inj member'
      omega

/-- RFC 9000 section 4.1: no MAX_DATA past the connection window. -/
theorem max_data_beyond_window_refused {v : Nat}
    (beyond : total m released + m.connectionWindow.toNat < v) :
    ¬ ∃ e m', MachineStep m (.transmit (.maxData v)) e m' := by
  rintro ⟨e, m', step⟩
  cases step with
  | stream live member step _ _ _ => cases step
  | maxData live range window => omega

#print axioms reachable_fitted
#print axioms send_store_bound
#print axioms unacknowledged_owned
#print axioms unacknowledged_bytes_bound
#print axioms write_enabled_iff
#print axioms room_admits
#print axioms acknowledged_restores_write_room
#print axioms stream_window_bound
#print axioms connection_held_bound
#print axioms beyond_window_closes
#print axioms stream_extension_enabled
#print axioms connection_extension_enabled
#print axioms stream_limit_resendable
#print axioms data_limit_resendable
#print axioms advertise_beyond_window_refused
#print axioms max_data_beyond_window_refused

end

end QuicStreamSpec
