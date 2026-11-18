import QuicStreamsMemory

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

end

end QuicStreamSpec
