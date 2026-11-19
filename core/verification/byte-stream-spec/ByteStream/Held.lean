module

public import ByteStream.ReceiveBuffer

@[expose] public section

/-!
# Held bytes without fixed slots

`ReceiveBuffer` keeps out-of-order bytes in a fixed ring of slots. Some
receivers keep them in sparse storage instead: QUIC streams as a map from
stream offset to byte (RFC 9000 section 2.2), TCP and MPTCP as a list of
held entries keyed by sequence position or data sequence number (RFC 9293
section 3.10.7.4, RFC 8684 section 3.3). The kernel is the same in each:
the first copy of a byte wins, a repeated copy changes nothing, and the
reader may take the bytes from a start position up to the first gap.

* `Sparse.store` is the first-copy-wins write into a map from offset to
  byte; `ReceiveBuffer.store` is that write restricted to the ring's window
  (`ReceiveBuffer.get_store_sparse`).
* `Held.retain` is the same write into a list of keyed entries, `Held.lookup`
  reads one back (`Held.lookup_retain`), and `Held.advance` finds the end of
  the contiguous run of held keys from a start (`Held.advance_spec`).

Which bytes a protocol admits at all (its window, its capacity, FIN and SYN
in TCP sequence space, the final size of a QUIC stream) is the protocol's
own rule and stays in its spec. So does delivery: ordered or, for QUIC,
optionally unordered (RFC 9000 section 2.2).
-/

namespace ByteStream

variable {α : Type}

/-! ## A map from offset to byte -/

namespace Sparse

/-- Write a segment into sparse storage: an offset already holding a byte
keeps it; an empty offset the segment carries takes the segment's byte. RFC
9000 section 2.2: "Data that has already been received can be discarded";
RFC 9293 section 3.10.7.4: "only the new parts are processed"; RFC 8684
section 3.3.6: "a receiver will ignore these retransmissions". -/
def store (old : Nat → Option α) (s : OffsetData α) : Nat → Option α :=
  fun p => match old p with
    | some x => some x
    | none => s.get p

/-- The segment carries a byte the storage holds, with a different value.
RFC 9000 section 2.2: data at a given offset MUST NOT change; a receiver
MAY treat a change as a PROTOCOL_VIOLATION. -/
def Conflicts (old : Nat → Option α) (s : OffsetData α) : Prop :=
  ∃ p x y, old p = some x ∧ s.get p = some y ∧ x ≠ y

theorem store_of_some {old : Nat → Option α} {p : Nat} {x : α} (s : OffsetData α)
    (h : old p = some x) : store old s p = some x := by
  simp [store, h]

theorem store_of_none {old : Nat → Option α} {p : Nat} (s : OffsetData α)
    (h : old p = none) : store old s p = s.get p := by
  simp [store, h]

/-- An offset is held after the store exactly when it was held before or the
segment carries it. -/
theorem store_isSome (old : Nat → Option α) (s : OffsetData α) (p : Nat) :
    (store old s p).isSome ↔ (old p).isSome ∨ (s.get p).isSome := by
  unfold store
  cases old p <;> simp

/-- A segment that agrees with what is held (an ordinary retransmission)
leaves every byte it carries in place. -/
theorem store_of_not_conflicts {old : Nat → Option α} {s : OffsetData α}
    (h : ¬ Conflicts old s) {p : Nat} {y : α} (hy : s.get p = some y) :
    store old s p = some y := by
  unfold store
  cases hp : old p with
  | none => exact hy
  | some x =>
    simp only [Option.some.injEq]
    exact Classical.byContradiction fun ne => h ⟨p, x, y, hp, hy, ne⟩

/-- Storage that holds only bytes of the stream `f`, written with segments of
the same stream, still holds only bytes of `f`. -/
theorem store_agrees {f : Nat → α} {old : Nat → Option α} {s : OffsetData α}
    (hold : ∀ p x, old p = some x → x = f p) (hs : s.Agrees f) :
    ∀ p x, store old s p = some x → x = f p := by
  intro p x h
  unfold store at h
  cases hp : old p with
  | none => rw [hp] at h; exact hs p x h
  | some y => rw [hp] at h; cases h; exact hold p _ hp

end Sparse

/-- The fixed ring is sparse storage restricted to its window: storing a
segment in the ring is the sparse store of the part of the segment inside
`[base, rightEdge)`. -/
theorem ReceiveBuffer.get_store_sparse (b : ReceiveBuffer α) (s : OffsetData α) :
    (b.store s).get = Sparse.store b.get (s.trim b.base b.rightEdge) := by
  funext p
  rw [ReceiveBuffer.get_store, Sparse.store, OffsetData.get_trim]
  cases b.get p <;> rfl

/-- The ring's conflict check is the sparse one on what the ring holds. -/
theorem ReceiveBuffer.conflicts_sparse (b : ReceiveBuffer α) (s : OffsetData α) :
    b.Conflicts s ↔ Sparse.Conflicts b.get s := Iff.rfl

/-! ## A list of keyed entries -/


namespace Held

variable {β κ : Type} [BEq κ]

/-- Some held entry has key `k`. -/
def Has (key : β → κ) (held : List β) (k : κ) : Bool := held.any (fun e => key e == k)

/-- The first held entry with key `k`. -/
def lookup (key : β → κ) (held : List β) (k : κ) : Option β := held.find? (fun e => key e == k)

/-- Keep `x` unless an entry with its key is already held: the first copy
wins. RFC 9293 section 3.10.7.4 and RFC 8684 section 3.3.1. -/
def retain (key : β → κ) (held : List β) (x : β) : List β :=
  if Has key held (key x) then held else held ++ [x]

/-- `succ` applied `n` times. -/
def iter (succ : κ → κ) : Nat → κ → κ
  | 0, k => k
  | n + 1, k => iter succ n (succ k)

/-- From `start`, step with `succ` while the key is held, at most `fuel`
steps: the first key not held, which is where the contiguous run ends. RFC
9293 section 3.10.7.4, seventh step (RCV.NXT advances over the data
accepted); RFC 8684 section 3.3.2 (the cumulative DATA_ACK). -/
def advance (key : β → κ) (succ : κ → κ) : Nat → List β → κ → κ
  | 0, _, start => start
  | fuel + 1, held, start =>
    if Has key held start then advance key succ fuel held (succ start) else start

theorem retain_of_has {key : β → κ} {held : List β} {x : β} (h : Has key held (key x) = true) :
    retain key held x = held := by
  simp [retain, h]

theorem retain_of_not_has {key : β → κ} {held : List β} {x : β} (h : Has key held (key x) = false) :
    retain key held x = held ++ [x] := by
  simp [retain, h]

theorem length_retain_le (key : β → κ) (held : List β) (x : β) :
    (retain key held x).length ≤ held.length + 1 := by
  unfold retain
  split
  · omega
  · simp

theorem mem_retain {key : β → κ} {held : List β} {x e : β} (h : e ∈ retain key held x) :
    e ∈ held ∨ e = x := by
  unfold retain at h
  split at h
  · exact Or.inl h
  · simpa using h

/-- `advance` stops after `n` steps, at most `fuel`: every key it stepped over
is held, and it stopped early only at a key that is not held. -/
theorem advance_spec (key : β → κ) (succ : κ → κ) :
    ∀ (fuel : Nat) (held : List β) (start : κ), ∃ n ≤ fuel,
      advance key succ fuel held start = iter succ n start ∧
      (∀ i < n, Has key held (iter succ i start) = true) ∧
      (n < fuel → Has key held (iter succ n start) = false)
  | 0, _, start => ⟨0, Nat.le_refl 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun h => absurd h (Nat.lt_irrefl 0)⟩
  | fuel + 1, held, start => by
    unfold advance
    cases hs : Has key held start with
    | false =>
      exact ⟨0, Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => hs⟩
    | true =>
      obtain ⟨n, le, eq, run, stop⟩ := advance_spec key succ fuel held (succ start)
      refine ⟨n + 1, Nat.succ_le_succ le, ?_, ?_, ?_⟩
      · simpa [iter] using eq
      · intro i hi
        cases i with
        | zero => exact hs
        | succ i => simpa [iter] using run i (by omega)
      · intro hn
        simpa [iter] using stop (by omega)

/-- `advance` reads only the keys it steps over: two lists that agree on
whether each of those keys is held give the same result. -/
theorem advance_congr (key : β → κ) (succ : κ → κ) :
    ∀ (fuel : Nat) (l₁ l₂ : List β) (start : κ),
      (∀ i < fuel, Has key l₁ (iter succ i start) = Has key l₂ (iter succ i start)) →
      advance key succ fuel l₁ start = advance key succ fuel l₂ start
  | 0, _, _, _, _ => rfl
  | fuel + 1, l₁, l₂, start, h => by
    unfold advance
    have first : Has key l₁ start = Has key l₂ start := h 0 (Nat.succ_pos _)
    rw [first]
    split
    · exact advance_congr key succ fuel l₁ l₂ (succ start) fun i hi => by
        simpa [iter] using h (i + 1) (by omega)
    · rfl

theorem iter_succ_nat (n start : Nat) : iter (· + 1) n start = start + n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [iter, ih]; omega

theorem iter_succ_int (n : Nat) (start : Int) : iter (· + 1) n start = start + n := by
  induction n generalizing start with
  | zero => simp [iter]
  | succ n ih => simp only [iter, ih]; omega

variable [LawfulBEq κ]

theorem has_iff (key : β → κ) (held : List β) (k : κ) :
    Has key held k = true ↔ ∃ e ∈ held, key e = k := by
  simp [Has]

theorem has_retain (key : β → κ) (held : List β) (x : β) (k : κ) :
    Has key (retain key held x) k = true ↔ Has key held k = true ∨ key x = k := by
  unfold retain
  split
  · rename_i hx
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact hx
  · simp [Has]

/-- The first copy wins: an entry already held at a key stays the one found,
and `x` is found at its key only when none was held there. -/
theorem lookup_retain (key : β → κ) (held : List β) (x : β) (k : κ) :
    lookup key (retain key held x) k =
      match lookup key held k with
      | some e => some e
      | none => if key x == k then some x else none := by
  unfold retain lookup
  split
  · rename_i hx
    cases hl : held.find? (fun e => key e == k) with
    | some e => rfl
    | none =>
      cases same : key x == k with
      | false => rfl
      | true =>
        have eq : key x = k := by simpa using same
        obtain ⟨e, mem, ek⟩ := (has_iff key held (key x)).mp hx
        have := List.find?_eq_none.mp hl e mem
        simp [ek, eq] at this
  · rw [List.find?_append]
    cases held.find? (fun e => key e == k) with
    | some e => rfl
    | none => cases same : key x == k <;> simp [same]

/-- Retaining keeps the held keys distinct. -/
theorem nodup_retain {key : β → κ} {held : List β} (x : β) (h : (held.map key).Nodup) :
    ((retain key held x).map key).Nodup := by
  unfold retain
  split
  · exact h
  · rename_i hx
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro same
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp ha
    have : Has key held (key x) = true := (has_iff key held (key x)).mpr ⟨e, mem, same⟩
    simp [this] at hx

/-- Removing the entries at one key leaves whether every other key is held. -/
theorem has_filter_ne (key : β → κ) (held : List β) {k k' : κ} (ne : k' ≠ k) :
    Has key (held.filter (fun e => key e != k)) k' = Has key held k' := by
  apply Bool.eq_iff_iff.mpr
  simp only [has_iff, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨e, ⟨mem, _⟩, rfl⟩; exact ⟨e, mem, rfl⟩
  · rintro ⟨e, mem, rfl⟩; exact ⟨e, ⟨mem, ne⟩, rfl⟩

#print axioms Sparse.store_of_not_conflicts
#print axioms lookup_retain
#print axioms nodup_retain
#print axioms advance_spec
#print axioms advance_congr

end Held

end ByteStream
