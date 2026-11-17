import Http3EngineSpec

/-!
The decoding table stays within what we advertise. RFC 9204 sections 3.2.1,
3.2.2, 3.2.3 and 4.3.

The peer's encoder instructions are the only input that changes the decoding
table. Its capacity never exceeds the advertised
SETTINGS_QPACK_MAX_TABLE_CAPACITY, its size never exceeds its capacity, and
each entry costs at least thirty-two octets, so the entry count is bounded by
the advertisement too. Entries leave by QPACK's own eviction; no separate
retirement rule is needed. An instruction that fits is always applied: the
refusal is the protocol's own QPACK_ENCODER_STREAM_ERROR.
-/

namespace Http3Engine

/-- The table uses no more than its capacity, and its capacity is within the
advertised maximum. -/
def Table.Within (maximum : Nat) (t : Table) : Prop :=
  t.capacity ≤ maximum ∧ t.size ≤ t.capacity

theorem fitEntries_size (capacity : Nat) (es : List Entry) :
    ((fitEntries capacity es).map Entry.size).sum ≤ capacity := by
  induction es with
  | nil => simp [fitEntries]
  | cons head rest ih =>
    unfold fitEntries
    split
    · assumption
    · exact ih

theorem Table.resize_within {maximum capacity : Nat} (t : Table) (fits : capacity ≤ maximum) :
    (t.resize capacity).Within maximum :=
  ⟨fits, fitEntries_size _ _⟩

theorem Table.insert_within {maximum : Nat} {t : Table} (within : t.Within maximum) (f : FieldLine) :
    (t.insert f).Within maximum :=
  ⟨within.1, fitEntries_size _ _⟩

/-- RFC 9204 sections 3.2.2 and 4.3: every applied encoder instruction keeps
the table within the advertised maximum. -/
theorem applyEncoder_within {staticTable : List FieldLine} {maximum : Nat} {t next : Table}
    {i : EncoderInstr} (within : t.Within maximum)
    (applied : applyEncoder staticTable maximum t i = some next) : next.Within maximum := by
  unfold applyEncoder at applied
  split at applied
  · cases applied
  · cases i with
    | setCapacity n =>
      simp only at applied
      split at applied
      · cases applied; exact Table.resize_within t ‹_›
      · cases applied
    | insertNameRef r value =>
      simp only [bind, Option.bind] at applied
      split at applied
      · cases applied
      · simp only at applied
        split at applied
        · cases applied; exact Table.insert_within within _
        · cases applied
    | insertLiteral «name» value =>
      simp only at applied
      split at applied
      · cases applied; exact Table.insert_within within _
      · cases applied
    | duplicate r =>
      simp only [bind, Option.bind] at applied
      split at applied
      · cases applied
      · simp only at applied
        split at applied
        · cases applied; exact Table.insert_within within _
        · cases applied

/-- The peer's encoder stream is the refusal point. Whatever instruction
arrives, the decoding table afterwards is within the advertisement. -/
theorem receiveEncoder_within (c : Config) (s : Connection) (id : Nat) (i : EncoderInstr)
    (within : s.qpack.decoding.Within (settingsValues c.localSettings).table) :
    (receiveEncoder c s id i).qpack.decoding.Within (settingsValues c.localSettings).table := by
  unfold receiveEncoder
  split
  · exact within
  · split
    · exact within
    · rename_i next applied
      exact applyEncoder_within within applied

/-- Each entry accounts for at least thirty-two octets (RFC 9204 section
3.2.1), so the advertisement also bounds the number of entries. -/
theorem Table.entries_bound {maximum : Nat} {t : Table} (within : t.Within maximum) :
    32 * t.entries.length ≤ maximum := by
  have each : ∀ es : List Entry, 32 * es.length ≤ (es.map Entry.size).sum := by
    intro es
    induction es with
    | nil => simp
    | cons head rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Entry.size]
      omega
  exact (each t.entries).trans (within.2.trans within.1)

/-- The table starts empty with capacity zero. -/
theorem initial_decoding_within (c : Config) (n : Negotiated) (maximum : Nat) :
    (initial c n).qpack.decoding.Within maximum := by
  simp [initial, Table.Within, Table.size]

#print axioms receiveEncoder_within
#print axioms Table.entries_bound

end Http3Engine
