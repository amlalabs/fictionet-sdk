import Http3EngineSpec.Memory

/-!
The encoder-stream reader's cap at 2^64 - 1 (`Adapter.encoderLimits`) changes
no outcome. RFC 9204 section 4.3.1 makes a Set Dynamic Table Capacity past the
advertised maximum a QPACK_ENCODER_STREAM_ERROR, and section 4.3.4 does the
same for a Duplicate of an entry the table does not hold. An instruction whose
integer is 2^64 or more is read as `.malformed id ⟨.encoderStream,
.connection⟩` (`readNext`), and that fault gives the same connection as the
spec's `receiveEncoder` on the instruction the uncapped reader would deliver
(`encoder_limits_read`), on the peer's encoder stream with an advertised table
below 2^64 and the decoder table within it (`Memory.DecoderWithin`, which
every run keeps: `Memory.initial_run_decoderWithin`).
-/

namespace Http3Engine.Interface

/-- The encoder-stream limits before the cap: `Adapter.encoderLimits` is these
with the Set Dynamic Table Capacity and Duplicate integers stopped at
2^64 - 1. -/
abbrev Adapter.encoderLimitsUncapped (a : Adapter) (c : Config) : Qpack.Limits :=
  a.limits.withStringBudget (30 * (settingsValues c.localSettings).table + 7)

theorem encoderLimits_octets (a : Adapter) (c : Config) (u : Qpack.IntUse) :
    (a.encoderLimits c).maxOctets u = (a.encoderLimitsUncapped c).maxOctets u := rfl

theorem encoderLimits_capacity (a : Adapter) (c : Config) :
    (a.encoderLimits c).maxValue .capacity = min ((a.encoderLimitsUncapped c).maxValue .capacity) (2 ^ 64 - 1) :=
  rfl

theorem encoderLimits_duplicate (a : Adapter) (c : Config) :
    (a.encoderLimits c).maxValue .duplicateIndex =
      min ((a.encoderLimitsUncapped c).maxValue .duplicateIndex) (2 ^ 64 - 1) :=
  rfl

/-- A continued integer that one reader takes past a second reader's value
limit is `overLimit` for the second. -/
theorem readIntCont_capped (hi lo : Qpack.Limits) (u : Qpack.IntUse) :
    ∀ (bs : Bytes) (acc m count v : Nat) (rest : Bytes),
      Qpack.readIntCont hi u acc m count bs = .ok (v, rest) → lo.maxValue u < v →
      Qpack.readIntCont lo u acc m count bs = .error .overLimit := by
  intro bs
  induction bs with
  | nil => intro acc m count v rest h; simp [Qpack.readIntCont_nil] at h
  | cons b bs ih =>
    intro acc m count v rest h big
    rw [Qpack.readIntCont_cons] at h ⊢
    dsimp only at h ⊢
    by_cases over : count + 1 > hi.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > hi.maxValue u
    · rw [ite_eq_left over] at h; cases h
    · rw [ite_eq_right over] at h
      by_cases low : count + 1 > lo.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > lo.maxValue u
      · rw [ite_eq_left low]
      · rw [ite_eq_right low]
        by_cases flag : b.toNat ≥ 128
        · rw [ite_eq_left flag] at h ⊢
          exact ih _ _ _ _ _ h big
        · rw [ite_eq_right flag] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          omega

/-- The same for a prefixed integer with a prefix of at most eight bits. -/
theorem readInt_capped (hi lo : Qpack.Limits) (u : Qpack.IntUse)
    {n : Nat}
    (wide : n ≤ 8) (b0 : UInt8) (rest : Bytes) {v : Nat} {r : Bytes}
    (h : Qpack.readInt hi u n b0 rest = .ok (v, r)) (big : lo.maxValue u < v) :
    Qpack.readInt lo u n b0 rest = .error .overLimit := by
  unfold Qpack.readInt at h ⊢
  dsimp only at h ⊢
  by_cases small : b0.toNat % 2 ^ n < 2 ^ n - 1
  · rw [ite_eq_left small] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have power : 2 ^ n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) wide
    have floor := lo.value_floor u
    omega
  · rw [ite_eq_right small] at h ⊢
    exact readIntCont_capped hi lo u _ _ _ _ _ _ h big

/-- An instruction outside the machine domain that the uncapped reader
delivers is `overLimit` for the capped one. -/
theorem encoder_capped_fails (a : Adapter) (c : Config) {bytes rest : Bytes} {i : EncoderInstr}
    (parsed : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) bytes = .ok (i, rest))
    (outside : ¬ EncoderInDomain i) :
    ∃ b bs, bytes = b :: bs ∧ Qpack.parseEncoderInstr (a.encoderLimits c) (b :: bs) = .error .overLimit := by
  cases bytes with
  | nil => simp [Qpack.parseEncoderInstr] at parsed
  | cons b bs =>
    refine ⟨b, bs, rfl, ?_⟩
    unfold Qpack.parseEncoderInstr at parsed ⊢
    dsimp only at parsed ⊢
    by_cases h80 : b.toNat ≥ 0x80
    · rw [ite_eq_left h80] at parsed
      exfalso
      repeat' split at parsed
      all_goals first | cases parsed; done | (cases parsed; exact outside trivial)
    · rw [ite_eq_right h80] at parsed ⊢
      by_cases h40 : b.toNat ≥ 0x40
      · rw [ite_eq_left h40] at parsed
        exfalso
        repeat' split at parsed
        all_goals first | cases parsed; done | (cases parsed; exact outside trivial)
      · rw [ite_eq_right h40] at parsed ⊢
        by_cases h20 : b.toNat ≥ 0x20
        · rw [ite_eq_left h20] at parsed ⊢
          split at parsed
          · cases parsed
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at parsed
            obtain ⟨rfl, -⟩ := parsed
            have cap := encoderLimits_capacity a c
            have big : (a.encoderLimits c).maxValue .capacity < v := by
              simp only [EncoderInDomain] at outside; omega
            rw [readInt_capped _ _ _ (by decide) _ _ hr big]
        · rw [ite_eq_right h20] at parsed ⊢
          split at parsed
          · cases parsed
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at parsed
            obtain ⟨rfl, -⟩ := parsed
            have cap := encoderLimits_duplicate a c
            have big : (a.encoderLimits c).maxValue .duplicateIndex < v := by
              simp only [EncoderInDomain] at outside; omega
            rw [readInt_capped _ _ _ (by decide) _ _ hr big]

/-- RFC 9204 sections 4.3.1 and 4.3.4: with an advertised maximum below 2^64
and a table of fewer than 2^64 entries, an instruction outside the machine
domain is refused by the table. -/
theorem applyEncoder_outside {staticTable : List FieldLine} {maximum : Nat} {t : Table} {i : EncoderInstr}
    (small : maximum < 2 ^ 64) (entries : t.entries.length < 2 ^ 64) (outside : ¬ EncoderInDomain i) :
    applyEncoder staticTable maximum t i = none := by
  cases i with
  | setCapacity n =>
    simp only [EncoderInDomain] at outside
    unfold applyEncoder
    split
    · rfl
    · have : ¬ n ≤ maximum := by omega
      simp [this]
  | duplicate r =>
    simp only [EncoderInDomain] at outside
    have none_ : t.entries.reverse[r]? = none := List.getElem?_eq_none (by simp; omega)
    unfold applyEncoder
    split
    · rfl
    · simp [nameReference, none_]
  | insertNameRef => exact absurd trivial outside
  | insertLiteral => exact absurd trivial outside

/-- The cap is exact. On the peer's encoder stream, an instruction the
uncapped reader delivers with an integer of 2^64 or more is read as
`.malformed id ⟨.encoderStream, .connection⟩`, and that fault gives the
connection `receiveEncoder` gives for the instruction: QPACK_ENCODER_STREAM_ERROR. -/
theorem encoder_limits_read {a : Adapter} {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .encoder)
    (routed : s.peerEncoder = some id) (table : (settingsValues c.localSettings).table < 2 ^ 64)
    (within : Memory.DecoderWithin c s) {bytes rest : Bytes} {i : EncoderInstr}
    (parsed : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) bytes = .ok (i, rest))
    (outside : ¬ EncoderInDomain i) (escalate : Bool) :
    readNext a c s id bytes = .input (.malformed id ⟨.encoderStream, .connection⟩) [] ∧
      faultResult c s id ⟨.encoderStream, .connection⟩ escalate = receiveEncoder c s id i := by
  obtain ⟨b, bs, rfl, capped⟩ := encoder_capped_fails a c parsed outside
  refine ⟨by simp [readNext, found, reading, typed, capped], ?_⟩
  have bound := Table.entries_bound within.2
  have refused := applyEncoder_outside (staticTable := c.staticTable) (t := s.qpack.decoding) table
    (by omega) outside
  simp [faultResult, receiveEncoder, routed, refused]

end Http3Engine.Interface

#print axioms Http3Engine.Interface.encoder_limits_read
