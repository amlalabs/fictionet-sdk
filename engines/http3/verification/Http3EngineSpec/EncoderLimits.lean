import Http3EngineSpec.Memory
import Http3EngineSpec.Instructions

/-!
The encoder-stream reader's cap at 2^64 - 1 (`Adapter.encoderLimits`) changes
no outcome on octets that complete to an instruction, and one outcome
otherwise (below). RFC 9204 section 4.3.1 makes a Set Dynamic Table Capacity past the
advertised maximum a QPACK_ENCODER_STREAM_ERROR, and section 4.3.4 does the
same for a Duplicate of an entry the table does not hold. An instruction whose
integer is 2^64 or more is read as `.malformed id ⟨.encoderStream,
.connection⟩` (`readNext`), and that fault gives the same connection as the
spec's `receiveEncoder` on the instruction the uncapped reader would deliver
(`encoder_limits_read`), on the peer's encoder stream with an advertised table
below 2^64 and the decoder table within it (`Memory.DecoderWithin`, which
every run keeps: `Memory.initial_run_decoderWithin`). On octets that end
inside such an integer, the capped reader fails at once while the uncapped
one asks for more; every completion is then outside the domain
(`encoder_limits_truncated`), so the early fault is `receiveEncoder`'s for
whichever instruction the octets complete to
(`encoder_limits_truncated_read`). `encoder_limits_truncated_cases` lists
every outcome of the uncapped reader on those octets and any continuation:
it waits, it reads the same encoder-stream error, or it delivers such an
instruction. Where it waits and the stream then ends inside the integer, the
uncapped reader's end is H3_CLOSED_CRITICAL_STREAM (`encoder_limits_end`)
while the capped reader has already raised QPACK_ENCODER_STREAM_ERROR. That
is the one accepted difference, which RFC 7541 section 5.1 permits (an
integer past the decoder's limit is a decoding error). The examples at the
end, with reader limits wider than 64 bits, show each set of hypotheses and
each outcome holds.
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

/-! ## Octets that end inside an integer

The capped reader checks the value at each continuation octet, so on octets
that end inside a Set Dynamic Table Capacity or Duplicate integer already past
2^64 - 1 it fails with `overLimit` while the uncapped reader still asks for
more (`truncated`). Every completion of those octets is then an instruction
outside the machine domain (`encoder_limits_truncated`), so the early
connection error is the one `receiveEncoder` gives for whichever instruction
the octets complete to (`encoder_limits_truncated_read`). -/

/-- A continued integer is at least what it has accumulated. -/
theorem readIntCont_ge (lim : Qpack.Limits) (u : Qpack.IntUse) :
    ∀ (bs : Bytes) (acc m count v : Nat) (rest : Bytes),
      Qpack.readIntCont lim u acc m count bs = .ok (v, rest) → acc ≤ v := by
  intro bs
  induction bs with
  | nil => intro acc m count v rest h; simp [Qpack.readIntCont_nil] at h
  | cons b bs ih =>
    intro acc m count v rest h
    rw [Qpack.readIntCont_cons] at h
    dsimp only at h
    by_cases over : count + 1 > lim.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > lim.maxValue u
    · rw [ite_eq_left over] at h; cases h
    · rw [ite_eq_right over] at h
      by_cases flag : b.toNat ≥ 128
      · rw [ite_eq_left flag] at h
        have := ih _ _ _ _ _ h
        omega
      · rw [ite_eq_right flag] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        omega

/-- Octets on which one reader asks for more and a second, with the same
octet limit, is over its value limit: every completion the first reader
delivers is past the second's value limit. -/
theorem readIntCont_truncated (hi lo : Qpack.Limits) (u : Qpack.IntUse)
    (octets : lo.maxOctets u = hi.maxOctets u) :
    ∀ (bs : Bytes) (acc m count : Nat),
      Qpack.readIntCont hi u acc m count bs = .error .truncated →
      Qpack.readIntCont lo u acc m count bs = .error .overLimit →
      ∀ (more : Bytes) (v : Nat) (rest : Bytes),
        Qpack.readIntCont hi u acc m count (bs ++ more) = .ok (v, rest) → lo.maxValue u < v := by
  intro bs
  induction bs with
  | nil => intro acc m count _ hl; simp [Qpack.readIntCont_nil] at hl
  | cons b bs ih =>
    intro acc m count hh hl more v rest hp
    rw [List.cons_append] at hp
    rw [Qpack.readIntCont_cons] at hh hl hp
    dsimp only at hh hl hp
    by_cases overH : count + 1 > hi.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > hi.maxValue u
    · rw [ite_eq_left overH] at hh; cases hh
    · rw [ite_eq_right overH] at hh hp
      by_cases flag : b.toNat ≥ 128
      · rw [ite_eq_left flag] at hh hp
        by_cases overL : count + 1 > lo.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > lo.maxValue u
        · have big : acc + b.toNat % 128 * 2 ^ m > lo.maxValue u := by omega
          have := readIntCont_ge hi u _ _ _ _ _ _ hp
          omega
        · rw [ite_eq_right overL, ite_eq_left flag] at hl
          exact ih _ _ _ hh hl more v rest hp
      · rw [ite_eq_right flag] at hh; cases hh

/-- The same for a prefixed integer. -/
theorem readInt_truncated (hi lo : Qpack.Limits) (u : Qpack.IntUse) (octets : lo.maxOctets u = hi.maxOctets u)
    {n : Nat} {b0 : UInt8} {bs : Bytes} (hh : Qpack.readInt hi u n b0 bs = .error .truncated)
    (hl : Qpack.readInt lo u n b0 bs = .error .overLimit) {more : Bytes} {v : Nat} {rest : Bytes}
    (hp : Qpack.readInt hi u n b0 (bs ++ more) = .ok (v, rest)) : lo.maxValue u < v := by
  unfold Qpack.readInt at hh hl hp
  dsimp only at hh hl hp
  by_cases small : b0.toNat % 2 ^ n < 2 ^ n - 1
  · rw [ite_eq_left small] at hh; cases hh
  · rw [ite_eq_right small] at hh hl hp
    exact readIntCont_truncated hi lo u octets _ _ _ _ hh hl more v rest hp

/-- Readers with the same limits for a use read its integers the same. -/
theorem readInt_congr {lo hi : Qpack.Limits} {u : Qpack.IntUse} (value : lo.maxValue u = hi.maxValue u)
    (octets : lo.maxOctets u = hi.maxOctets u) (n : Nat) (b0 : UInt8) (bs : Bytes) :
    Qpack.readInt lo u n b0 bs = Qpack.readInt hi u n b0 bs := by
  unfold Qpack.readInt Qpack.readIntCont Qpack.Limits.forUse
  rw [value, octets]

theorem readStr_congr {lo hi : Qpack.Limits} (value : lo.maxValue .stringLength = hi.maxValue .stringLength)
    (octets : lo.maxOctets .stringLength = hi.maxOctets .stringLength)
    (length : lo.maxStringLength = hi.maxStringLength) (N : Nat) (b0 : UInt8) (bs : Bytes) :
    Qpack.readStr lo N b0 bs = Qpack.readStr hi N b0 bs := by
  unfold Qpack.readStr
  rw [readInt_congr value octets, length]

theorem readStr8_congr {lo hi : Qpack.Limits} (value : lo.maxValue .stringLength = hi.maxValue .stringLength)
    (octets : lo.maxOctets .stringLength = hi.maxOctets .stringLength)
    (length : lo.maxStringLength = hi.maxStringLength) (bs : Bytes) :
    Qpack.readStr8 lo bs = Qpack.readStr8 hi bs := by
  cases bs with
  | nil => rfl
  | cons b bs => exact readStr_congr value octets length 8 b bs

/-- RFC 9204 sections 4.3.1 and 4.3.4. Octets that the capped reader refuses
as `overLimit` while the uncapped reader asks for more end inside a Set
Dynamic Table Capacity or Duplicate integer already past 2^64 - 1: every
instruction the uncapped reader delivers from them and further octets is
outside the machine domain. The two inserts read the same under both limits,
so they never reach here. -/
theorem encoder_limits_truncated (a : Adapter) (c : Config) {bytes : Bytes}
    (capped : Qpack.parseEncoderInstr (a.encoderLimits c) bytes = .error .overLimit)
    (truncated : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) bytes = .error .truncated)
    {more rest : Bytes} {i : EncoderInstr}
    (parsed : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) (bytes ++ more) = .ok (i, rest)) :
    ¬ EncoderInDomain i := by
  cases bytes with
  | nil => simp [Qpack.parseEncoderInstr] at capped
  | cons b bs =>
    rw [List.cons_append] at parsed
    have nameValue : (a.encoderLimits c).maxValue .nameIndex = (a.encoderLimitsUncapped c).maxValue .nameIndex :=
      rfl
    have nameOctets := encoderLimits_octets a c .nameIndex
    have strValue : (a.encoderLimits c).maxValue .stringLength =
        (a.encoderLimitsUncapped c).maxValue .stringLength := rfl
    have strOctets := encoderLimits_octets a c .stringLength
    have strLength : (a.encoderLimits c).maxStringLength = (a.encoderLimitsUncapped c).maxStringLength := rfl
    unfold Qpack.parseEncoderInstr at capped truncated parsed
    dsimp only at capped truncated parsed
    by_cases h80 : b.toNat ≥ 0x80
    · rw [ite_eq_left h80] at capped truncated
      simp only [readInt_congr nameValue nameOctets, readStr8_congr strValue strOctets strLength] at capped
      rw [capped] at truncated; cases truncated
    · rw [ite_eq_right h80] at capped truncated parsed
      by_cases h40 : b.toNat ≥ 0x40
      · rw [ite_eq_left h40] at capped truncated
        simp only [readStr_congr strValue strOctets strLength, readStr8_congr strValue strOctets strLength] at capped
        rw [capped] at truncated; cases truncated
      · rw [ite_eq_right h40] at capped truncated parsed
        by_cases h20 : b.toNat ≥ 0x20
        · rw [ite_eq_left h20] at capped truncated parsed
          have hc : Qpack.readInt (a.encoderLimits c) .capacity 5 b bs = .error .overLimit := by
            split at capped
            · rename_i e he; cases capped; exact he
            · cases capped
          have ht : Qpack.readInt (a.encoderLimitsUncapped c) .capacity 5 b bs = .error .truncated := by
            split at truncated
            · rename_i e he; cases truncated; exact he
            · cases truncated
          split at parsed
          · cases parsed
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at parsed
            obtain ⟨rfl, -⟩ := parsed
            have big := readInt_truncated _ _ _ (encoderLimits_octets a c .capacity) ht hc hr
            have le := readInt_le _ _ (by decide) _ _ hr
            have cap := encoderLimits_capacity a c
            simp only [EncoderInDomain]
            omega
        · rw [ite_eq_right h20] at capped truncated parsed
          have hc : Qpack.readInt (a.encoderLimits c) .duplicateIndex 5 b bs = .error .overLimit := by
            split at capped
            · rename_i e he; cases capped; exact he
            · cases capped
          have ht : Qpack.readInt (a.encoderLimitsUncapped c) .duplicateIndex 5 b bs = .error .truncated := by
            split at truncated
            · rename_i e he; cases truncated; exact he
            · cases truncated
          split at parsed
          · cases parsed
          · rename_i v r hr
            simp only [Except.ok.injEq, Prod.mk.injEq] at parsed
            obtain ⟨rfl, -⟩ := parsed
            have big := readInt_truncated _ _ _ (encoderLimits_octets a c .duplicateIndex) ht hc hr
            have le := readInt_le _ _ (by decide) _ _ hr
            have cap := encoderLimits_duplicate a c
            simp only [EncoderInDomain]
            omega

/-- On the peer's encoder stream, such octets are read as
`.malformed id ⟨.encoderStream, .connection⟩` at once, and that fault gives
the connection `receiveEncoder` gives for every instruction the octets
complete to: QPACK_ENCODER_STREAM_ERROR, raised earlier. -/
theorem encoder_limits_truncated_read {a : Adapter} {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .encoder)
    (routed : s.peerEncoder = some id) (table : (settingsValues c.localSettings).table < 2 ^ 64)
    (within : Memory.DecoderWithin c s) {bytes : Bytes}
    (capped : Qpack.parseEncoderInstr (a.encoderLimits c) bytes = .error .overLimit)
    (truncated : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) bytes = .error .truncated)
    (escalate : Bool) :
    readNext a c s id bytes = .input (.malformed id ⟨.encoderStream, .connection⟩) [] ∧
      ∀ (more rest : Bytes) (i : EncoderInstr),
        Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) (bytes ++ more) = .ok (i, rest) →
        faultResult c s id ⟨.encoderStream, .connection⟩ escalate = receiveEncoder c s id i := by
  refine ⟨?_, fun more rest i parsed => ?_⟩
  · cases bytes with
    | nil => simp [Qpack.parseEncoderInstr] at capped
    | cons b bs => simp [readNext, found, reading, typed, capped]
  · have outside := encoder_limits_truncated a c capped truncated parsed
    have bound := Table.entries_bound within.2
    have refused := applyEncoder_outside (staticTable := c.staticTable) (t := s.qpack.decoding) table
      (by omega) outside
    simp [faultResult, receiveEncoder, routed, refused]

/-- What `readNext` makes of an encoder-stream parse. -/
def encoderOutcome (id : Nat) : Except Qpack.Fail (EncoderInstr × Bytes) → Read
  | .ok (i, rest) => .input (.encoder id i) rest
  | .error .truncated => .more
  | .error _ => .input (.malformed id ⟨.encoderStream, .connection⟩) []

/-- The encoder-stream branch of `readNext`, over any reader limits. -/
def encoderRead (lim : Qpack.Limits) (id : Nat) : Bytes → Read
  | [] => .more
  | b :: bs => encoderOutcome id (Qpack.parseEncoderInstr lim (b :: bs))

/-- On an encoder stream still being read, `readNext` is `encoderRead` with
the capped limits. -/
theorem readNext_encoder {a : Adapter} {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .encoder)
    (bytes : Bytes) : readNext a c s id bytes = encoderRead (a.encoderLimits c) id bytes := by
  cases bytes with
  | nil => simp [readNext, encoderRead, found, reading]
  | cons b bs =>
    simp only [readNext, encoderRead, found, reading, typed, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h : Qpack.parseEncoderInstr (a.encoderLimits c) (b :: bs) with
    | ok v => obtain ⟨i, rest⟩ := v; rfl
    | error e => cases e <;> rfl

/-- Every outcome of the uncapped reader on such octets and any continuation
`more`, next to the capped reader's connection error on the octets alone:
- the uncapped reader still waits (`.more`): the stream may stay open, or
  end inside the integer (`encoder_limits_end`);
- it reads the same `.malformed id ⟨.encoderStream, .connection⟩` input;
- it delivers an instruction outside the machine domain, for which
  `receiveEncoder` gives the capped reader's connection
  (`encoder_limits_truncated_read`). -/
theorem encoder_limits_truncated_cases {a : Adapter} {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .encoder)
    (routed : s.peerEncoder = some id) (table : (settingsValues c.localSettings).table < 2 ^ 64)
    (within : Memory.DecoderWithin c s) {bytes : Bytes}
    (capped : Qpack.parseEncoderInstr (a.encoderLimits c) bytes = .error .overLimit)
    (truncated : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) bytes = .error .truncated)
    (escalate : Bool) (more : Bytes) :
    readNext a c s id bytes = .input (.malformed id ⟨.encoderStream, .connection⟩) [] ∧
      (encoderRead (a.encoderLimitsUncapped c) id (bytes ++ more) = .more ∨
        encoderRead (a.encoderLimitsUncapped c) id (bytes ++ more) =
          .input (.malformed id ⟨.encoderStream, .connection⟩) [] ∨
        ∃ i rest, encoderRead (a.encoderLimitsUncapped c) id (bytes ++ more) = .input (.encoder id i) rest ∧
          ¬ EncoderInDomain i ∧
          faultResult c s id ⟨.encoderStream, .connection⟩ escalate = receiveEncoder c s id i) := by
  obtain ⟨read, every⟩ :=
    encoder_limits_truncated_read found reading typed routed table within capped truncated escalate
  refine ⟨read, ?_⟩
  cases bytes with
  | nil => simp [Qpack.parseEncoderInstr] at capped
  | cons b bs =>
    have unfolded : encoderRead (a.encoderLimitsUncapped c) id ((b :: bs) ++ more) =
        encoderOutcome id (Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) ((b :: bs) ++ more)) := by
      rw [List.cons_append]; rfl
    rw [unfolded]
    cases parsed : Qpack.parseEncoderInstr (a.encoderLimitsUncapped c) ((b :: bs) ++ more) with
    | ok v =>
      obtain ⟨i, rest⟩ := v
      exact Or.inr (Or.inr ⟨i, rest, rfl, encoder_limits_truncated a c capped truncated parsed,
        every more rest i parsed⟩)
    | error e =>
      cases e with
      | truncated => exact Or.inl rfl
      | overLimit => exact Or.inr (Or.inl rfl)
      | badHuffman => exact Or.inr (Or.inl rfl)

/-- The one accepted difference (RFC 7541 section 5.1 lets a decoder treat an
integer past its limit as a decoding error, which RFC 9204 section 4.1.1 makes
QPACK_ENCODER_STREAM_ERROR here). Where the uncapped reader would wait and the
stream then ends inside the integer, the end goes to `receiveFinish` and is
H3_CLOSED_CRITICAL_STREAM (RFC 9114 section 6.2.1); the capped reader has
already closed the connection with QPACK_ENCODER_STREAM_ERROR
(`encoder_limits_truncated_read`). Both are connection errors. -/
theorem encoder_limits_end {c : Config} {s : Connection} {id : Nat} {r : Stream}
    (found : s.streams id = some r) (reading : r.receivingOpen = true) (typed : r.kind = .encoder)
    (idle : r.pending = []) (left : Bytes) :
    finishInput s id left = .finish id ∧ receiveFinish c s id = connectionError s .closedCritical := by
  refine ⟨?_, ?_⟩
  · simp [finishInput, found, typed, Kind.framed]
  · simp [receiveFinish, found, reading, idle, processFinish, typed]

end Http3Engine.Interface

namespace Http3Engine.Interface.Instructions.Examples

/-! ## Instances with reader limits wider than 64 bits

With `wideAdapter` (integers up to 2^70), the hypotheses of
`encoder_limits_read` hold together on the peer's encoder stream `3` of the
table example: a Set Dynamic Table Capacity or Duplicate of 2^64 is
delivered by the uncapped reader, read as a connection error, and that
error is `receiveEncoder`'s. One below, 2^64 - 1, is delivered by the capped
reader itself. -/

theorem connection_within : Memory.DecoderWithin Http3Engine.Examples.tableConfig connection := by
  refine ⟨by simp [connection, putStream, Http3Engine.Examples.fresh, initial], ?_⟩
  simp [connection, putStream, Http3Engine.Examples.fresh, initial, Table.Within, Table.size]

theorem capacity_wide_parsed :
    Qpack.parseEncoderInstr (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig)
      ((Qpack.EncoderInstr.setCapacity (2 ^ 64)).encode false false) = .ok (.setCapacity (2 ^ 64), []) := by
  decide +kernel

theorem duplicate_wide_parsed :
    Qpack.parseEncoderInstr (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig)
      ((Qpack.EncoderInstr.duplicate (2 ^ 64)).encode false false) = .ok (.duplicate (2 ^ 64), []) := by
  decide +kernel

example : readNext wideAdapter Http3Engine.Examples.tableConfig connection 3
      ((Qpack.EncoderInstr.setCapacity (2 ^ 64)).encode false false) =
        .input (.malformed 3 ⟨.encoderStream, .connection⟩) [] ∧
    faultResult Http3Engine.Examples.tableConfig connection 3 ⟨.encoderStream, .connection⟩ false =
      receiveEncoder Http3Engine.Examples.tableConfig connection 3 (.setCapacity (2 ^ 64)) :=
  encoder_limits_read (r := { kind := .encoder, isLocal := false, sendingOpen := false })
    (by simp [connection, putStream]) rfl rfl (by simp [connection, putStream]) (by decide) connection_within
    capacity_wide_parsed (by simp [EncoderInDomain]) false

example : readNext wideAdapter Http3Engine.Examples.tableConfig connection 3
      ((Qpack.EncoderInstr.duplicate (2 ^ 64)).encode false false) =
        .input (.malformed 3 ⟨.encoderStream, .connection⟩) [] ∧
    faultResult Http3Engine.Examples.tableConfig connection 3 ⟨.encoderStream, .connection⟩ false =
      receiveEncoder Http3Engine.Examples.tableConfig connection 3 (.duplicate (2 ^ 64)) :=
  encoder_limits_read (r := { kind := .encoder, isLocal := false, sendingOpen := false })
    (by simp [connection, putStream]) rfl rfl (by simp [connection, putStream]) (by decide) connection_within
    duplicate_wide_parsed (by simp [EncoderInDomain]) false

/-- The boundary: 2^64 - 1 is delivered by the capped reader. -/
example : Qpack.parseEncoderInstr (wideAdapter.encoderLimits Http3Engine.Examples.tableConfig)
    ((Qpack.EncoderInstr.setCapacity (2 ^ 64 - 1)).encode false false) = .ok (.setCapacity (2 ^ 64 - 1), []) := by
  decide +kernel

example : Qpack.parseEncoderInstr (wideAdapter.encoderLimits Http3Engine.Examples.tableConfig)
    ((Qpack.EncoderInstr.duplicate (2 ^ 64 - 1)).encode false false) = .ok (.duplicate (2 ^ 64 - 1), []) := by
  decide +kernel

/-- Octets that end inside an integer already past 2^64 - 1: Set Dynamic
Table Capacity 2^64 with its last octet marked as continued (a longer than
shortest encoding, which RFC 7541 section 5.1 decoding reads). -/
def capacityOpen : Bytes := ((Qpack.EncoderInstr.setCapacity (2 ^ 64)).encode false false).dropLast ++ [0x81]

theorem capacity_open_capped :
    Qpack.parseEncoderInstr (wideAdapter.encoderLimits Http3Engine.Examples.tableConfig) capacityOpen =
      .error .overLimit := by
  decide +kernel

theorem capacity_open_truncated :
    Qpack.parseEncoderInstr (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig) capacityOpen =
      .error .truncated := by
  decide +kernel

/-- A completion the uncapped reader delivers. -/
example : Qpack.parseEncoderInstr (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig)
    (capacityOpen ++ [0]) = .ok (.setCapacity (2 ^ 64), []) := by
  decide +kernel

/-- They are read as the connection error at once, and it is
`receiveEncoder`'s for every completion. -/
example : readNext wideAdapter Http3Engine.Examples.tableConfig connection 3 capacityOpen =
      .input (.malformed 3 ⟨.encoderStream, .connection⟩) [] ∧
    ∀ (more rest : Bytes) (i : EncoderInstr),
      Qpack.parseEncoderInstr (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig)
        (capacityOpen ++ more) = .ok (i, rest) →
      faultResult Http3Engine.Examples.tableConfig connection 3 ⟨.encoderStream, .connection⟩ false =
        receiveEncoder Http3Engine.Examples.tableConfig connection 3 i :=
  encoder_limits_truncated_read (r := { kind := .encoder, isLocal := false, sendingOpen := false })
    (by simp [connection, putStream]) rfl rfl (by simp [connection, putStream]) (by decide) connection_within
    capacity_open_capped capacity_open_truncated false

/-- Each outcome of `encoder_limits_truncated_cases` happens on
`capacityOpen`: with no more octets the uncapped reader waits, with `[0]` it
delivers `setCapacity (2^64)`, and with four more continued octets it passes
its own 12-octet limit and reads the same encoder-stream error. -/
theorem encoderRead_of_parse {lim : Qpack.Limits} {bytes : Bytes} (nonempty : bytes ≠ [])
    {result : Except Qpack.Fail (EncoderInstr × Bytes)} (parsed : Qpack.parseEncoderInstr lim bytes = result) :
    encoderRead lim 3 bytes = encoderOutcome 3 result := by
  cases bytes with
  | nil => exact absurd rfl nonempty
  | cons b bs => rw [← parsed]; rfl

theorem capacity_open_waits :
    encoderRead (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig) 3 (capacityOpen ++ []) =
      .more :=
  encoderRead_of_parse (by decide +kernel) (by decide +kernel : _ = .error .truncated)

theorem capacity_open_completes :
    encoderRead (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig) 3 (capacityOpen ++ [0]) =
      .input (.encoder 3 (.setCapacity (2 ^ 64))) [] :=
  encoderRead_of_parse (by decide +kernel) (by decide +kernel : _ = .ok (.setCapacity (2 ^ 64), []))

theorem capacity_open_errs :
    encoderRead (wideAdapter.encoderLimitsUncapped Http3Engine.Examples.tableConfig) 3
        (capacityOpen ++ [0x80, 0x80, 0x80, 0x80]) =
      .input (.malformed 3 ⟨.encoderStream, .connection⟩) [] :=
  encoderRead_of_parse (by decide +kernel) (by decide +kernel : _ = .error .overLimit)

/-- And when stream `3` ends there, the uncapped reader's end is
H3_CLOSED_CRITICAL_STREAM. -/
example : finishInput connection 3 capacityOpen = .finish 3 ∧
    receiveFinish Http3Engine.Examples.tableConfig connection 3 = connectionError connection .closedCritical :=
  encoder_limits_end (r := { kind := .encoder, isLocal := false, sendingOpen := false })
    (by simp [connection, putStream]) rfl rfl rfl capacityOpen

end Http3Engine.Interface.Instructions.Examples

#print axioms Http3Engine.Interface.encoder_limits_read
#print axioms Http3Engine.Interface.encoder_limits_truncated
#print axioms Http3Engine.Interface.encoder_limits_truncated_read
#print axioms Http3Engine.Interface.encoder_limits_truncated_cases
#print axioms Http3Engine.Interface.encoder_limits_end
