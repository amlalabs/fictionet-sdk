module
public import QuicStreamsEngineSpec
public import ByteStream.Credit
@[expose] public section

/-!
# QUIC stream storage before it used the shared sparse store

`insertBytes` and `ConflictingData` are now the shared first-copy-wins
store `ByteStream.Sparse.store` and its conflict check
`ByteStream.Sparse.Conflicts` (core/verification/byte-stream-spec,
`ByteStream.Held`). The definitions they had before are kept here,
unchanged, under `QuicStreamSpec.Before`, with a proof that each equals its
replacement on every input. Nothing else imports this file.

The stream's largest received offset is the shared stream account's
`Credit.chargeTo` (`dataStream_high`), and its flow-control refusal is that
account going past its limit (`flowControl_iff_violated`). On an accepted
RESET_STREAM the final size is also `chargeTo` (`resetStream_high`); RFC 9000
section 4.5 makes the final size immutable and requires it to cover every
byte received, which `ConsistentSize` checks first.

What stays QUIC's own (RFC 9000): the final-size checks (`ConsistentSize`,
section 4.5), the 2^62 offset bound (section 19.8), keeping late data after
a reset as a choice (section 3.2), optional unordered delivery
(`DeliveryAvailable`, section 2.2), and the connection-level sum over all
streams (`received`, sections 4.1 and 19.9). Stream data stays in sparse
storage rather than the fixed `ReceiveBuffer` ring; CRYPTO data, whose
buffering is counted in distinct out-of-order bytes (section 7.5), is not
handled here and is not put in the ring either
(`ReceiveBuffer.not_meetsCrypto_count`).
-/

namespace QuicStreamSpec.Before

open QuicStreamSpec

/-- `insertBytes` as it was. -/
def insertBytes (old : Nat → Option UInt8) (offset : Nat) (bytes : List UInt8)
    (i : Nat) : Option UInt8 :=
  match old i with
  | some b => some b
  | none => if offset ≤ i then bytes[i - offset]? else none

/-- `ConflictingData` as it was. -/
def ConflictingData (s : Stream) (offset : Nat) (bytes : List UInt8) : Prop :=
  ∃ i first later, bytes[i]? = some later ∧
    s.receiveBytes (offset + i) = some first ∧ first ≠ later

end QuicStreamSpec.Before

namespace QuicStreamSpec.HeldEquivalence

open QuicStreamSpec ByteStream

theorem insertBytes_eq : Before.insertBytes = insertBytes := by
  funext old offset bytes i
  simp only [Before.insertBytes, insertBytes, Sparse.store, OffsetData.get]
  cases old i <;> rfl

theorem conflictingData_iff (s : Stream) (offset : Nat) (bytes : List UInt8) :
    Before.ConflictingData s offset bytes ↔ ConflictingData s offset bytes := by
  unfold Before.ConflictingData ConflictingData Sparse.Conflicts
  constructor
  · rintro ⟨i, first, later, hb, hs, ne⟩
    refine ⟨offset + i, first, later, hs, ?_, ne⟩
    simpa [OffsetData.get] using hb
  · rintro ⟨p, first, later, hs, hb, ne⟩
    have lo := (OffsetData.get_some hb).1
    refine ⟨p - offset, first, later, ?_, ?_, ne⟩
    · simpa [OffsetData.get, lo] using hb
    · rwa [Nat.add_sub_cancel' lo]

/-- The stream's receive account: its limit and its largest received offset. -/
def receiveCredit (s : Stream) : Credit := ⟨s.receiveLimit, s.high⟩

/-- RFC 9000 sections 4.1 and 19.10: an accepted STREAM frame counts the
largest offset received, the shared `chargeTo`. -/
theorem dataStream_high (c : Choice) (s : Stream) (offset : Nat) (bytes : List UInt8)
    (fin : Bool) :
    (dataStream c s offset bytes fin).high =
      ((receiveCredit s).chargeTo (offset + bytes.length)).used := rfl

/-- RFC 9000 sections 4.1 and 19.10: for a stream within its limit, data
past the limit is exactly the stream account going past it. -/
theorem flowControl_iff_violated (s : Stream) (stop : Nat) (within : s.high ≤ s.receiveLimit) :
    stop > s.receiveLimit ↔ ((receiveCredit s).chargeTo stop).Violated := by
  rw [Credit.violated_chargeTo]
  simp only [receiveCredit, Credit.Violated]
  omega

/-- RFC 9000 section 4.5: an accepted RESET_STREAM, whose final size covers
every byte received (`ConsistentSize`), counts the final size, the shared
`chargeTo`; data received again after it counts nothing new. -/
theorem resetStream_high (c : Choice) (s : Stream) (error size : Nat)
    (consistent : ConsistentSize s size true) :
    (resetStream c s error size).high = ((receiveCredit s).chargeTo size).used := by
  have := consistent.2 rfl
  simp only [resetStream, receiveCredit, Credit.chargeTo]
  omega

#print axioms insertBytes_eq
#print axioms conflictingData_iff
#print axioms flowControl_iff_violated
#print axioms resetStream_high

end QuicStreamSpec.HeldEquivalence
