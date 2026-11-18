import TcpEngineSpec.Agreement
import TcpTrace.Decode

namespace TcpTrace
open TcpProtoSpec

instance (net : Network) (s : Segment) (b : Bytes) : Decidable (Encodes net s b) :=
  decidable_of_iff (decodeFinite net b = .ok s ∧ s.header.reserved = 0 ∧
    (parseHeader b).checksum.toNat = computedChecksum net b) (by rw [decodeFinite_eq]; rfl)

private def beforeFin (p : List Event) (y : UInt32) : Prop :=
  match ourFinSeq p with
  | none => True
  | some f => lt32 y f = true

private theorem beforeFin_iff (p : List Event) (y : UInt32) :
    (∀ f, ourFinSeq p = some f → lt32 y f = true) ↔ beforeFin p y := by
  cases eq : ourFinSeq p <;> simp [beforeFin, eq]

private instance (p : List Event) (y : UInt32) : Decidable (beforeFin p y) := by
  unfold beforeFin
  split <;> infer_instance

private def octetOk (a : Agreed) (p : List Event) (s : Segment) (i : Nat) : Prop :=
  let seq := s.firstDataSeq + UInt32.ofNat i
  match (sentOctets a p).find? (fun h => h.seq == seq) with
  | some h => s.data.getD i 0 = h.value
  | none => (sndState a p).iss = none ∨ inRange32 (sndState a p).nxt s.data.length seq = true

private instance (a : Agreed) (p : List Event) (s : Segment) (i : Nat) :
    Decidable (octetOk a p s i) := by
  unfold octetOk
  dsimp only
  split <;> infer_instance

private def finPositionOk (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  match ourFinSeq p with
  | some f => finSeqOf s = f
  | none => le32 (sndState a p).nxt (finSeqOf s) = true

private instance (a : Agreed) (p : List Event) (s : Segment) :
    Decidable (finPositionOk a p s) := by
  unfold finPositionOk
  split <;> infer_instance

private def SequenceClauses (a : Agreed) (p : List Event) (s : Segment) : Prop :=
  keepAliveForm (sndState a p) s = false → s.header.flags.rst = false →
    (s.header.flags.syn = true → s.header.flags.fin = false) ∧
    (∀ i ∈ List.range s.data.length,
      octetOk a p s i ∧ beforeFin p (s.firstDataSeq + UInt32.ofNat i)) ∧
    (s.header.flags.fin = true → finPositionOk a p s)

private instance (a : Agreed) (p : List Event) (s : Segment) :
    Decidable (SequenceClauses a p s) := by
  unfold SequenceClauses
  infer_instance

private theorem sequenceClauses_iff (a : Agreed) (p : List Event) (s : Segment) :
    SequenceClauses a p s ↔ SendSequenceOk a p s := by
  unfold SequenceClauses SendSequenceOk
  cases keepAliveForm (sndState a p) s with
  | false =>
    simp [← beforeFin_iff, octetOk, finPositionOk]
    rfl
  | true => simp

instance (a : Agreed) (p : List Event) (s : Segment) : Decidable (SendSequenceOk a p s) :=
  decidable_of_iff _ (sequenceClauses_iff a p s)

end TcpTrace
