import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness

/-! # Until our SYN is acknowledged, the time without an answer counts from a segment that went

"R2 for a SYN segment MUST be set large enough to provide retransmission of the segment for at least 3 minutes" (RFC
9293 3.8.3, MUST-23). An ACK starts that time again only when it acknowledges something or answers a probe, and neither
is so before the SYN is acknowledged. So it starts at a segment sent, or at one that the layer below put off
(`StartsWait`), and R2 of the SYN is a millisecond over three minutes after one (`r2_of_syn`). -/

open TcpProtoSpec TcpProtoSpec.HostCalls TcpProtoSpec.SendStream
open TcpLayerTopRowRecoveryKarnOnce (una_iss)
open TcpLayerTopDataGeneralGoReads (sndState_iss_snoc_received)

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {y : UInt32} {f : Nat}

/-- A segment sent, not a reset, or one that the layer below put off: the time without an answer counts from it. -/
def StartsWait : Entry Message → Prop
  | .sent x _ => x.seg.header.flags.rst = false
  | .lowerDeferred .. => True
  | _ => False

/-- An entry of the log, and our SYN not acknowledged before it nor after. -/
private theorem young_at (young : (sndState a (proj tr)).synAcked = false) {pe : List (Entry Message) × Entry Message}
    (member : pe ∈ prefixes tr) : pe.2 ∈ tr ∧ (sndState a (proj pe.1)).synAcked = false ∧
      (sndState a (proj (pe.1 ++ [pe.2]))).synAcked = false := by
  obtain ⟨later, rfl⟩ := prefixes_split (q := pe.1) (e := pe.2) member
  have before (p q : List (Entry Message)) (same : pe.1 ++ pe.2 :: later = p ++ q) :
      (sndState a (proj p)).synAcked = false := Bool.eq_false_iff.mpr fun acked => by
    rw [same, proj, List.filterMap_append] at young
    exact Bool.false_ne_true (young.symm.trans (sndState_synAcked_append a _ _ acked))
  exact ⟨by simp, before _ _ rfl, before _ later (by simp)⟩

/-- A segment of the peer leaves SND.UNA where it was. -/
private theorem una_stays {p : List Event} {r : Rx} (before : (sndState a p).synAcked = false)
    (after : (sndState a (p ++ [.received r])).synAcked = false)
    (out : outstanding (sndState a (p ++ [.received r])) y = true) :
    (sndState a p).una = (sndState a (p ++ [.received r])).una := by
  obtain ⟨i, iss⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp out).1
  rw [una_iss a _ after i iss, una_iss a p before i (by rwa [sndState_iss_snoc_received] at iss)]

theorem stalled_from_entry (young : (sndState a (proj tr)).synAcked = false) (stalled : stalledSince a tr y = some f) :
    ∃ e ∈ tr, StartsWait e ∧ e.time = f := by
  unfold stalledSince at stalled
  refine List.foldlRecOn (motive := fun acc => ∀ f, acc = some f → ∃ e ∈ tr, StartsWait e ∧ e.time = f) _ _
    (by simp) ?_ f stalled
  rintro acc known ⟨pre, e⟩ member f found
  obtain ⟨inside, before, after⟩ := young_at young member
  cases e with
  | received r m =>
    have split : proj (pre ++ [.received r m]) = proj pre ++ [.received r] := by simp [proj, Entry.event?]
    simp only [zeroWindowRegime, before, after, Bool.false_and, Bool.or_self, Bool.and_false, Bool.or_false] at found
    split at found
    · cases found
    · rename_i out
      rw [split] at found out after
      rw [una_stays before after (by simpa using out)] at found
      exact known f (by simpa using found)
  | _ => cases acc <;> grind [Entry.time, StartsWait, streamSend]

theorem deferred_from_entry (young : (sndState a (proj tr)).synAcked = false) {d : DeferredSend}
    (origin : deferredRtoOrigin a tr = some d) : ∃ e ∈ tr, StartsWait e ∧ e.time = d.time := by
  unfold deferredRtoOrigin at origin
  refine List.foldlRecOn (motive := fun acc => ∀ d, acc = some d → ∃ e ∈ tr, StartsWait e ∧ e.time = d.time) _ _
    (by simp) ?_ d origin
  rintro acc known ⟨pre, e⟩ member d found
  obtain ⟨inside, before, after⟩ := young_at young member
  cases acc <;> grind [Entry.time, StartsWait, zeroWindowRegime]

theorem rtoStall_from_entry (young : (sndState a (proj tr)).synAcked = false) (stalled : rtoStallSince a tr y = some f) :
    ∃ e ∈ tr, StartsWait e ∧ e.time = f := by
  unfold rtoStallSince zeroWindowRegime at stalled
  simp only [young, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ordinaryRtoStallSince, Option.or_eq_some_iff,
    Option.map_eq_some_iff, Option.filter_eq_some_iff] at stalled
  rcases stalled with ⟨d, ⟨found, -⟩, rfl⟩ | ⟨-, found⟩
  · exact deferred_from_entry young found
  · exact stalled_from_entry young found

/-- R2 of a SYN is a millisecond over three minutes, whatever the program set. -/
theorem r2_of_syn (young : (sndState a (proj tr)).synAcked = false) {t : Nat} {r2 : Threshold}
    (first : (sndState a (proj tr)).iss = some y ∨
      (deferredRtoOrigin a tr).any (fun origin => origin.seq == y && origin.syn) = true)
    (limit : (thresholds tcpEndpointConfig a tr y).2 = some r2)
    (hit : reached a tr y t r2 = true) : ∃ e ∈ tr, StartsWait e ∧ e.time + 180001 ≤ t := by
  obtain rfl : r2 = .timeoutsAndElapsed 4 180001 := by
    have syn : ((sndState a (proj tr)).iss == some y ||
        (deferredRtoOrigin a tr).any fun origin => origin.seq == y && origin.syn) = true := by simpa using first
    simp only [thresholds, syn, young, Bool.not_false, Bool.and_self, ↓reduceIte] at limit
    exact (Option.some.inj limit).symm
  simp only [reached, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hit
  obtain ⟨-, f, stalled, late⟩ := hit
  obtain ⟨e, inside, starts, rfl⟩ := rtoStall_from_entry young stalled
  exact ⟨e, inside, starts, late⟩

#print axioms r2_of_syn

end TcpTop
