import QuicConnBound

/-!
# QUIC connection: work bound (spec done check 5)

Every packet the connection processes carries frames that fit in its bytes
(`FrameCost`, a premise of `Routable`): at least the type byte, one byte per
variable-length integer and the frame's data. From that:

* `frames_le_bytes`, `ack_ranges_le_bytes`, `crypto_le_bytes`: the frames
  processed, the ACK ranges walked and the CRYPTO bytes inserted for one packet
  are each at most its size, whatever the peer puts in it (RFC 9000 sections
  19.3.1 and 19.6). An ACK frame's expanded ranges, which the step hands to
  recovery, number one more than its encoded ranges (`ack_intervals_length`).
* `packet_output`: any step on a packet emits at most three effects per frame
  plus three, so at most `3 * bytes + 3`.
* `ack_marks_sent`: an ACK frame marks as acknowledged only numbers inside its
  ranges that this endpoint sent; the work of applying it is its ranges plus
  the sent packets they cover.
* `crypto_insert_local`: inserting a CRYPTO frame changes only the offsets the
  frame covers.

Every other input is a single event: the clock (`expirePaths` touches only the
addresses under validation, at most `pathLimit + 1` by `reachable_bounded`), a
datagram count, one Retry, one Version Negotiation list, one ICMP report.
-/

namespace QuicConnSpec

open QuicSpec

theorem frame_cost_pos (f : Frame) : 1 ≤ FrameCost f := by
  cases f <;> simp [FrameCost] <;> omega

private theorem sum_ge_length (l : List Frame) : l.length ≤ (l.map FrameCost).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := frame_cost_pos f
    omega

private theorem member_le_sum {f : Frame} {l : List Frame} (member : f ∈ l) :
    FrameCost f ≤ (l.map FrameCost).sum := by
  induction l with
  | nil => cases member
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with e | m
    · subst e; omega
    · have := ih m; omega

/-- The frame-size premise of `Routable`. -/
theorem routable_cost {s : Machine} {p : Packet} (routable : Routable s p) :
    (p.frames.map FrameCost).sum ≤ p.bytes :=
  routable.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- RFC 9000 section 12.4: a processed packet has at most as many frames as bytes. -/
theorem frames_le_bytes {s : Machine} {p : Packet} (routable : Routable s p) :
    p.frames.length ≤ p.bytes :=
  Nat.le_trans (sum_ge_length _) (routable_cost routable)

/-- RFC 9000 section 19.3.1: an ACK frame's ranges, each two integers, fit in
the packet. -/
theorem ack_ranges_le_bytes {s : Machine} {p : Packet} (routable : Routable s p)
    {largest delay first : Nat} {ranges : List AckRange} {ecn : Option EcnCounts}
    (member : Frame.ack largest delay first ranges ecn ∈ p.frames) :
    5 + 2 * ranges.length ≤ p.bytes := by
  have := Nat.le_trans (member_le_sum member) (routable_cost routable)
  simp only [FrameCost] at this
  split at this <;> omega

/-- RFC 9000 section 19.6: a CRYPTO frame's data fits in the packet. -/
theorem crypto_le_bytes {s : Machine} {p : Packet} (routable : Routable s p)
    {offset : Nat} {data : List UInt8} (member : Frame.crypto offset data ∈ p.frames) :
    3 + data.length ≤ p.bytes :=
  Nat.le_trans (member_le_sum member) (routable_cost routable)

private theorem ack_tail_length (previous : Nat) (ranges : List AckRange) :
    (AckTail previous ranges).length = ranges.length := by
  induction ranges generalizing previous with
  | nil => rfl
  | cons r rest ih => simp [AckTail, ih]

/-- RFC 9000 section 19.3.1: the expanded intervals of an ACK frame are its
first range and one per encoded range. -/
theorem ack_intervals_length (largest first : Nat) (ranges : List AckRange) :
    (AckIntervals largest first ranges).length = ranges.length + 1 := by
  simp [AckIntervals, ack_tail_length]

/-- One frame emits at most three effects. -/
theorem frame_output {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : out.length ≤ 3 := by
  cases h
  case pathValidated => simp only [List.length_append]; split <;> split <;> simp
  case retireConnectionId => split <;> simp
  case handshakeDone => split <;> simp
  all_goals simp

theorem frames_output {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : out.length ≤ 3 * frames.length := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp
  | stop => cases result; simp
  | cons _ frame _ ih =>
    cases result
    have first := frame_output frame
    have rest := ih rfl
    simp only [List.length_append, List.length_cons]
    omega
  | later => cases result
  | fail => cases result

/-- Spec done check 5 for packets: whatever a packet holds, the step on it emits
at most three effects per frame plus three. -/
theorem packet_output {s t : Machine} {p : Packet} {out : List Effect}
    (h : Step s (.packet p) out t) : out.length ≤ 3 * p.frames.length + 3 := by
  cases h
  case receive =>
    have frames := frames_output (by assumption : Frames _ _ _ (.ok _ _))
    simp only [List.length_append, authenticationEffect]
    split <;> split <;> split <;> simp <;> omega
  case badPacket =>
    simp only [List.length_append, authenticationEffect]
    split <;> simp
  all_goals simp

/-- The same, in packet bytes. -/
theorem packet_output_bytes {s t : Machine} {p : Packet} {out : List Effect}
    (h : Step s (.packet p) out t) (routable : Routable s p) : out.length ≤ 3 * p.bytes + 3 := by
  have := packet_output h
  have := frames_le_bytes routable
  omega

/-- RFC 9000 sections 13.1 and 19.3: an ACK frame marks as acknowledged only
numbers inside its ranges that this endpoint sent; nothing else changes in
the acknowledgment record. -/
theorem ack_marks_sent {s t : Machine} {p : Packet} {out : List Effect}
    {largest delay first : Nat} {ranges : List AckRange} {ecn : Option EcnCounts}
    (h : FrameStep s p (.ack largest delay first ranges ecn) out t) (space : Space) (n : Nat)
    (marked : t.peerAcked space n = true) (before : s.peerAcked space n = false) :
    space = p.space ∧ Covers (AckIntervals largest first ranges) n ∧ n < s.next space := by
  cases h with
  | ack expanded valid sent =>
    subst expanded
    simp only [setAt] at marked
    split at marked
    · rename_i hs
      subst hs
      simp only at marked
      rw [before] at marked
      simp only [Bool.false_or, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at marked
      obtain ⟨⟨range, member, low, high⟩, isSent⟩ := marked
      exact ⟨rfl, ⟨range.1, range.2, member, low, high⟩, isSent⟩
    · rw [before] at marked
      cases marked
  | ackConfirms expanded valid sent client active level oneRtt =>
    subst expanded
    simp only [discard, setAt] at marked
    split at marked
    · rename_i hs
      subst hs
      simp only at marked
      rw [before] at marked
      simp only [Bool.false_or, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at marked
      obtain ⟨⟨range, member, low, high⟩, isSent⟩ := marked
      exact ⟨rfl, ⟨range.1, range.2, member, low, high⟩, isSent⟩
    · rw [before] at marked
      cases marked
  | stream kind => cases kind

/-- RFC 9000 section 19.6: inserting a CRYPTO frame changes only the offsets the
frame covers. -/
theorem crypto_insert_local {c t : Crypto} {offset : Nat} {data : List UInt8}
    (h : Insert c offset data t) (i : Nat) (outside : i < offset ∨ offset + data.length ≤ i) :
    t.bytes i = c.bytes i := by
  rw [h.2.2 i]
  cases c.bytes i with
  | some b => rfl
  | none =>
    simp only
    split
    · rename_i low
      have : data.length ≤ i - offset := by omega
      simp [List.getElem?_eq_none this]
    · rfl

#print axioms frames_le_bytes
#print axioms ack_ranges_le_bytes
#print axioms crypto_le_bytes
#print axioms ack_intervals_length
#print axioms packet_output
#print axioms packet_output_bytes
#print axioms ack_marks_sent
#print axioms crypto_insert_local

end QuicConnSpec
