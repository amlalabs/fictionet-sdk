module

public import ByteStream.ReceiveBuffer

@[expose] public section

/-!
# The credit window

A receiver limits how much a sender may send. Both sides keep the same
account: the total the receiver allows (`limit`) and the total counted
against it (`used`). What is left is `limit - used`, which can be negative.

The three protocols keep this account in different units, and all fit it:

* QUIC (RFC 9000 section 4.1): `limit` is the MAX_STREAM_DATA or MAX_DATA
  value, an absolute byte offset or a sum of them; `used` is the highest
  offset received (a stream) or the sum of those (the connection).
* HTTP/2 (RFC 9113 section 6.9.1): `limit` starts at the initial window and
  grows by each WINDOW_UPDATE increment; `used` is the DATA octets counted.
  The window of RFC 9113 is `available`.
* TCP (RFC 9293 section 3.8.6): on the sending side `limit` is the right
  edge SND.UNA + SND.WND and `used` is SND.NXT, lifted out of modulo 2^32
  arithmetic by the caller; `available` is the usable window. MPTCP (RFC 8684
  section 3.3.5) keeps the same at the data level: DATA_ACK plus the receive
  window.

SSH (RFC 4254 section 5.2) keeps a channel window the same way.
-/

namespace ByteStream

/-- One side's account of a flow-control window. -/
structure Credit where
  /-- The total the receiver allows. -/
  limit : Int
  /-- The total counted against it. -/
  used : Nat
  deriving DecidableEq, Repr

namespace Credit

/-- What is left. Negative after the window shrinks under data already sent:
RFC 9113 section 6.9.2 ("can cause the available space in a flow-control
window to become negative"); RFC 9293 section 3.8.6 (MUST-34: the "usable
window" may become negative). -/
def available (w : Credit) : Int := w.limit - w.used

/-- An account known only by its window: nothing counted, and the limit is
the window. HTTP/2 (RFC 9113 section 6.9.1) and SSH (RFC 4254 section 5.2)
keep only the window, not the two totals; `available` reads it back
(`available_ofWindow`), and every operation here acts on it as on any
account. -/
def ofWindow (w : Int) : Credit := ⟨w, 0⟩

@[simp] theorem available_ofWindow (w : Int) : (ofWindow w).available = w := by
  simp [ofWindow, available]

/-- What the sender may still send now: nothing while `available` is zero or
negative. RFC 9293 section 3.8.6: if the usable window is negative "the
sender SHOULD NOT send new data" (SHLD-15). RFC 9113 section 6.9.2: a sender
"MUST NOT send new flow-controlled frames until it receives WINDOW_UPDATE
frames that cause the flow-control window to become positive". -/
def usable (w : Credit) : Nat := w.available.toNat

/-- `n` more octets stay within the window. RFC 9000 section 4.1: "Senders
MUST NOT send data in excess of either limit." RFC 9113 section 6.9.1: "The
sender MUST NOT send a flow-controlled frame with a length that exceeds the
space available in either of the flow-control windows". RFC 8684 section
3.3.5: data-level sequence numbers between DATA_ACK and DATA_ACK plus the
receive window. -/
def Allows (w : Credit) (n : Nat) : Prop := (w.used + n : Int) ≤ w.limit

instance (w : Credit) (n : Nat) : Decidable (w.Allows n) :=
  inferInstanceAs (Decidable ((w.used + n : Int) ≤ w.limit))

/-- How an HTTP/2 sender settles RFC 9113 section 6.9.1 against section
6.9.2 for an empty DATA frame with END_STREAM while a held-back window is
zero or negative. The RFC leaves the conflict open. Section 6.9.1: "Frames with zero
length with the END_STREAM flag set (that is, an empty DATA frame) MAY be sent
if there is no available space in either flow-control window." Section 6.9.2:
a sender with a negative window "MUST NOT send new flow-controlled frames until
it receives WINDOW_UPDATE frames that cause the flow-control window to become
positive". -/
inductive EmptyEndStream where
  /-- Section 6.9.1 governs: the empty DATA frame with END_STREAM may be sent
  with no space available, a negative window included. -/
  | allowed
  /-- Section 6.9.2 governs: no DATA frame, the empty one included, until a
  WINDOW_UPDATE leaves the window positive. -/
  | blocked
  deriving DecidableEq, Repr

/-- Whether an HTTP/2 sender's window is held back by RFC 9113 section 6.9.2,
after a change that leaves the account at `w`, given whether it was held back
before the change, and whether this change applies a WINDOW_UPDATE.
"A sender MUST track the negative flow-control window and MUST NOT send new
flow-controlled frames until it receives WINDOW_UPDATE frames that cause the
flow-control window to become positive." A window starts not held back. A
window that only reaches zero, from above, is not held back: section 6.9.2
names the negative window. One that climbs back to exactly zero from below
still is. Only a WINDOW_UPDATE with a positive resulting window clears the
state. A SETTINGS increase alone does not clear it, even if positive. The
caller recomputes it after every change, passing `windowUpdate = true` only
for an accepted WINDOW_UPDATE (`grant`), and false for `charge` and `shift`. -/
def awaitsPositive (was windowUpdate : Bool) (w : Credit) : Bool :=
  decide (w.available < 0) || (was && !(windowUpdate && decide (0 < w.available)))

/-- An HTTP/2 sender may send a DATA frame of `n` octets: the window is not
held back (`awaitsPositive`) and the frame fits, or, under
`EmptyEndStream.allowed`, the frame is empty, ends the stream, and the window
has no available space. A positive window still held back after SETTINGS
does not qualify for that exception. RFC 9113
section 6.9.1: "The sender MUST NOT send a flow-controlled frame with a length
that exceeds the space available in either of the flow-control windows"; a
frame of length 0 never exceeds a window that is 0, so it may be sent there,
with or without END_STREAM. RFC 9113 section 6.9.2: no new flow-controlled
frames while held back. This is the sender's rule; the receiver's check is
`ExceededBy`. -/
def MaySend (c : EmptyEndStream) (w : Credit) (awaitsPositive : Bool) (n : Nat) (last : Bool) : Prop :=
  (awaitsPositive = false ∧ w.Allows n) ∨
    (c = .allowed ∧ n = 0 ∧ last = true ∧ w.available ≤ 0)

instance (c : EmptyEndStream) (w : Credit) (awaitsPositive : Bool) (n : Nat) (last : Bool) :
    Decidable (w.MaySend c awaitsPositive n last) :=
  inferInstanceAs (Decidable ((awaitsPositive = false ∧ w.Allows n) ∨
    (c = .allowed ∧ n = 0 ∧ last = true ∧ w.available ≤ 0)))

/-- A DATA frame of `n` octets that a receiver may treat as a flow-control
violation: longer than the space available in the window, unless it is the
empty frame with END_STREAM. RFC 9113 section 6.9.1: the sender "MUST NOT
send a flow-controlled frame with a length that exceeds the space available",
and the empty DATA frame with END_STREAM "MAY be sent if there is no available
space"; RFC 9113 section 7: FLOW_CONTROL_ERROR, "The endpoint detected that its peer
violated the flow-control protocol." It needs no history and no
`EmptyEndStream` reading, and it never flags a frame a sender may send
(`not_exceededBy_of_maySend`). Which window the receiver checks against, while
a SETTINGS change is in flight, is HTTP/2's (section 6.9.3). -/
def ExceededBy (w : Credit) (n : Nat) (last : Bool) : Prop :=
  ¬ (n = 0 ∧ last = true) ∧ w.available < n

instance (w : Credit) (n : Nat) (last : Bool) : Decidable (w.ExceededBy n last) :=
  inferInstanceAs (Decidable (¬ (n = 0 ∧ last = true) ∧ w.available < n))

/-- Count `n` octets. RFC 9113 section 6.9.1: "After sending a
flow-controlled frame, the sender reduces the space available in both windows
by the length of the transmitted frame." RFC 9113 section 6.9: the receiver
"MUST always account for its contribution against the connection
flow-control window ... even if the frame is in error". Counting is total:
it never fails. -/
def charge (w : Credit) (n : Nat) : Credit := { w with used := w.used + n }

/-- Count one stream up to the offset `stop`: the largest offset is what
counts, so data sent again counts nothing new. RFC 9000 section 19.10: "When
counting data toward this limit, an endpoint accounts for the largest
received offset of data that is sent or received on the stream." This is the
stream's account; the connection's is `chargeStream`. -/
def chargeTo (w : Credit) (stop : Nat) : Credit := { w with used := max w.used stop }

/-- Data on one stream reaching offset `stop`, counted on the connection
account `conn` and the stream account `stream`. The stream counts its largest
offset (`chargeTo`). The connection counts by how much that largest offset
grew, so its `used` stays the sum of the largest offsets of all streams
(`chargeStream_sum`). RFC 9000 section 4.1: "A receiver maintains a
cumulative sum of bytes received on all streams"; RFC 9000 section 19.9: "The sum of
the final sizes on all streams ... MUST NOT exceed the value advertised by a
receiver". At a FIN or a RESET_STREAM, `stop` is the final size, and the
connection is charged the final size minus the largest offset seen before
(`chargeStream_final`): RFC 9000 section 4.5, "The receiver MUST use the
final size of the stream to account for all bytes sent on the stream in its
connection-level flow controller." -/
def chargeStream (conn stream : Credit) (stop : Nat) : Credit × Credit :=
  (conn.charge (stop - stream.used), stream.chargeTo stop)

/-- More was counted than the receiver allowed. RFC 9000 section 4.1: "A
receiver MUST close the connection with an error of type FLOW_CONTROL_ERROR
if the sender violates the advertised connection or stream data limits". -/
def Violated (w : Credit) : Prop := w.limit < w.used

instance (w : Credit) : Decidable w.Violated := inferInstanceAs (Decidable (w.limit < (w.used : Int)))

/-- A new limit that counts only if it is larger. RFC 9000 section 4.1: "A
sender MUST ignore any MAX_STREAM_DATA or MAX_DATA frames that do not increase
flow control limits"; for the receiver, a smaller limit "has no effect". RFC
8684 section 3.3.5: the sender updates "only ... when the largest sequence
number allowed (i.e., DATA_ACK + receive window) increases". -/
def raise (w : Credit) (limit : Nat) : Credit := { w with limit := max w.limit limit }

/-- A new right edge taken as it is, even if smaller. RFC 9293 section
3.8.6: "a sending TCP peer MUST be robust against window shrinking" (MUST-34):
the TCP sender takes SND.UNA + SND.WND from each acceptable segment. -/
def setLimit (w : Credit) (limit : Int) : Credit := { w with limit := limit }

/-- Add `more` to the window, refused (`none`) when the window would pass
`max`. RFC 9113 section 6.9.1: "A sender MUST NOT allow a flow-control window
to exceed 2^31-1 octets. If a sender receives a WINDOW_UPDATE that causes a
flow-control window to exceed this maximum, it MUST terminate either the
stream or the connection". RFC 4254 section 5.2: the window "MUST NOT be
increased above 2^32 - 1 bytes". A zero increment is HTTP/2's frame error
(RFC 9113 section 6.9) and is checked before this. -/
def grant (w : Credit) (more max : Nat) : Option Credit :=
  if (max : Int) < w.available + more then none else some { w with limit := w.limit + more }

/-- Move the window by `new - old`, refused (`none`) when it would pass
`max`. The window may become negative. RFC 9113 section 6.9.2: "When the
value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver MUST adjust the size
of all stream flow-control windows that it maintains by the difference between
the new value and the old value", and "MUST treat a change to
SETTINGS_INITIAL_WINDOW_SIZE that causes any flow-control window to exceed the
maximum size as a connection error". -/
def shift (w : Credit) (old new max : Nat) : Option Credit :=
  if (max : Int) < w.available + new - old then none
  else some { w with limit := w.limit + new - old }

/-! ## Facts -/

theorem allows_iff (w : Credit) (n : Nat) : w.Allows n ↔ (n : Int) ≤ w.available := by
  unfold Allows available; omega

theorem available_charge (w : Credit) (n : Nat) : (w.charge n).available = w.available - n := by
  unfold charge available; push_cast; omega

theorem charge_charge (w : Credit) (a b : Nat) : (w.charge a).charge b = w.charge (a + b) := by
  unfold charge; simp [Nat.add_assoc]

/-- A sender that stays within the window never makes the receiver's
account go past its limit. -/
theorem charge_allows (w : Credit) (n : Nat) (h : w.Allows n) : ¬ (w.charge n).Violated := by
  unfold Allows at h; unfold charge Violated; push_cast; omega

/-- Not one octet fits a negative window. RFC 9293 section 3.8.6 (SHLD-15);
RFC 9113 section 6.9.2. -/
theorem not_allows_of_neg (w : Credit) (n : Nat) (h : w.available < 0) : ¬ w.Allows n := by
  rw [allows_iff]; omega

theorem usable_eq_zero (w : Credit) (h : w.available ≤ 0) : w.usable = 0 := by
  unfold usable; omega

/-- While the window is not negative, what fits is what is usable. -/
theorem allows_usable (w : Credit) (n : Nat) (h : 0 ≤ w.available) : w.Allows n ↔ n ≤ w.usable := by
  rw [allows_iff]; unfold usable; omega

/-- Data sent again, at offsets already counted, counts nothing new. RFC
9000 section 4.1. -/
theorem chargeTo_of_le (w : Credit) (stop : Nat) (h : stop ≤ w.used) : w.chargeTo stop = w := by
  unfold chargeTo; simp [Nat.max_eq_left h]

theorem chargeTo_eq_charge (w : Credit) (stop : Nat) (h : w.used ≤ stop) :
    w.chargeTo stop = w.charge (stop - w.used) := by
  unfold chargeTo charge; congr 1; omega

/-- The receiver's account goes past the limit exactly when data reaches past
it. -/
theorem violated_chargeTo (w : Credit) (stop : Nat) :
    (w.chargeTo stop).Violated ↔ w.Violated ∨ w.limit < stop := by
  unfold chargeTo Violated; simp only; omega

theorem chargeStream_stream (conn stream : Credit) (stop : Nat) :
    (chargeStream conn stream stop).2 = stream.chargeTo stop := rfl

/-- The connection is charged the growth of the stream's largest offset. -/
theorem chargeStream_conn (conn stream : Credit) (stop : Nat) :
    (chargeStream conn stream stop).1 = conn.charge (stop - stream.used) := rfl

/-- Data sent again on a stream charges the connection nothing. -/
theorem chargeStream_of_le (conn stream : Credit) (stop : Nat) (h : stop ≤ stream.used) :
    chargeStream conn stream stop = (conn, stream) := by
  unfold chargeStream charge
  rw [chargeTo_of_le stream stop h, Nat.sub_eq_zero_of_le h, Nat.add_zero]

/-- At a FIN or RESET_STREAM with final size `final`, at or past every
offset seen, the stream counts the final size and the connection counts the
final size in place of the stream's earlier largest offset. RFC 9000 section
4.5. -/
theorem chargeStream_final (conn stream : Credit) (final : Nat) (h : stream.used ≤ final) :
    (chargeStream conn stream final).2.used = final ∧
      (chargeStream conn stream final).1.used + stream.used = conn.used + final := by
  unfold chargeStream chargeTo charge; simp only; omega

private theorem sum_set_add : ∀ (l : List Nat) (k : Nat) (x : Nat) (h : k < l.length),
    (l.set k x).sum + l[k] = l.sum + x
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, x, _ => by simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
  | a :: l, k + 1, x, h => by
      have ih := sum_set_add l k x (by simp only [List.length_cons] at h; omega)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

/-- The connection's count stays the sum of the largest offsets of all
streams. With `conn.used` the sum over `streams`, charging stream `k` up to
`stop` keeps `conn.used` the sum over the streams with stream `k` replaced.
RFC 9000 sections 4.1 and 19.9. -/
theorem chargeStream_sum (conn : Credit) (streams : List Credit) (k : Nat) (hk : k < streams.length)
    (stop : Nat) (h : conn.used = (streams.map Credit.used).sum) :
    (chargeStream conn streams[k] stop).1.used =
      ((streams.set k (chargeStream conn streams[k] stop).2).map Credit.used).sum := by
  have key := sum_set_add (streams.map Credit.used) k (max streams[k].used stop) (by simpa using hk)
  simp only [List.getElem_map] at key
  unfold chargeStream chargeTo charge
  rw [List.map_set]
  simp only
  omega

/-- A negative window is held back, whatever came before. RFC 9113 section
6.9.2. -/
theorem awaitsPositive_of_neg (was windowUpdate : Bool) (w : Credit) (h : w.available < 0) :
    awaitsPositive was windowUpdate w = true := by
  unfold awaitsPositive; simp [h]

/-- A WINDOW_UPDATE leaving a positive window releases the sender. -/
theorem not_awaitsPositive_of_pos (was : Bool) (w : Credit) (h : 0 < w.available) :
    awaitsPositive was true w = false := by
  unfold awaitsPositive; simp [h, show ¬ w.available < 0 by omega]

/-- Without a WINDOW_UPDATE a held-back window stays held back, even if a
SETTINGS change makes it positive. -/
theorem awaitsPositive_without_update (w : Credit) : awaitsPositive true false w = true := by
  simp [awaitsPositive]

/-- A window at exactly zero keeps the state it had: one that came down to
zero from above may send, one that came up to zero from below may not. -/
theorem awaitsPositive_of_zero (was windowUpdate : Bool) (w : Credit) (h : w.available = 0) :
    awaitsPositive was windowUpdate w = was := by
  unfold awaitsPositive; cases was <;> simp [h]

/-- A window not held back is not negative. -/
theorem nonneg_of_not_awaitsPositive {was windowUpdate : Bool} {w : Credit}
    (h : awaitsPositive was windowUpdate w = false) : 0 ≤ w.available := by
  unfold awaitsPositive at h
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  omega

/-- A frame longer than zero is sent only if it fits. RFC 9113 section
6.9.1. -/
theorem allows_of_maySend {c : EmptyEndStream} {w : Credit} {st : Bool} {n : Nat} {last : Bool}
    (h : w.MaySend c st n last) (pos : 0 < n) : w.Allows n := by
  unfold MaySend at h
  rcases h with h | ⟨_, rfl, _⟩
  · exact h.2
  · exact absurd pos (Nat.lt_irrefl 0)

/-- A window not held back and not negative sends exactly the frames that
fit, under either reading; with the window at zero that is every frame of
length zero, END_STREAM or not. RFC 9113 section 6.9.1. -/
theorem maySend_iff_of_not_awaitsPositive (c : EmptyEndStream) (w : Credit) (n : Nat) (last : Bool)
    (h : 0 ≤ w.available) : w.MaySend c false n last ↔ w.Allows n := by
  unfold MaySend; rw [allows_iff]; constructor
  · intro hs; rcases hs with hs | ⟨_, rfl, _⟩
    · exact hs.2
    · omega
  · intro hs; exact Or.inl ⟨rfl, hs⟩

/-- A window held back sends only the empty DATA frame with END_STREAM, and
only under `EmptyEndStream.allowed` with no available space. RFC 9113
sections 6.9.1 and 6.9.2. -/
theorem maySend_iff_of_awaitsPositive (c : EmptyEndStream) (w : Credit) (n : Nat) (last : Bool) :
    w.MaySend c true n last ↔ c = .allowed ∧ n = 0 ∧ last = true ∧ w.available ≤ 0 := by
  unfold MaySend; constructor
  · intro hs; rcases hs with hs | hs
    · cases hs.1
    · exact hs
  · intro hs; exact Or.inr hs

/-- Positive credit restored by SETTINGS still waits for WINDOW_UPDATE,
including empty END_STREAM frames under either reading. -/
theorem not_maySend_of_awaitsPositive_of_pos (c : EmptyEndStream) (w : Credit)
    (n : Nat) (last : Bool) (h : 0 < w.available) : ¬ w.MaySend c true n last := by
  rw [maySend_iff_of_awaitsPositive]
  intro hs
  omega

/-- Under `EmptyEndStream.blocked` a window held back sends nothing until a
WINDOW_UPDATE leaves it positive: RFC 9113 section 6.9.2's MUST NOT. -/
theorem not_maySend_blocked_of_awaitsPositive (w : Credit) (n : Nat) (last : Bool) :
    ¬ w.MaySend .blocked true n last := by
  rw [maySend_iff_of_awaitsPositive]; intro hs; cases hs.1

theorem exceededBy_iff (w : Credit) (n : Nat) (last : Bool) :
    w.ExceededBy n last ↔ ¬ (n = 0 ∧ last = true) ∧ ¬ w.Allows n := by
  unfold ExceededBy; rw [allows_iff]; constructor
  · intro h; exact ⟨h.1, by omega⟩
  · intro h; exact ⟨h.1, by omega⟩

/-- A receiver never flags a frame that a sender may send, under either
reading and whatever the sender's `awaitsPositive` state. RFC 9113 sections 6.9.1
and 6.9.2. -/
theorem not_exceededBy_of_maySend {c : EmptyEndStream} {w : Credit} {st : Bool} {n : Nat} {last : Bool}
    (h : w.MaySend c st n last) : ¬ w.ExceededBy n last := by
  unfold MaySend at h; unfold ExceededBy
  rcases h with ⟨_, h⟩ | ⟨_, rfl, rfl, _⟩
  · rw [allows_iff] at h; omega
  · intro hx; exact hx.1 ⟨rfl, rfl⟩

/-- Counting `n` octets puts the account past its limit exactly when they do
not fit. -/
theorem violated_charge (w : Credit) (n : Nat) : (w.charge n).Violated ↔ ¬ w.Allows n := by
  unfold charge Violated Allows; push_cast; omega

theorem raise_limit (w : Credit) (limit : Nat) : (w.raise limit).limit = max w.limit limit := rfl

/-- A limit that does not increase is ignored. RFC 9000 section 4.1. -/
theorem raise_of_le (w : Credit) (limit : Nat) (h : (limit : Int) ≤ w.limit) : w.raise limit = w := by
  unfold raise; congr 1; omega

/-- Limits never move back under `raise`: the right edge does not shrink.
RFC 8684 section 3.3.4. -/
theorem le_raise (w : Credit) (limit : Nat) : w.limit ≤ (w.raise limit).limit := by
  unfold raise; simp only; omega

theorem grant_eq_some (w : Credit) (more max : Nat) (v : Credit) :
    w.grant more max = some v ↔ w.available + more ≤ max ∧ v = { w with limit := w.limit + more } := by
  unfold grant
  split
  · simp only [reduceCtorEq, false_iff, not_and]; intro h; omega
  · simp only [Option.some.injEq]; constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · intro h; exact h.2.symm

theorem available_grant (w v : Credit) (more max : Nat) (h : w.grant more max = some v) :
    v.available = w.available + more ∧ v.available ≤ max := by
  obtain ⟨hle, rfl⟩ := (grant_eq_some w more max v).mp h
  unfold available at *; simp only; constructor <;> omega

theorem shift_eq_some (w : Credit) (old new max : Nat) (v : Credit) :
    w.shift old new max = some v ↔
      w.available + new - old ≤ max ∧ v = { w with limit := w.limit + new - old } := by
  unfold shift
  split
  · simp only [reduceCtorEq, false_iff, not_and]; intro h; omega
  · simp only [Option.some.injEq]; constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · intro h; exact h.2.symm

theorem available_shift (w v : Credit) (old new max : Nat) (h : w.shift old new max = some v) :
    v.available = w.available + new - old ∧ v.available ≤ max := by
  obtain ⟨hle, rfl⟩ := (shift_eq_some w old new max v).mp h
  unfold available at *; simp only; constructor <;> omega

/-! ## Credit and the buffer

When the limit a receiver advertises is at or before its buffer's right
edge, as absolute stream offsets, every segment the sender may send fits:
RFC 9000 section 2.2 asks the receiver to "buffer any data that is received
out of order, up to the advertised flow control limit". -/

theorem fits_of_limit {α : Type} (b : ReceiveBuffer α) (w : Credit) (s : OffsetData α)
    (edge : w.limit ≤ b.rightEdge) (sent : (s.stop : Int) ≤ w.limit) : ¬ b.Overflows s :=
  b.not_overflows s (by omega)

#print axioms awaitsPositive_of_neg
#print axioms not_awaitsPositive_of_pos
#print axioms awaitsPositive_without_update
#print axioms awaitsPositive_of_zero
#print axioms nonneg_of_not_awaitsPositive
#print axioms allows_of_maySend
#print axioms maySend_iff_of_not_awaitsPositive
#print axioms maySend_iff_of_awaitsPositive
#print axioms not_maySend_of_awaitsPositive_of_pos
#print axioms not_maySend_blocked_of_awaitsPositive
#print axioms not_exceededBy_of_maySend

end Credit

end ByteStream
