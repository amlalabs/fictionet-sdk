import QuicConnSettle
import QuicTlsFit

/-!
# QUIC connection: a connection that hears nothing sends a bounded number of packets

RFC 9000 sections 12.3 and 13.2.1; RFC 9002 sections 2, 6.1 and 6.2.4.

With no packet from the peer and no Retry between two steps, a live connection
sends few packets in a number space, whatever it chooses to do:

* An ACK-only packet (one that does not count in flight) must cover an
  acknowledgment that is owed (`Step.send`'s `noAckLoop`, RFC 9000 section
  13.2.1), and it clears what it covers (`recordSend`). Only a packet from the
  peer makes a new acknowledgment owed. So the ACK-only packets are at most the
  acknowledgments owed at the start.
* A packet in flight takes a row of the sent table (`recordSend`), and the
  table holds at most `sentLimit` rows (`reachable_sent_held`). A row is freed
  only by its verdict (`.acked` or `.lost`), or when the space is discarded,
  which happens once (RFC 9001 section 4.9; a discarded space never gets keys
  back). So the packets in flight are at most the verdicts plus `sentLimit`.

`quiet_sends_bounded` is that count. `quiet_numbers_bounded` turns it into a
bound on how far the packet numbers of the space advance: each send moves
`next` by at most two (`Step.send`'s `skip`), and a failed seal closes the
connection (`Step.sealFailure`, the supervisor's Decision 1), so a window that
ends live holds none (`count_seal_live`). A quiet window therefore keeps `next`
within `2 * (owed + verdicts + sentLimit)` of where it started. The verdicts
are the peer's (an acknowledgment) or bounded by the PTO backoff
(`due_backoff`); bounding them is a separate step.

`quiet_sends_inventory` takes the owed acknowledgments at the start as their
exact list (`OwedInventory`), so the bound is the count the state holds.
-/

namespace QuicConnSpec

open QuicSpec

/-! ## Counting over a range -/

/-- How many `n < m` satisfy `f`. -/
def RangeCount (f : Nat → Bool) (m : Nat) : Nat :=
  ((List.range m).filter f).length

theorem range_count_succ (f : Nat → Bool) (m : Nat) :
    RangeCount f (m + 1) = RangeCount f m + (if f m then 1 else 0) := by
  unfold RangeCount
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases e : f m = true <;> simp [e]

theorem range_count_congr {f g : Nat → Bool} {m : Nat} (same : ∀ n, n < m → f n = g n) :
    RangeCount f m = RangeCount g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [range_count_succ, range_count_succ, ih (fun n lt => same n (by omega)),
        same m (by omega)]

/-- Two predicates that differ at most at `p` count at most one apart. -/
theorem range_count_le_one {f g : Nat → Bool} {m p : Nat}
    (same : ∀ n, n < m → n ≠ p → f n = g n) : RangeCount f m ≤ RangeCount g m + 1 := by
  induction m with
  | zero => simp [RangeCount]
  | succ m ih =>
      rw [range_count_succ, range_count_succ]
      by_cases e : m = p
      · subst e
        rw [range_count_congr (fun n lt => same n (by omega) (by omega))]
        split <;> split <;> omega
      · rw [same m (by omega) e]
        have := ih (fun n lt ne => same n (by omega) ne)
        split <;> omega

/-- A predicate that gains `p` and agrees elsewhere counts one more. -/
theorem range_count_gain {f g : Nat → Bool} {m p : Nat} (lt : p < m)
    (same : ∀ n, n < m → n ≠ p → f n = g n) (off : f p = false) (on : g p = true) :
    RangeCount f m + 1 ≤ RangeCount g m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [range_count_succ, range_count_succ]
      by_cases e : m = p
      · subst e
        rw [range_count_congr (fun n lt => same n (by omega) (by omega)), off, on]
        simp
      · rw [same m (by omega) e]
        have := ih (by omega) (fun n lt ne => same n (by omega) ne)
        split <;> omega

/-- Nothing in `[a, b)` satisfies `f`: the count stops at `a`. -/
theorem range_count_extend {f : Nat → Bool} {a b : Nat} (ab : a ≤ b)
    (none_ : ∀ n, a ≤ n → n < b → f n = false) : RangeCount f b = RangeCount f a := by
  induction b, ab using Nat.le_induction with
  | base => rfl
  | succ b ab ih =>
      rw [range_count_succ, none_ b ab (by omega), ih (fun n le lt => none_ n le (by omega))]
      simp

/-! ## Held rows -/

/-- A row that is neither acknowledged nor declared lost (`SentHeld`). -/
def HeldRow (rows : Nat → Option Sent) (n : Nat) : Bool :=
  match rows n with
  | some r => !r.acknowledged && !r.lost
  | none => false

/-- The held rows of `sp`. Rows lie below `next` (`FlightFacts.below`). -/
def HeldCount (s : Machine) (sp : Space) : Nat :=
  RangeCount (HeldRow (s.sent sp)) (s.next sp)

/-- The held rows of `sp`, plus `sentLimit` once the space is discarded. A
send of a row in flight raises it by one, a verdict lowers it by at most one,
and the discard of the space never lowers it (`step_row_credit`). -/
def RowCredit (s : Machine) (sp : Space) : Nat :=
  HeldCount s sp + if s.discarded sp = true then s.config.sentLimit else 0

theorem held_row_none {rows : Nat → Option Sent} {n : Nat} (e : rows n = none) :
    HeldRow rows n = false := by
  simp [HeldRow, e]

theorem held_count_le {s : Machine} (r : Reachable s) (sp : Space) :
    HeldCount s sp ≤ s.config.sentLimit := by
  have bound := reachable_sent_held r
  let rows := (List.range (s.next sp)).filter (HeldRow (s.sent sp))
  have len := bound (rows.map (fun n => (sp, n)))
    ((List.nodup_range.filter _).map (fun a b h => (Prod.mk.inj h).2))
    (by
      intro x member
      obtain ⟨n, inRows, rfl⟩ := List.mem_map.mp member
      have held := (List.mem_filter.mp inRows).2
      unfold HeldRow at held
      split at held
      · rename_i r e
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at held
        exact ⟨r, e, held.1, held.2⟩
      · cases held)
  rw [List.length_map] at len
  exact len

/-- RFC 9001 section 4.9: a discarded space never holds write keys again. -/
theorem reachable_discarded_keys {s : Machine} (r : Reachable s) (sp : Space)
    (gone : s.discarded sp = true) : s.writeKeys sp = false := by
  induction r with
  | start => simp [initial] at gone
  | @step s' t' ev out r h ih =>
      obtain ⟨-, newly, -, write⟩ := TlsFit.step_keys h
      rcases newly sp gone with old | ⟨-, w⟩
      · have before := ih old
        cases e : t'.writeKeys sp with
        | false => rfl
        | true =>
            rcases write sp e with w' | ⟨-, fresh⟩ | ⟨same, fresh, -⟩
            · rw [before] at w'; cases w'
            · rw [old] at fresh; cases fresh
            · rw [← same, old] at fresh; cases fresh
      · exact w

/-- A live connection holds no row of a discarded space. -/
theorem discarded_no_rows {s : Machine} (r : Reachable s) (live : Live s.phase) {sp : Space}
    (gone : s.discarded sp = true) (n : Nat) : s.sent sp n = none := by
  rcases reachable_key_facts r with closed | ⟨keyed, -⟩
  · exact absurd (closed ▸ live) (by simp [Live])
  · cases e : s.sent sp n with
    | none => rfl
    | some rec =>
        have := keyed sp n rec e
        rw [reachable_discarded_keys r sp gone] at this
        cases this

theorem discarded_held_zero {s : Machine} (r : Reachable s) (live : Live s.phase) {sp : Space}
    (gone : s.discarded sp = true) : HeldCount s sp = 0 := by
  unfold HeldCount
  rw [range_count_extend (Nat.zero_le _)
    (fun n _ _ => held_row_none (discarded_no_rows r live gone n))]
  rfl

theorem row_credit_le {s : Machine} (r : Reachable s) (live : Live s.phase) (sp : Space) :
    RowCredit s sp ≤ s.config.sentLimit := by
  unfold RowCredit
  by_cases gone : s.discarded sp = true
  · rw [discarded_held_zero r live gone]; simp [gone]
  · simp only [gone]; simpa using held_count_le r sp

/-- Two states with the same rows, numbers, discard flag and configuration have
the same credit. -/
theorem row_credit_congr {s t : Machine} {sp : Space} (sent : t.sent sp = s.sent sp)
    (next : t.next sp = s.next sp) (gone : t.discarded sp = s.discarded sp)
    (config : t.config = s.config) : RowCredit t sp = RowCredit s sp := by
  simp only [RowCredit, HeldCount, sent, next, gone, config]

/-- The numbers move up and no row is added: the credit is kept. -/
theorem row_credit_extend {s t : Machine} {sp : Space} (r : Reachable s)
    (sent : t.sent sp = s.sent sp) (next : s.next sp ≤ t.next sp)
    (gone : t.discarded sp = s.discarded sp) (config : t.config = s.config) :
    RowCredit t sp = RowCredit s sp := by
  simp only [RowCredit, HeldCount, sent, gone, config]
  rw [range_count_extend next (fun n le _ => held_row_none ((reachable_flight r).below sp n le))]

/-- Discarding space `y` keeps every space's credit, given the rows of `y` fit
the table and a space already discarded holds none. -/
theorem row_credit_discard {x : Machine} (y sp : Space) (held : HeldCount x y ≤ x.config.sentLimit)
    (empty : x.discarded y = true → HeldCount x y = 0) :
    RowCredit x sp ≤ RowCredit (discard x y) sp := by
  by_cases same : sp = y
  · subst same
    have zero : HeldCount (discard x sp) sp = 0 := by
      unfold HeldCount
      rw [range_count_extend (Nat.zero_le _) (fun n _ _ => held_row_none (by simp [discard]))]
      rfl
    unfold RowCredit
    rw [zero]
    simp only [discard, setAt_same, ↓reduceIte]
    by_cases g : x.discarded sp = true
    · rw [empty g]; simp [g]
    · simp only [g, Bool.false_eq_true, ↓reduceIte]; omega
  · apply Nat.le_of_eq
    symm
    apply row_credit_congr
    · simp [discard, setAt_other _ _ _ _ same]
    · simp [discard]
    · simp [discard, setAt_other _ _ _ _ same]
    · simp [discard]

/-- The discard premises for a reachable live state. -/
theorem discard_premises {s : Machine} (r : Reachable s) (live : Live s.phase) (y : Space) :
    HeldCount s y ≤ s.config.sentLimit ∧ (s.discarded y = true → HeldCount s y = 0) :=
  ⟨held_count_le r y, discarded_held_zero r live⟩

/-! ## Events counted -/

/-- A send in `sp` (any outcome). -/
def SendIn (sp : Space) : Event → Bool
  | .send space .. => decide (space = sp)
  | _ => false

/-- A send in `sp` of a packet that counts in flight, so a live connection
gives it a row (`Tracked`). -/
def TrackedSendIn (sp : Space) : Event → Bool
  | .send space _ _ _ frames => decide (space = sp) && CountsInFlight frames
  | _ => false

/-- A send in `sp` of a packet that does not count in flight: ACK-only, for a
live connection (`Step.send`'s `ackOnly`). -/
def AckOnlySendIn (sp : Space) : Event → Bool
  | .send space _ _ _ frames => decide (space = sp) && !CountsInFlight frames
  | _ => false

/-- A verdict on a packet of `sp`. -/
def VerdictIn (sp : Space) : Event → Bool
  | .acked space _ | .lost space _ => decide (space = sp)
  | _ => false

/-- A seal failure in `sp`. -/
def SealFailureIn (sp : Space) : Event → Bool
  | .sealFailure space _ => decide (space = sp)
  | _ => false

/-- Steps `k` in `[i, j)` whose event satisfies `p`. -/
def Count (tr : Trace) (p : Event → Bool) (i j : Nat) : Nat :=
  RangeCount (fun k => decide (i ≤ k) && p (tr.event k)) j

theorem count_self (tr : Trace) (p : Event → Bool) (i : Nat) : Count tr p i i = 0 := by
  unfold Count
  rw [range_count_extend (Nat.zero_le i) (fun n _ lt => by simp; omega)]
  rfl

theorem count_succ (tr : Trace) (p : Event → Bool) {i j : Nat} (ij : i ≤ j) :
    Count tr p i (j + 1) = Count tr p i j + (if p (tr.event j) then 1 else 0) := by
  unfold Count
  rw [range_count_succ]
  simp [ij]

theorem send_split (sp : Space) (e : Event) :
    (if SendIn sp e then 1 else 0) =
      (if TrackedSendIn sp e then 1 else 0) + (if AckOnlySendIn sp e then 1 else 0) := by
  cases e <;> simp [SendIn, TrackedSendIn, AckOnlySendIn]
  rename_i space _ _ _ frames
  by_cases e : space = sp <;> cases CountsInFlight frames <;> simp [e]

/-- A potential that each step in `[i, j)` raises by `pa` and lowers by at most
`pb` bounds the `pa` events by the `pb` events. -/
theorem window_sum (tr : Trace) (P : Nat → Nat) (pa pb : Event → Bool) {i j : Nat} (ij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j →
      P k + (if pa (tr.event k) then 1 else 0) ≤ P (k + 1) + (if pb (tr.event k) then 1 else 0)) :
    P i + Count tr pa i j ≤ P j + Count tr pb i j := by
  induction j, ij using Nat.le_induction with
  | base => rw [count_self, count_self]
  | succ j ij ih =>
      rw [count_succ tr pa ij, count_succ tr pb ij]
      have := ih (fun k le lt => step k le (by omega))
      have := step j ij (by omega)
      omega

/-- A potential that each step in `[i, j)` lowers by at least `pa` bounds the
`pa` events by its start. -/
theorem window_drop (tr : Trace) (P : Nat → Nat) (pa : Event → Bool) {i j : Nat} (ij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → P (k + 1) + (if pa (tr.event k) then 1 else 0) ≤ P k) :
    P j + Count tr pa i j ≤ P i := by
  induction j, ij using Nat.le_induction with
  | base => rw [count_self]; omega
  | succ j ij ih =>
      rw [count_succ tr pa ij]
      have := ih (fun k le lt => step k le (by omega))
      have := step j ij (by omega)
      omega

/-! ## What one step does -/

/-- The facts of a send that leaves the connection live. -/
theorem send_step {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (h : Step s (.send space number bytes header frames) out t) (live : Live t.phase) :
    t = recordSend s space number bytes header frames ∧ Live s.phase ∧ s.next space ≤ number ∧
      number ≤ s.next space + 1 ∧
      (frames.any Eliciting = false → ∃ owed deadline frame, s.ackOwed space owed = some deadline ∧
        frame ∈ frames ∧ frame.ackCovers owed = true) := by
  have liveS : Live s.phase := Classical.byContradiction fun d => step_not_live h d live
  cases h with
  | send =>
      refine ⟨rfl, liveS, (reserve_strict ‹Reserve _ _ _›).2.1,
        (show number ≤ s.next space + 1 by assumption), ?_⟩
      exact (show Live s.phase → frames.any Eliciting = false → ∃ owed deadline frame,
        s.ackOwed space owed = some deadline ∧ frame ∈ frames ∧ frame.ackCovers owed = true
        by assumption) liveS
  | exhaust => exact absurd live (by simp [silence, Live])
  | keysExhausted => exact absurd live (by simp [silence, Live])

/-- Without a packet from the peer, no acknowledgment becomes owed. -/
theorem step_owed_shrinks {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (noPacket : ∀ p, ev ≠ .packet p) (sp : Space) (n : Nat)
    (owed : (t.ackOwed sp n).isSome = true) : (s.ackOwed sp n).isSome = true := by
  have sentShrinks : ∀ {space : Space} {frames : List Frame},
      (sentOwed s space frames sp n).isSome = true → (s.ackOwed sp n).isSome = true := by
    intro space frames h
    unfold sentOwed at h
    by_cases b : sp = space
    · subst b
      rw [setAt_same] at h
      split at h
      · cases h
      · exact h
    · rwa [setAt_other _ _ _ _ b] at h
  cases h
  case receive => exact absurd rfl (noPacket _)
  case send =>
    rw [record_send_fields.1] at owed
    split at owed
    · by_cases a : sp = .initial
      · subst a; rw [setAt_same] at owed; cases owed
      · rw [setAt_other _ _ _ _ a] at owed; exact sentShrinks owed
    · exact sentShrinks owed
  case acked => rw [(acknowledge_fields _ _ _).1] at owed; exact owed
  case lost => rw [(lose_fields _ _).1] at owed; exact owed
  case completeServer =>
    by_cases a : sp = .handshake
    · subst a; simp [discard] at owed
    · simp only [discard, setAt_other _ _ _ _ a] at owed; exact owed
  all_goals exact owed

/-- An ACK-only packet clears an acknowledgment that was owed. -/
theorem ack_only_clears {s : Machine} {space : Space} {number bytes n : Nat} {header : Header}
    {frames : List Frame} {f : Frame} (frame : f ∈ frames) (covers : f.ackCovers n = true) :
    (recordSend s space number bytes header frames).ackOwed space n = none := by
  rw [record_send_fields.1]
  have any : (frames.any fun f => f.ackCovers n) = true := List.any_eq_true.mpr ⟨f, frame, covers⟩
  split
  · by_cases ini : space = .initial
    · subst ini; simp [setAt]
    · rw [setAt_other _ _ _ _ ini]
      simp only [sentOwed, setAt_same, any, ↓reduceIte]
  · simp only [sentOwed, setAt_same, any, ↓reduceIte]

theorem eliciting_counts {frames : List Frame} (off : CountsInFlight frames = false) :
    frames.any Eliciting = false := by
  unfold CountsInFlight at off
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨f, mem, el⟩ := List.any_eq_true.mp e
  have := List.any_eq_false.mp off f mem
  simp [el] at this

theorem filter_length_mono {p q : Nat → Bool} (h : ∀ a, p a = true → q a = true) (l : List Nat) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      cases hp : p x <;> cases hq : q x <;>
        simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        first | omega | (have := h x hp; rw [hq] at this; cases this)

theorem filter_length_lt {p q : Nat → Bool} (h : ∀ a, p a = true → q a = true) {l : List Nat}
    {m : Nat} (mem : m ∈ l) (off : p m = false) (on : q m = true) :
    (l.filter p).length + 1 ≤ (l.filter q).length := by
  induction l with
  | nil => cases mem
  | cons x xs ih =>
      by_cases e : x = m
      · subst e
        have rest := filter_length_mono h xs
        simp only [List.filter_cons, off, on, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have tail := ih (List.mem_of_ne_of_mem (Ne.symm e) mem)
        cases hp : p x <;> cases hq : q x <;>
          simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
          first | omega | (have := h x hp; rw [hq] at this; cases this)

/-- The acknowledgments owed in `sp` among `owed`. -/
def OwedLeft (s : Machine) (sp : Space) (owed : List Nat) : Nat :=
  (owed.filter (fun n => (s.ackOwed sp n).isSome)).length

/-- RFC 9000 section 13.2.1: without a packet from the peer, the owed
acknowledgments only shrink, and an ACK-only packet of a connection that stays
live clears one. -/
theorem step_owed_left {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (noPacket : ∀ p, ev ≠ .packet p) (live : Live t.phase) (sp : Space) (owed : List Nat)
    (within : ∀ n, (s.ackOwed sp n).isSome = true → n ∈ owed) :
    OwedLeft t sp owed + (if AckOnlySendIn sp ev then 1 else 0) ≤ OwedLeft s sp owed := by
  have shrinks := step_owed_shrinks h noPacket sp
  have le := filter_length_mono shrinks owed
  by_cases ackOnly : AckOnlySendIn sp ev = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ackOnly)]
    cases ev with
    | send space number bytes header frames =>
        simp only [AckOnlySendIn, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ackOnly
        obtain ⟨rfl, off⟩ := ackOnly
        obtain ⟨rfl, -, -, -, loop⟩ := send_step h live
        obtain ⟨m, d, f, owedM, mem, covers⟩ := loop (eliciting_counts off)
        exact filter_length_lt shrinks (within m (by simp [owedM]))
          (by simp [ack_only_clears mem covers]) (by simp [owedM])
    | _ => simp [AckOnlySendIn] at ackOnly
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ackOnly)]; exact le

/-- A send of a live connection: its own space gains a row if the packet is in
flight; a client's first Handshake packet discards Initial, whose rows fit the
table. -/
theorem row_credit_send {s : Machine} (r : Reachable s) (liveS : Live s.phase) (sp space : Space)
    {number bytes : Nat} {header : Header} {frames : List Frame} (above : s.next space ≤ number) :
    RowCredit s sp + (if TrackedSendIn sp (.send space number bytes header frames) then 1 else 0) ≤
      RowCredit (recordSend s space number bytes header frames) sp := by
  have flight := reachable_flight r
  have watched := send_frames_watched header.address s frames
  simp only [Watched, Prod.mk.injEq] at watched
  -- The packet's own effect, before the client's Initial discard.
  let target : Machine := { frames.foldl (sendFrameState header.address) s with
    next := setAt s.next space (number + 1),
    sent := if Tracked s frames then setAt s.sent space (setAt (s.sent space) number
      (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
      else s.sent }
  have gone : ∀ y, target.discarded y = s.discarded y := fun y => by
    show (frames.foldl (sendFrameState header.address) s).discarded y = _
    rw [watched.2.2.2.1]
  have cfg : target.config = s.config := send_frames_config header.address s frames
  have targetCredit : RowCredit s sp + (if TrackedSendIn sp (.send space number bytes header frames)
      then 1 else 0) ≤ RowCredit target sp := by
    by_cases tracked : TrackedSendIn sp (.send space number bytes header frames) = true
    · simp only [TrackedSendIn, Bool.and_eq_true, decide_eq_true_eq] at tracked
      obtain ⟨rfl, inFlight⟩ := tracked
      have tr : Tracked s frames = true := by simp [Tracked, liveS, inFlight]
      simp only [TrackedSendIn, decide_true, inFlight, Bool.and_self, ↓reduceIte]
      unfold RowCredit HeldCount
      rw [gone, cfg]
      have nextT : target.next space = number + 1 := by simp [target]
      have sentT : target.sent space = setAt (s.sent space) number
          (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩) := by
        simp [target, tr]
      rw [nextT, sentT]
      have gain := range_count_gain (f := HeldRow (s.sent space))
        (g := HeldRow (setAt (s.sent space) number
          (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩)))
        (show number < number + 1 by omega)
        (fun n _ ne => by simp [HeldRow, setAt, ne])
        (held_row_none (flight.below space number above))
        (by simp [HeldRow, setAt])
      have ext : RangeCount (HeldRow (s.sent space)) (number + 1) =
          RangeCount (HeldRow (s.sent space)) (s.next space) :=
        range_count_extend (by omega) (fun n le _ => held_row_none (flight.below space n le))
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false tracked)]
      apply Nat.le_of_eq
      symm
      apply row_credit_extend r _ _ (gone sp) cfg
      · by_cases same : sp = space
        · subst same
          have off : Tracked s frames = false := by
            simp only [TrackedSendIn, decide_true, Bool.true_and, Bool.not_eq_true] at tracked
            simp [Tracked, tracked]
          simp [target, off]
        · show (if Tracked s frames = true then _ else s.sent) sp = s.sent sp
          split
          · simp [setAt_other _ _ _ _ same]
          · rfl
      · by_cases same : sp = space
        · subst same; simp [target]; omega
        · simp [target, setAt_other _ _ _ _ same]
  refine Nat.le_trans targetCredit ?_
  simp only [recordSend]
  split
  · rename_i c
    have ne : Space.initial ≠ space := by rw [c.2]; decide
    have same : HeldCount target .initial = HeldCount s .initial := by
      unfold HeldCount
      have sentI : target.sent .initial = s.sent .initial := by
        show (if Tracked s frames = true then _ else s.sent) .initial = _
        split
        · simp [setAt_other _ _ _ _ ne]
        · rfl
      have nextI : target.next .initial = s.next .initial := by
        simp [target, setAt_other _ _ _ _ ne]
      rw [sentI, nextI]
    obtain ⟨held, empty⟩ := discard_premises r liveS .initial
    exact row_credit_discard .initial sp
      (by show HeldCount target .initial ≤ target.config.sentLimit; rw [same, cfg]; exact held)
      (fun g => by
        show HeldCount target .initial = 0
        have g' : target.discarded .initial = true := g
        rw [gone] at g'
        rw [same]; exact empty g')
  · exact Nat.le_of_eq (row_credit_congr rfl rfl rfl rfl).symm

theorem acknowledge_rows (x : Machine) (sp : Space) (fs : List Frame) :
    (acknowledge x sp fs).sent = x.sent ∧ (acknowledge x sp fs).next = x.next := by
  have v := acknowledge_flight_view x sp fs
  simp only [FlightView, Prod.mk.injEq] at v
  exact ⟨v.2.1, v.1⟩

theorem lose_rows (x : Machine) (record : Sent) :
    (lose x record).sent = x.sent ∧ (lose x record).next = x.next := by
  have v := lose_flight_view x record
  simp only [FlightView, Prod.mk.injEq] at v
  exact ⟨v.2.1, v.1⟩

theorem reserve_after {before number after : Nat} (h : Reserve before number after) :
    after = number + 1 := by
  cases h; rfl

/-- A verdict changes one row of its space. -/
theorem row_credit_verdict {s x : Machine} (r : Reachable s) (sp space : Space) {number : Nat}
    (row : Sent) (ev : Event) (verdict : VerdictIn space ev = true)
    (sent : x.sent = setAt s.sent space (setAt (s.sent space) number (some row)))
    (next : x.next = s.next) (gone : x.discarded = s.discarded) (cfg : x.config = s.config)
    (track : TrackedSendIn sp ev = false) (onSpace : VerdictIn sp ev = decide (space = sp)) :
    RowCredit s sp + (if TrackedSendIn sp ev then 1 else 0) ≤
      RowCredit x sp + (if VerdictIn sp ev then 1 else 0) := by
  have _ := r
  have _ := verdict
  rw [track, onSpace]
  unfold RowCredit HeldCount
  rw [next, gone, cfg, sent]
  by_cases same : sp = space
  · subst same
    simp only [setAt_same, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have le := range_count_le_one (f := HeldRow (s.sent sp))
      (g := HeldRow (setAt (s.sent sp) number (some row)))
      (m := s.next sp) (p := number) (fun n _ ne => by simp [HeldRow, setAt, ne])
    omega
  · have ne : space ≠ sp := Ne.symm same
    simp [setAt_other _ _ _ _ same, ne]

/-- RFC 9002 sections 2, 6.1 and 6.4; RFC 9001 section 4.9: a send in flight
raises the credit of its space by one, a verdict lowers it by at most one, and
nothing else lowers it. -/
theorem step_row_credit {s t : Machine} {ev : Event} {out : List Effect} (r : Reachable s)
    (h : Step s ev out t) (noPacket : ∀ p, ev ≠ .packet p)
    (noRetry : ∀ peer token, ev ≠ .retry peer token) (live : Live t.phase) (sp : Space) :
    RowCredit s sp + (if TrackedSendIn sp ev then 1 else 0) ≤
      RowCredit t sp + (if VerdictIn sp ev then 1 else 0) := by
  have liveS : Live s.phase := Classical.byContradiction fun d => step_not_live h d live
  cases ev with
  | send space number bytes header frames =>
      obtain ⟨rfl, -, above, -, -⟩ := send_step h live
      simp only [VerdictIn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact row_credit_send r liveS sp space above
  | acked space number =>
      cases h with
      | acked =>
          refine row_credit_verdict (number := number) r sp space ?row (.acked space number)
            (by simp [VerdictIn])
            ?_ ?_ ?_ ?_ (by simp [TrackedSendIn]) (by simp [VerdictIn])
          rotate_left
          · rw [(acknowledge_rows _ _ _).1]
          · rw [(acknowledge_rows _ _ _).2]
          · rw [(acknowledge_fields _ _ _).2.2]
          · rw [acknowledge_config]
  | lost space number =>
      cases h with
      | lost =>
          refine row_credit_verdict (number := number) r sp space ?lostRow (.lost space number)
            (by simp [VerdictIn])
            ?_ ?_ ?_ ?_ (by simp [TrackedSendIn]) (by simp [VerdictIn])
          rotate_left
          · rw [(lose_rows _ _).1]
          · rw [(lose_rows _ _).2]
          · rw [(lose_fields _ _).2.2]
          · rw [lose_config]
  | packet p => exact absurd rfl (noPacket p)
  | retry peer token => exact absurd rfl (noRetry peer token)
  | sealFailure space number =>
      cases h with
      | sealFailure =>
          -- Decision 1: a failed seal closes the connection.
          exact absurd live (by simp [closing, Live])
  | complete =>
      cases h
      case completeServer =>
        simp only [TrackedSendIn, VerdictIn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        obtain ⟨held, empty⟩ := discard_premises r liveS .handshake
        exact row_credit_discard .handshake sp held empty
      all_goals
        simp only [TrackedSendIn, VerdictIn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.le_of_eq (row_credit_congr rfl rfl rfl rfl).symm
  | _ =>
      cases h <;>
        simp only [TrackedSendIn, VerdictIn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] <;>
        exact Nat.le_of_eq (row_credit_congr rfl rfl rfl rfl).symm

/-- RFC 9000 sections 12.3 and 21.4 (the engine's `skip`): only a send or a seal
failure of `sp` moves its numbers, by at most two. -/
theorem step_next {s t : Machine} {ev : Event} {out : List Effect} (h : Step s ev out t)
    (noPacket : ∀ p, ev ≠ .packet p) (sp : Space) :
    t.next sp ≤ s.next sp + 2 * (if SendIn sp ev || SealFailureIn sp ev then 1 else 0) := by
  have kept : t.next sp = s.next sp → t.next sp ≤
      s.next sp + 2 * (if SendIn sp ev || SealFailureIn sp ev then 1 else 0) :=
    fun e => by rw [e]; exact Nat.le_add_right _ _
  cases ev with
  | send space number bytes header frames =>
      cases h with
      | send =>
          rw [record_send_next]
          have skip : number ≤ s.next space + 1 := by assumption
          by_cases same : sp = space
          · subst same; simp [SendIn]; omega
          · simp [setAt_other _ _ _ _ same]
      | exhaust => exact kept rfl
      | keysExhausted => exact kept rfl
  | sealFailure space number =>
      cases h with
      | sealFailure =>
          have skip : number ≤ s.next space + 1 := by assumption
          have e := reserve_after ‹Reserve _ _ _›
          by_cases same : sp = space
          · subst same; simp only [closing, setAt_same, e]; simp [SealFailureIn]; omega
          · simp [closing, setAt_other _ _ _ _ same]
  | packet p => exact absurd rfl (noPacket p)
  | acked =>
      cases h
      apply kept
      rw [(acknowledge_rows _ _ _).2]
  | lost =>
      cases h
      apply kept
      rw [(lose_rows _ _).2]
  | complete =>
      cases h
      case completeServer => exact kept (by simp [discard])
      all_goals exact kept rfl
  | _ => cases h <;> exact kept rfl

/-! ## Sums over a window -/

theorem count_send_split (tr : Trace) (sp : Space) {i j : Nat} (ij : i ≤ j) :
    Count tr (SendIn sp) i j = Count tr (TrackedSendIn sp) i j + Count tr (AckOnlySendIn sp) i j := by
  induction j, ij using Nat.le_induction with
  | base => simp [count_self]
  | succ j ij ih =>
      rw [count_succ tr _ ij, count_succ tr _ ij, count_succ tr _ ij, ih, send_split sp]
      omega

theorem window_next (tr : Trace) (sp : Space) {i j : Nat} (ij : i ≤ j) (j_le : j ≤ tr.steps)
    (quiet : ∀ k, i ≤ k → k < j → ∀ p, tr.event k ≠ .packet p) :
    (tr.state j).next sp ≤ (tr.state i).next sp +
      2 * (Count tr (SendIn sp) i j + Count tr (SealFailureIn sp) i j) := by
  induction j, ij using Nat.le_induction with
  | base => simp [count_self]
  | succ j ij ih =>
      have step := step_next (tr.step (show j < tr.steps by omega)) (quiet j ij (by omega)) sp
      have prev := ih (by omega) (fun k a b => quiet k a (by omega))
      rw [count_succ tr _ ij, count_succ tr _ ij]
      rcases Bool.eq_false_or_eq_true (SendIn sp (tr.event j)) with a | a <;>
        rcases Bool.eq_false_or_eq_true (SealFailureIn sp (tr.event j)) with b | b <;>
        simp only [a, b, Bool.or_true, Bool.or_false, ↓reduceIte,
          Bool.false_eq_true] at step ⊢ <;> omega

/-! ## The bounds -/

/-- RFC 9000 sections 12.3 and 13.2.1; RFC 9002 sections 2 and 6.4; RFC 9001
section 4.9. Between steps `i` and `j`, with no packet from the peer and no
Retry, a connection still live at `j` sends in a space at most the
acknowledgments owed at `i` (any list `owed` that holds them), plus the
verdicts on that space's packets in the window, plus `sentLimit`. -/
theorem quiet_sends_bounded (tr : Trace) {i j : Nat} (sp : Space) (order : i ≤ j)
    (j_le : j ≤ tr.steps)
    (quiet : ∀ k, i ≤ k → k < j → (∀ p, tr.event k ≠ .packet p) ∧
      ∀ peer token, tr.event k ≠ .retry peer token)
    (live : Live (tr.state j).phase) (owed : List Nat)
    (within : ∀ n, (tr.state i).ackOwed sp n ≠ none → n ∈ owed) :
    Count tr (SendIn sp) i j ≤
      owed.length + Count tr (VerdictIn sp) i j + (tr.state i).config.sentLimit := by
  have liveAt : ∀ k, k ≤ j → Live (tr.state k).phase := fun k kj =>
    Classical.byContradiction fun d => trace_not_live tr kj j_le d live
  have cfgAt : ∀ k, i ≤ k → k ≤ j → (tr.state k).config = (tr.state i).config := by
    intro k ik kj
    induction k, ik using Nat.le_induction with
    | base => rfl
    | succ k ik ih => rw [step_config (tr.step (by omega)), ih (by omega)]
  -- The owed acknowledgments only shrink, so they stay within `owed`.
  have shrinkAt : ∀ k, i ≤ k → k ≤ j → ∀ n, ((tr.state k).ackOwed sp n).isSome = true →
      ((tr.state i).ackOwed sp n).isSome = true := by
    intro k ik kj
    induction k, ik using Nat.le_induction with
    | base => exact fun _ h => h
    | succ k ik ih =>
        exact fun n h => ih (by omega) n
          (step_owed_shrinks (tr.step (by omega)) (quiet k ik (by omega)).1 sp n h)
  have owedSum := window_drop tr (fun k => OwedLeft (tr.state k) sp owed) (AckOnlySendIn sp)
    order (fun k ik kj =>
      step_owed_left (tr.step (by omega)) (quiet k ik kj).1 (liveAt (k + 1) (by omega)) sp owed
        (fun n h => within n (by
          have := shrinkAt k ik (by omega) n h
          intro e; rw [e] at this; cases this)))
  have rowSum := window_sum tr (fun k => RowCredit (tr.state k) sp) (TrackedSendIn sp)
    (VerdictIn sp) order (fun k ik kj =>
      step_row_credit (tr.reachable (by omega)) (tr.step (by omega)) (quiet k ik kj).1
        (quiet k ik kj).2 (liveAt (k + 1) (by omega)) sp)
  have split := count_send_split tr sp order
  have owedStart : OwedLeft (tr.state i) sp owed ≤ owed.length := List.length_filter_le _ _
  have creditEnd := row_credit_le (tr.reachable j_le) live sp
  rw [cfgAt j order (Nat.le_refl j)] at creditEnd
  omega

/-- A failed seal closes the connection (the engine's choice, RFC 9000
sections 10.2 and 20.1). -/
theorem seal_failure_not_live {s t : Machine} {sp : Space} {n : Nat} {out : List Effect}
    (h : Step s (.sealFailure sp n) out t) : ¬ Live t.phase := by
  cases h
  simp [closing, Live]

/-- So a window that ends live holds no seal failure. -/
theorem count_seal_live (tr : Trace) {i j : Nat} (sp : Space) (order : i ≤ j) (j_le : j ≤ tr.steps)
    (live : Live (tr.state j).phase) : Count tr (SealFailureIn sp) i j = 0 := by
  induction j, order using Nat.le_induction with
  | base => exact count_self tr _ i
  | succ j ij ih =>
      have prevLive : Live (tr.state j).phase :=
        Classical.byContradiction fun d => trace_not_live tr (Nat.le_succ j) j_le d live
      have none_ : SealFailureIn sp (tr.event j) = false := by
        have h := tr.step (show j < tr.steps by omega)
        cases e : tr.event j with
        | sealFailure space number =>
            rw [e] at h
            exact absurd live (seal_failure_not_live h)
        | _ => rfl
      rw [count_succ tr _ ij, ih (by omega) prevLive, none_]
      rfl

/-- RFC 9000 sections 12.3 and 17.1: in the same window the packet numbers of
the space advance by at most twice the sends `quiet_sends_bounded` allows. No
seal failure lies in the window (`count_seal_live`). -/
theorem quiet_numbers_bounded (tr : Trace) {i j : Nat} (sp : Space) (order : i ≤ j)
    (j_le : j ≤ tr.steps)
    (quiet : ∀ k, i ≤ k → k < j → (∀ p, tr.event k ≠ .packet p) ∧
      ∀ peer token, tr.event k ≠ .retry peer token)
    (live : Live (tr.state j).phase) (owed : List Nat)
    (within : ∀ n, (tr.state i).ackOwed sp n ≠ none → n ∈ owed) :
    (tr.state j).next sp ≤ (tr.state i).next sp + 2 * (owed.length +
      Count tr (VerdictIn sp) i j + (tr.state i).config.sentLimit) := by
  have sends := quiet_sends_bounded tr sp order j_le quiet live owed within
  have moved := window_next tr sp order j_le (fun k a b => (quiet k a b).1)
  have none_ := count_seal_live tr sp order j_le live
  omega

/-- The owed acknowledgments of `sp`, listed once each. -/
def OwedInventory (s : Machine) (sp : Space) (ids : List Nat) : Prop :=
  ids.Nodup ∧ ∀ n, n ∈ ids ↔ s.ackOwed sp n ≠ none

/-- `quiet_sends_bounded` with the owed acknowledgments at `i` as the exact
list the state holds. -/
theorem quiet_sends_inventory (tr : Trace) {i j : Nat} (sp : Space) (order : i ≤ j)
    (j_le : j ≤ tr.steps)
    (quiet : ∀ k, i ≤ k → k < j → (∀ p, tr.event k ≠ .packet p) ∧
      ∀ peer token, tr.event k ≠ .retry peer token)
    (live : Live (tr.state j).phase) {ids : List Nat} (inventory : OwedInventory (tr.state i) sp ids) :
    Count tr (SendIn sp) i j ≤
      ids.length + Count tr (VerdictIn sp) i j + (tr.state i).config.sentLimit :=
  quiet_sends_bounded tr sp order j_le quiet live ids (fun n hn => (inventory.2 n).mpr hn)

#print axioms reachable_discarded_keys
#print axioms discarded_no_rows
#print axioms step_owed_left
#print axioms step_row_credit
#print axioms step_next
#print axioms quiet_sends_bounded
#print axioms quiet_numbers_bounded
#print axioms count_seal_live
#print axioms quiet_sends_inventory

end QuicConnSpec
