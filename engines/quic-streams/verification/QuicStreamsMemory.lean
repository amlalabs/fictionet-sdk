module
public import QuicStreamsEngineSpec
public import Mathlib.Data.Set.Card
@[expose] public section

/-!
# QUIC streams: memory bound (spec done check 1)

Every piece of `Machine` state that an untrusted peer can make grow stays
under a limit this endpoint set, in every state reachable from `Initial` by
`MachineStep`:

* streams: a stream exists only below its type's cumulative count, and that
  count never passes `nameLimit`, itself at most 2^60 (RFC 9000 sections 4.6
  and 19.11);
* receive buffers: a buffered byte lies below the stream's highest offset,
  which never passes `receiveLimit` (4.1, 19.10), and the highest offsets of
  all streams together never pass `receiveMaxData` (4.1, 19.9);
* sender bookkeeping (sent, acknowledged and lost offsets) lies below
  `emitted`, which never passes the bytes the application wrote, themselves
  inside the peer's stream limit (4.1).

`peer_step_limits` then shows the limits themselves are out of the peer's
reach: a received frame, an acknowledgement, a loss report, a tick or a close
changes neither `receiveMaxData`, nor the stream-count limit of a type the
peer opens, nor the receive limit or written bytes of any stream. They move
only when this endpoint advertises more (`MachineStep.maxData`, `.maxStreams`,
`StreamStep.advertiseStreamData`) or its application writes.
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- The states an engine can be in: any state reached from a valid start by
any transitions, whatever the peer, the application and recovery do. -/
inductive Reachable : Machine → Prop where
  | start {m : Machine} (h : Initial m) : Reachable m
  | step {m m' : Machine} {a : Action} {e : List Effect}
      (r : Reachable m) (h : MachineStep m a e m') : Reachable m'

/-- Per-stream storage facts. -/
structure StreamBounded (s : Stream) : Prop where
  highBelow : s.high ≤ s.receiveLimit
  receiveLimitBound : s.receiveLimit < bound
  finalHigh : ∀ size, s.finalSize = some size → s.high = size
  buffered : ∀ i b, s.receiveBytes i = some b → i < s.high
  readBelow : s.read ≤ s.high
  deliveredRange : ∀ i, s.delivered i → i < s.high
  emittedBelow : s.emitted ≤ s.sendBytes.length
  sentEmitted : ∀ i, s.sent i → i < s.emitted
  acknowledgedSent : ∀ i, s.acknowledged i → s.sent i
  lostSent : ∀ i, s.lostBytes i → s.sent i
  reserved : s.sendBytes.length + s.writeCredit ≤ s.peerLimit
  peerLimitBound : s.peerLimit < bound

/-- Storage facts of the whole machine. -/
structure Bounded (m : Machine) : Prop where
  valid : Valid m
  names : Names m
  streams : ∀ id s, m.streams id = some s → StreamBounded s
  received : received m ≤ m.receiveMaxData
  receiveMaxBound : m.receiveMaxData < bound

/-! ## Sums -/

theorem total_congr {m m' : Machine} {f : Stream → Nat}
    (h : ∀ i, ((m'.streams i).map f).getD 0 = ((m.streams i).map f).getD 0) :
    total m' f = total m f := by
  unfold total
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem received_replace {m : Machine} {id : Nat} {s t : Stream}
    (member : m.streams id = some s) (same : t.high = s.high) :
    received (replace m id t) = received m := by
  unfold received
  apply total_congr
  intro i
  by_cases h : i = id
  · subst h; simp [replace, member, same]
  · simp [replace, Function.update, h]

theorem received_openThrough (m : Machine) (id : Nat) :
    received (openThrough m id) = received m := by
  unfold received
  apply total_congr
  intro i
  cases h : m.streams i with
  | some s => simp [openThrough, h]
  | none =>
    simp only [openThrough, h]
    split <;> simp [initial]

/-! ## Streams -/

theorem ite_le_both {p : Prop} [Decidable p] {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    (if p then a else b) ≤ c := by
  split <;> assumption

theorem initial_bounded (m : Machine) (v : Valid m) (j : Nat) : StreamBounded (initial m j) := by
  obtain ⟨lp, pp⟩ := v
  have hb : 0 < bound := by unfold bound; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [initial] <;> try simp
  · unfold initialReceiveLimit
    split
    · split
      · exact hb
      · exact lp.uni
    · split
      · exact lp.bidiLocal
      · exact lp.bidiRemote
  · unfold initialSendLimit
    split
    · split
      · exact pp.uni
      · exact hb
    · split
      · exact pp.bidiRemote
      · exact pp.bidiLocal

/-- A local stream operation keeps the storage facts, the stream's name, its
highest received offset, its receive limit unless this endpoint advertises
more, and its written bytes unless the application writes. -/
theorem streamStep_bounded {s t : Stream} {a : Action} {e : List Effect}
    (h : StreamStep s a e t) (b : StreamBounded s) :
    StreamBounded t ∧ t.id = s.id ∧ t.high = s.high := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b
  cases h
  case deliveryMode => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case requestWrite => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case priority => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case grant live notFinished requested credit =>
    exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, by simpa [Nat.add_assoc] using credit, b12⟩,
      rfl, rfl⟩
  case write bytes live notFinished credit =>
    refine ⟨⟨b1, b2, b3, b4, b5, b6, ?_, b8, b9, b10, ?_, b12⟩, rfl, rfl⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
  case finish =>
    refine ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, b12⟩, rfl, rfl⟩
    simp only; omega
  case transmit offset bytes fin next content empty unacknowledged unacknowledgedFin permission
      credit final range finished resend phase =>
    refine ⟨⟨b1, b2, b3, b4, b5, b6, ?_, ?_, ?_, ?_, b11, b12⟩, rfl, rfl⟩
    · have := content.1
      simp only; omega
    · intro i hi
      simp only at hi ⊢
      rcases hi with hi | hi
      · have := b8 i hi; omega
      · omega
    · intro i hi
      exact Or.inl (b9 i hi)
    · intro i hi
      exact Or.inl (b10 i hi.1)
  case blocked => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case reset =>
    refine ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, b12⟩, rfl, rfl⟩
    simp only [resetSend]; omega
  case retransmitReset => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case read => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case notifyReadable => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case deliver bytes live ordered accepting credit nonempty content range =>
    refine ⟨⟨b1, b2, b3, b4, range, ?_, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
    intro i hi
    simp only at hi ⊢
    rcases hi with hi | hi
    · exact b6 i hi
    · omega
  case deliverAt offset bytes live unordered accepting credit nonempty range content unread =>
    refine ⟨⟨b1, b2, b3, b4, read_prefix_bounded, ?_, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
    intro i hi
    simp only at hi ⊢
    rcases hi with hi | hi
    · exact b6 i hi
    · omega
  case endRead => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case readReset => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case stop =>
    refine ⟨⟨b1, b2, b3, b4, ?_, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
    simp only; split <;> omega
  case retransmitStop => exact ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
  case discard =>
    refine ⟨⟨b1, b2, b3, b4, ?_, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
    simp only; split <;> omega
  case advertiseStreamData maximum phase range =>
    refine ⟨⟨?_, ?_, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩, rfl, rfl⟩
    · simp only; omega
    · simp only; omega

/-- An accepted STREAM frame keeps the storage facts: the new highest offset
is inside the receive limit this endpoint advertised (RFC 9000 section 4.1). -/
theorem receiveData_bounded {c : Choice} {s t : Stream} {offset : Nat} {bytes : List UInt8}
    {fin : Bool} (h : receiveData c s offset bytes fin = .ok t) (b : StreamBounded s) :
    StreamBounded t ∧ t.id = s.id ∧ t.receiveLimit = s.receiveLimit ∧
      t.sendBytes = s.sendBytes := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b
  unfold receiveData at h
  split_ifs at h with h1 h2 h3 h4
  have consistent : ConsistentSize s (offset + bytes.length) fin := h3
  obtain rfl := Except.ok.inj h
  refine ⟨⟨?_, b2, ?_, ?_, ?_, ?_, b7, b8, b9, b10, b11, b12⟩, rfl, rfl, rfl⟩
  · simp only [dataStream]; omega
  · intro size hs
    simp only [dataStream] at hs ⊢
    cases fin with
    | true =>
      simp only [ite_true, Option.some.injEq] at hs
      have := consistent.2 rfl
      omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hs
      have := (consistent.1 size hs).1
      have := b3 size hs
      omega
  · intro i byte hi
    simp only [dataStream] at hi ⊢
    split at hi
    · unfold insertBytes at hi
      cases old : s.receiveBytes i with
      | some first => have := b4 i first old; omega
      | none =>
        simp only [old] at hi
        split at hi
        · have := (List.getElem?_eq_some_iff.mp hi).1; omega
        · cases hi
    · have := b4 i byte hi; omega
  · have key : (if fin = true then some (offset + bytes.length) else s.finalSize).getD s.read ≤
        max s.high (offset + bytes.length) := by
      cases fin with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases known : s.finalSize with
        | none => simp only [Option.getD_none]; omega
        | some size => have := b3 size known; simp only [Option.getD_some]; omega
    have plain : s.read ≤ max s.high (offset + bytes.length) := by omega
    exact ite_le_both key plain
  · intro i hi
    have := b6 i hi
    simp only [dataStream]; omega

/-- An accepted RESET_STREAM keeps the storage facts: its final size is inside
the receive limit (RFC 9000 sections 4.1 and 4.5). -/
theorem receiveReset_bounded {c : Choice} {s t : Stream} {error size : Nat}
    (h : receiveReset c s error size = .ok t) (b : StreamBounded s) :
    StreamBounded t ∧ t.id = s.id ∧ t.receiveLimit = s.receiveLimit ∧
      t.sendBytes = s.sendBytes := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b
  unfold receiveReset at h
  split_ifs at h with h1 h2 h3
  have consistent : ConsistentSize s size true := h2
  have grows : s.high ≤ size := consistent.2 rfl
  obtain rfl := Except.ok.inj h
  refine ⟨⟨?_, b2, ?_, ?_, ?_, ?_, b7, b8, b9, b10, b11, b12⟩, rfl, rfl, rfl⟩
  · simp only [resetStream]; omega
  · intro size' hs
    simp only [resetStream, Option.some.injEq] at hs ⊢
    exact hs
  · intro i byte hi
    have := b4 i byte hi
    simp only [resetStream]; omega
  · simp only [resetStream]; omega
  · intro i hi
    have := b6 i hi
    simp only [resetStream]; omega

/-! ## The machine -/

/-- The storage facts read only the parameters, the streams, the name counters
and the receive limits. -/
theorem bounded_of_same {m m' : Machine} (b : Bounded m)
    (h1 : m'.localParameters = m.localParameters) (h2 : m'.peerParameters = m.peerParameters)
    (h3 : m'.streams = m.streams) (h4 : m'.nextNames = m.nextNames)
    (h5 : m'.nameLimit = m.nameLimit) (h6 : m'.receiveMaxData = m.receiveMaxData) :
    Bounded m' := by
  have sum : received m' = received m := by unfold received total; rw [h3]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold Valid; rw [h1, h2]; exact b.valid
  · rw [h3, h4]; exact b.names.keyed
  · rw [h4, h5]; exact b.names.limits
  · rw [h3, h4]; exact b.names.lower
  · rw [h3]; exact b.streams
  · rw [sum, h6]; exact b.received
  · rw [h6]; exact b.receiveMaxBound

theorem replace_bounded {m : Machine} {id : Nat} {s t : Stream} (b : Bounded m)
    (member : m.streams id = some s) (tb : StreamBounded t) (tid : t.id = s.id)
    (sum : received (replace m id t) ≤ m.receiveMaxData) : Bounded (replace m id t) := by
  have key := b.names.keyed id s member
  refine ⟨b.valid, ⟨?_, b.names.limits, ?_⟩, ?_, sum, b.receiveMaxBound⟩
  · intro j u hu
    by_cases hj : j = id
    · subst hj
      simp only [replace, Function.update_self, Option.some.injEq] at hu
      subst hu
      exact ⟨tid.trans key.1, key.2⟩
    · simp only [replace, Function.update_of_ne hj] at hu
      exact b.names.keyed j u hu
  · intro kind n hk hn
    by_cases hj : 4 * n + kind = id
    · simp [replace, hj]
    · simp only [replace, Function.update_of_ne hj]
      exact b.names.lower kind n hk hn
  · intro j u hu
    by_cases hj : j = id
    · subst hj
      simp only [replace, Function.update_self, Option.some.injEq] at hu
      subst hu
      exact tb
    · simp only [replace, Function.update_of_ne hj] at hu
      exact b.streams j u hu

/-- Replacing a stream by one with the same name and highest offset. -/
theorem replace_bounded_same {m : Machine} {id : Nat} {s t : Stream} (b : Bounded m)
    (member : m.streams id = some s) (tb : StreamBounded t) (tid : t.id = s.id)
    (same : t.high = s.high) : Bounded (replace m id t) :=
  replace_bounded b member tb tid (by rw [received_replace member same]; exact b.received)

/-- Creating the streams up to a name inside the advertised stream limit keeps
the storage facts (RFC 9000 sections 3.2 and 4.6). -/
theorem openThrough_bounded {m : Machine} {id : Nat} (b : Bounded m) (small : id < bound)
    (limit : id / 4 < m.nameLimit (id % 4)) : Bounded (openThrough m id) := by
  refine ⟨b.valid, ⟨?_, ?_, ?_⟩, ?_, ?_, b.receiveMaxBound⟩
  · intro j u hu
    simp only [openThrough] at hu ⊢
    cases old : m.streams j with
    | some v =>
      simp only [old, Option.some.injEq] at hu
      subst hu
      have := b.names.keyed j v old
      refine ⟨this.1, this.2.1, ?_⟩
      split <;> omega
    | none =>
      simp only [old] at hu
      split at hu
      · rename_i cond
        obtain rfl := Option.some.inj hu
        refine ⟨rfl, by omega, ?_⟩
        rw [ite_eq_left cond.1]
        omega
      · cases hu
  · intro kind hk
    have := b.names.limits kind hk
    simp only [openThrough]
    split
    · rename_i same
      subst same
      exact ⟨by omega, this.2⟩
    · exact this
  · intro kind n hk hn
    simp only [openThrough] at hn ⊢
    cases old : m.streams (4 * n + kind) with
    | some v => simp
    | none =>
      have fresh : ¬ n < m.nextNames kind := by
        intro below
        have := b.names.lower kind n hk below
        simp [old] at this
      split at hn
      · rename_i same
        subst same
        have h1 : (4 * n + id % 4) % 4 = id % 4 := by omega
        have h2 : (4 * n + id % 4) / 4 = n := by omega
        simp only [h1, h2, true_and]
        rw [ite_eq_left ⟨by omega, by omega⟩]
        simp
      · exact absurd hn fresh
  · intro j u hu
    simp only [openThrough] at hu
    cases old : m.streams j with
    | some v =>
      simp only [old, Option.some.injEq] at hu
      subst hu
      exact b.streams j v old
    | none =>
      simp only [old] at hu
      split at hu
      · obtain rfl := Option.some.inj hu
        exact initial_bounded m b.valid j
      · cases hu
  · rw [received_openThrough]
    exact b.received

/-- What `prepare` hands on: a bounded machine holding the stream, with every
limit as before. -/
theorem prepare_bounded {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (b : Bounded m) (h : prepare m id sending = .ok (p, s, events)) :
    Bounded p ∧ p.streams id = some s ∧ p.receiveMaxData = m.receiveMaxData := by
  unfold prepare at h
  by_cases h1 : id ≥ bound
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (id % 4 ≥ 2 ∧ Local m id ≠ sending)
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  cases old : m.streams id with
  | some v =>
    simp only [old, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨b, old, rfl⟩
  | none =>
    simp only [old] at h
    by_cases h3 : Local m id = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : id / 4 ≥ m.nameLimit (id % 4)
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    have fresh : ¬ id / 4 < m.nextNames (id % 4) := by
      intro below
      have := b.names.lower (id % 4) (id / 4) (by omega) below
      rw [Nat.div_add_mod] at this
      simp [old] at this
    refine ⟨openThrough_bounded b (by omega) (by omega), ?_, rfl⟩
    have least : m.nextNames (id % 4) ≤ id / 4 := by omega
    simp [openThrough, old, least]

theorem commit_bounded {p m' : Machine} {id : Nat} {s : Stream} {events out : List Effect}
    {r : Except Error Stream} (b : Bounded p) (member : p.streams id = some s)
    (ok : ∀ t, r = .ok t → StreamBounded t ∧ t.id = s.id)
    (h : commit p id events r = .ok (m', out)) : Bounded m' := by
  cases r with
  | error e => simp [commit] at h
  | ok t =>
    simp only [commit] at h
    split_ifs at h with fits
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨tb, tid⟩ := ok t rfl
    exact replace_bounded b member tb tid fits

/-- Every accepted frame keeps the storage facts. -/
theorem receiveFrame_bounded {c : Choice} {m m' : Machine} {f : Frame} {out : List Effect}
    (b : Bounded m) (h : receiveFrame c m f = .ok (m', out)) : Bounded m' := by
  cases f with
  | stream id offset bytes fin =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      exact commit_bounded pb member
        (fun t ht => let r := receiveData_bounded ht (pb.streams id s member); ⟨r.1, r.2.1⟩) h
  | resetStream id error size =>
    simp only [receiveFrame] at h
    split_ifs at h with ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact b
    · split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
        exact commit_bounded pb member
          (fun t ht => let r := receiveReset_bounded ht (pb.streams id s member); ⟨r.1, r.2.1⟩) h
  | stopSending id error =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := pb.streams id s member
      have outcome :
          m' = replace p id (resetSend { s with peerStop := s.peerStop.or (some error) }
            (c.resetCode.getD error)) ∨
          m' = replace p id { ({ s with peerStop := s.peerStop.or (some error) } : Stream) with
            resetRequested := some (c.resetCode.getD error) } ∨
          m' = replace p id { s with peerStop := s.peerStop.or (some error) } := by
        split_ifs at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, -⟩ := h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      rcases outcome with rfl | rfl | rfl
      · refine replace_bounded_same pb member
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, b12⟩ rfl rfl
        simp only [resetSend]; omega
      · exact replace_bounded_same pb member
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
      · exact replace_bounded_same pb member
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
  | maxStreamData id maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := pb.streams id s member
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine replace_bounded_same pb member
        ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, ?_, ?_⟩ rfl rfl
      · simp only; omega
      · simp only; omega
  | streamDataBlocked id maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact b
    · split at h
      · cases h
      · rename_i p s events prepared
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact (prepare_bounded b prepared).1
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact bounded_of_same b rfl rfl rfl rfl rfl rfl
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨b.valid, ⟨b.names.keyed, ?_, b.names.lower⟩, b.streams, b.received, b.receiveMaxBound⟩
    intro kind hk
    have := b.names.limits kind hk
    simp only [raiseOwnLimit]
    split <;> omega
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact b
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact b

/-- Every frame from the peer, valid or not, with any receiver choice. -/
theorem input_bounded (c : Choice) {m : Machine} (f : Frame) (b : Bounded m) :
    Bounded (input c m f).1 := by
  unfold input
  split_ifs with closed
  · exact b
  · split
    · rename_i result ok
      exact receiveFrame_bounded b (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split_ifs
      · exact b
      · exact bounded_of_same b rfl rfl rfl rfl rfl rfl

theorem acknowledge_bounded {m : Machine} (f : Frame) (b : Bounded m) :
    Bounded (acknowledge m f) := by
  unfold acknowledge
  split_ifs with closed
  · exact b
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact b
      | some s =>
        simp only
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams id s member
        unfold acknowledgeStream
        split_ifs with sent
        · refine replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, ?_, b10, b11, b12⟩ rfl rfl
          intro i hi
          simp only at hi
          rcases hi with hi | hi
          · exact b9 i hi
          · exact sent i hi.1 hi.2
        · exact replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
    | resetStream id error size =>
      simp only
      cases member : m.streams id with
      | none => exact b
      | some s =>
        simp only
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams id s member
        split_ifs
        · exact replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
        · exact b
    | stopSending id error =>
      simp only
      cases member : m.streams id with
      | none => exact b
      | some s =>
        simp only
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams id s member
        split_ifs
        · exact replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
        · exact b
    | maxStreamData id maximum =>
      simp only
      cases member : m.streams id with
      | none => exact b
      | some s =>
        simp only
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams id s member
        exact replace_bounded_same b member
          ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
    | maxData maximum => exact bounded_of_same b rfl rfl rfl rfl rfl rfl
    | maxStreams dir maximum =>
      exact bounded_of_same b rfl rfl rfl rfl rfl rfl
    | dataBlocked maximum => exact b
    | streamDataBlocked id maximum => exact b
    | streamsBlocked dir maximum => exact b

theorem lose_bounded {m : Machine} (f : Frame) (b : Bounded m) : Bounded (lose m f).1 := by
  unfold lose
  split_ifs with closed
  · exact b
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact b
      | some s =>
        simp only
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams id s member
        have lostSent : ∀ i, (s.lostBytes i ∨
            (offset ≤ i ∧ i < offset + bytes.length ∧ s.sent i ∧ ¬ s.acknowledged i)) → s.sent i := by
          intro i hi
          rcases hi with hi | hi
          · exact b10 i hi
          · exact hi.2.2.1
        split_ifs
        · refine replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, lostSent, ?_, b12⟩ rfl rfl
          simp only [resetSend]; omega
        · exact replace_bounded_same b member
            ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, lostSent, b11, b12⟩ rfl rfl
    | resetStream id error size => exact b
    | stopSending id error => exact b
    | maxStreamData id maximum => exact b
    | maxData maximum => exact b
    | maxStreams dir maximum => exact b
    | dataBlocked maximum => exact b
    | streamDataBlocked id maximum => exact b
    | streamsBlocked dir maximum => exact b

theorem initial_machine_bounded {m : Machine} (h : Initial m) : Bounded m := by
  obtain ⟨server, lp, pp, period, lpv, ppv, -, rfl⟩ := h
  refine ⟨⟨lpv, ppv⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, lpv.maxData⟩
  · intro id s hs
    simp [init] at hs
  · intro kind _
    refine ⟨Nat.zero_le _, ?_⟩
    simp only [init, initialNameLimit]
    split
    · split
      · exact ppv.streamsUni
      · exact lpv.streamsUni
    · split
      · exact ppv.streamsBidi
      · exact lpv.streamsBidi
  · intro kind n _ hn
    simp [init] at hn
  · intro id s hs
    simp [init] at hs
  · have zero : received (init server lp pp period) = 0 := by
      unfold received total
      apply Finset.sum_eq_zero
      intro i _
      simp [init]
    rw [zero]
    exact Nat.zero_le _

/-- Every transition keeps the storage facts. -/
theorem step_bounded {m m' : Machine} {a : Action} {e : List Effect}
    (h : MachineStep m a e m') (b : Bounded m) : Bounded m' := by
  cases h with
  | receive valid => exact input_bounded _ _ b
  | stream live member step priority sendCredit reserved =>
    obtain ⟨tb, tid, same⟩ := streamStep_bounded step (b.streams _ _ member)
    exact replace_bounded_same b member tb tid same
  | «open» live kind credit name =>
    rename_i k dir streamId
    have hk : k < 4 := by subst kind; split <;> split <;> omega
    have small : streamBound * 4 = bound := by unfold streamBound bound; norm_num
    have hdiv : streamId / 4 = m.nextNames k := by omega
    have hmod : streamId % 4 = k := by omega
    have opened := openThrough_bounded (id := streamId) b (by omega)
      (by rw [hdiv, hmod]; exact credit.1)
    exact bounded_of_same opened rfl rfl rfl rfl rfl rfl
  | blocked live kind limit => exact bounded_of_same b rfl rfl rfl rfl rfl rfl
  | cancelOpen => exact bounded_of_same b rfl rfl rfl rfl rfl rfl
  | notifyWriteBlocked live member waiting blocked first =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams _ _ member
    exact replace_bounded_same b member
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
  | accept live kind => exact bounded_of_same b rfl rfl rfl rfl rfl rfl
  | maxData live range =>
    refine ⟨b.valid, ⟨b.names.keyed, b.names.limits, b.names.lower⟩, b.streams, ?_, ?_⟩
    · exact le_trans b.received (le_max_left _ _)
    · have := b.receiveMaxBound
      simp only; omega
  | maxStreams live kind range =>
    refine ⟨b.valid, ⟨b.names.keyed, ?_, b.names.lower⟩, b.streams, b.received, b.receiveMaxBound⟩
    intro j hj
    have := b.names.limits j hj
    simp only
    split
    · rename_i same; subst same; omega
    · exact this
  | dataBlocked live atLimit waiting => exact b
  | streamsBlocked live kind atLimit waiting => exact b
  | retire live member send receive first =>
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b.streams _ _ member
    exact replace_bounded_same b member
      ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ rfl rfl
  | closed => exact bounded_of_same b rfl rfl rfl rfl rfl rfl
  | acknowledge => exact acknowledge_bounded _ b
  | lost => exact lose_bounded _ b
  | tick => exact bounded_of_same b rfl rfl rfl rfl rfl rfl

/-- Spec done check 1: the storage facts hold in every reachable state. -/
theorem reachable_bounded {m : Machine} (r : Reachable m) : Bounded m := by
  induction r with
  | start h => exact initial_machine_bounded h
  | step _ h ih => exact step_bounded h ih

/-! ## The bounds, counted -/

/-- Streams of one type never outnumber that type's stream limit, which is at
most 2^60 (RFC 9000 sections 4.6 and 19.11). For a type the peer opens the
limit is the one this endpoint advertised. -/
theorem stream_count_bound {m : Machine} (r : Reachable m) (k : Nat) (hk : k < 4) :
    Set.ncard {id | (m.streams id).isSome ∧ id % 4 = k} ≤ m.nameLimit k ∧
      m.nameLimit k ≤ streamBound := by
  have b := reachable_bounded r
  refine ⟨?_, (b.names.limits k hk).2⟩
  have sub : {id | (m.streams id).isSome ∧ id % 4 = k} ⊆
      (fun n => 4 * n + k) '' (Finset.range (m.nextNames k) : Set Nat) := by
    rintro id ⟨present, kind⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp present
    have below := (b.names.keyed id s hs).2.2
    rw [kind] at below
    refine ⟨id / 4, ?_, ?_⟩
    · simpa using below
    · show 4 * (id / 4) + k = id
      omega
  calc Set.ncard {id | (m.streams id).isSome ∧ id % 4 = k}
      ≤ Set.ncard ((fun n => 4 * n + k) '' (Finset.range (m.nextNames k) : Set Nat)) :=
        Set.ncard_le_ncard sub ((Finset.finite_toSet _).image _)
    _ ≤ Set.ncard (Finset.range (m.nextNames k) : Set Nat) :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = m.nextNames k := by rw [Set.ncard_coe_finset, Finset.card_range]
    _ ≤ m.nameLimit k := (b.names.limits k hk).1

/-- The bytes a stream buffers never outnumber its highest received offset. -/
theorem buffered_le_high {s : Stream} (b : StreamBounded s) :
    Set.ncard {i | (s.receiveBytes i).isSome} ≤ s.high := by
  have sub : {i | (s.receiveBytes i).isSome} ⊆ (Finset.range s.high : Set Nat) := by
    intro i present
    obtain ⟨byte, hb⟩ := Option.isSome_iff_exists.mp present
    simpa using b.buffered i byte hb
  calc Set.ncard {i | (s.receiveBytes i).isSome}
      ≤ Set.ncard (Finset.range s.high : Set Nat) :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = s.high := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- The bytes one stream buffers never outnumber the receive limit this
endpoint advertised for it, itself below 2^62 (RFC 9000 sections 4.1 and 19.10). -/
theorem stream_buffer_bound {m : Machine} (r : Reachable m) {id : Nat} {s : Stream}
    (member : m.streams id = some s) :
    Set.ncard {i | (s.receiveBytes i).isSome} ≤ s.receiveLimit ∧ s.receiveLimit < bound := by
  have b := (reachable_bounded r).streams id s member
  exact ⟨le_trans (buffered_le_high b) b.highBelow, b.receiveLimitBound⟩

/-- The bytes all streams buffer together never outnumber the connection
receive limit this endpoint advertised, itself below 2^62 (RFC 9000 sections
4.1 and 19.9). -/
theorem connection_buffer_bound {m : Machine} (r : Reachable m) :
    total m (fun s => Set.ncard {i | (s.receiveBytes i).isSome}) ≤ m.receiveMaxData ∧
      m.receiveMaxData < bound := by
  have b := reachable_bounded r
  refine ⟨le_trans ?_ b.received, b.receiveMaxBound⟩
  unfold received total
  apply Finset.sum_le_sum
  intro i _
  cases member : m.streams i with
  | none => simp
  | some s =>
    simp only [Option.map_some, Option.getD_some]
    exact buffered_le_high (b.streams i s member)

/-- Sender bookkeeping stays below the bytes the application wrote, which stay
inside the peer's stream limit, itself below 2^62 (RFC 9000 section 4.1). -/
theorem send_state_bound {m : Machine} (r : Reachable m) {id : Nat} {s : Stream}
    (member : m.streams id = some s) :
    (∀ i, s.sent i ∨ s.acknowledged i ∨ s.lostBytes i → i < s.sendBytes.length) ∧
      s.emitted ≤ s.sendBytes.length ∧ s.sendBytes.length + s.writeCredit ≤ s.peerLimit ∧
      s.peerLimit < bound := by
  have b := (reachable_bounded r).streams id s member
  refine ⟨?_, b.emittedBelow, b.reserved, b.peerLimitBound⟩
  intro i hi
  have sent : s.sent i := by
    rcases hi with hi | hi | hi
    · exact hi
    · exact b.acknowledgedSent i hi
    · exact b.lostSent i hi
  exact lt_of_lt_of_le (b.sentEmitted i sent) b.emittedBelow

/-! ## The limits are out of the peer's reach -/

/-- Inputs the peer drives: its frames, and what recovery and the connection
derive from its packets or from time. -/
def PeerInput : Action → Prop
  | .receive _ | .acknowledge _ _ | .lost _ _ | .tick _ _ | .closed => True
  | _ => False

/-- The limits and the written bytes are as before. A new stream starts from
this endpoint's own transport parameters (`initial`). -/
structure Kept (m m' : Machine) : Prop where
  server : m'.server = m.server
  parameters : m'.localParameters = m.localParameters
  maxData : m'.receiveMaxData = m.receiveMaxData
  names : ∀ k, ((k % 2 == 1) == m.server) = false → m'.nameLimit k = m.nameLimit k
  streams : ∀ id s', m'.streams id = some s' →
    s'.receiveLimit = (target m id).receiveLimit ∧ s'.sendBytes = (target m id).sendBytes

theorem kept_refl (m : Machine) : Kept m m :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun id s' h => by simp [target, h]⟩

theorem kept_of_same {m m' : Machine} (h1 : m'.server = m.server)
    (h2 : m'.localParameters = m.localParameters) (h3 : m'.receiveMaxData = m.receiveMaxData)
    (h4 : m'.nameLimit = m.nameLimit) (h5 : m'.streams = m.streams) : Kept m m' :=
  ⟨h1, h2, h3, fun _ _ => by rw [h4], fun id s' h => by rw [h5] at h; simp [target, h]⟩

theorem kept_openThrough (m : Machine) (id : Nat) : Kept m (openThrough m id) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
  intro j s' h
  simp only [openThrough] at h
  cases old : m.streams j with
  | some v =>
    simp only [old, Option.some.injEq] at h
    subst h
    simp [target, old]
  | none =>
    simp only [old] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp [target, old]
    · cases h

theorem kept_replace {m p : Machine} {id : Nat} {s t : Stream} (k : Kept m p)
    (member : p.streams id = some s) (limit : t.receiveLimit = s.receiveLimit)
    (written : t.sendBytes = s.sendBytes) : Kept m (replace p id t) := by
  refine ⟨k.server, k.parameters, k.maxData, k.names, ?_⟩
  intro j s' h
  by_cases hj : j = id
  · subst hj
    simp only [replace, Function.update_self, Option.some.injEq] at h
    subst h
    rw [limit, written]
    exact k.streams j s member
  · simp only [replace, Function.update_of_ne hj] at h
    exact k.streams j s' h

theorem prepare_kept {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (h : prepare m id sending = .ok (p, s, events)) : Kept m p := by
  unfold prepare at h
  by_cases h1 : id ≥ bound
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (id % 4 ≥ 2 ∧ Local m id ≠ sending)
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  cases old : m.streams id with
  | some v =>
    simp only [old, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact kept_refl m
  | none =>
    simp only [old] at h
    by_cases h3 : Local m id = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : id / 4 ≥ m.nameLimit (id % 4)
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact kept_openThrough m id

theorem commit_kept {m p m' : Machine} {id : Nat} {s : Stream} {events out : List Effect}
    {r : Except Error Stream} (k : Kept m p) (member : p.streams id = some s)
    (ok : ∀ t, r = .ok t → t.receiveLimit = s.receiveLimit ∧ t.sendBytes = s.sendBytes)
    (h : commit p id events r = .ok (m', out)) : Kept m m' := by
  cases r with
  | error e => simp [commit] at h
  | ok t =>
    simp only [commit] at h
    split_ifs at h with fits
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨limit, written⟩ := ok t rfl
    exact kept_replace k member limit written

theorem receiveFrame_kept {c : Choice} {m m' : Machine} {f : Frame} {out : List Effect}
    (b : Bounded m) (h : receiveFrame c m f = .ok (m', out)) : Kept m m' := by
  cases f with
  | stream id offset bytes fin =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      exact commit_kept (prepare_kept prepared) member
        (fun t ht => (receiveData_bounded ht (pb.streams id s member)).2.2) h
  | resetStream id error size =>
    simp only [receiveFrame] at h
    split_ifs at h with ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact kept_refl m
    · split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
        exact commit_kept (prepare_kept prepared) member
          (fun t ht => (receiveReset_bounded ht (pb.streams id s member)).2.2) h
  | stopSending id error =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      have outcome :
          m' = replace p id (resetSend { s with peerStop := s.peerStop.or (some error) }
            (c.resetCode.getD error)) ∨
          m' = replace p id { ({ s with peerStop := s.peerStop.or (some error) } : Stream) with
            resetRequested := some (c.resetCode.getD error) } ∨
          m' = replace p id { s with peerStop := s.peerStop.or (some error) } := by
        split_ifs at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨rfl, -⟩ := h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      rcases outcome with rfl | rfl | rfl <;>
        exact kept_replace (prepare_kept prepared) member rfl rfl
  | maxStreamData id maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨pb, member, -⟩ := prepare_bounded b prepared
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact kept_replace (prepare_kept prepared) member rfl rfl
  | streamDataBlocked id maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large ignored
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact kept_refl m
    · split at h
      · cases h
      · rename_i p s events prepared
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact prepare_kept prepared
  | maxData maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact kept_of_same rfl rfl rfl rfl rfl
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨rfl, rfl, rfl, ?_, (kept_refl m).streams⟩
    intro k peer
    simp only [raiseOwnLimit]
    rw [ite_eq_right]
    rintro ⟨-, own⟩
    rw [own] at peer
    cases peer
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact kept_refl m
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split_ifs at h with large
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact kept_refl m

theorem input_kept (c : Choice) {m : Machine} (f : Frame) (b : Bounded m) :
    Kept m (input c m f).1 := by
  unfold input
  split_ifs with closed
  · exact kept_refl m
  · split
    · rename_i result ok
      exact receiveFrame_kept b (show receiveFrame c m f = .ok (result.1, result.2) from ok)
    · split_ifs
      · exact kept_refl m
      · exact kept_of_same rfl rfl rfl rfl rfl

theorem acknowledge_kept {m : Machine} (f : Frame) : Kept m (acknowledge m f) := by
  unfold acknowledge
  split_ifs with closed
  · exact kept_refl m
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact kept_refl m
      | some s =>
        simp only
        refine kept_replace (kept_refl m) member ?_ ?_ <;>
          (unfold acknowledgeStream; split_ifs <;> rfl)
    | resetStream id error size =>
      simp only
      cases member : m.streams id with
      | none => exact kept_refl m
      | some s =>
        simp only
        split_ifs
        · exact kept_replace (kept_refl m) member rfl rfl
        · exact kept_refl m
    | stopSending id error =>
      simp only
      cases member : m.streams id with
      | none => exact kept_refl m
      | some s =>
        simp only
        split_ifs
        · exact kept_replace (kept_refl m) member rfl rfl
        · exact kept_refl m
    | maxStreamData id maximum =>
      simp only
      cases member : m.streams id with
      | none => exact kept_refl m
      | some s => exact kept_replace (kept_refl m) member rfl rfl
    | maxData maximum => exact kept_of_same rfl rfl rfl rfl rfl
    | maxStreams dir maximum => exact kept_of_same rfl rfl rfl rfl rfl
    | dataBlocked maximum => exact kept_refl m
    | streamDataBlocked id maximum => exact kept_refl m
    | streamsBlocked dir maximum => exact kept_refl m

theorem lose_kept {m : Machine} (f : Frame) : Kept m (lose m f).1 := by
  unfold lose
  split_ifs with closed
  · exact kept_refl m
  · cases f with
    | stream id offset bytes fin =>
      simp only
      cases member : m.streams id with
      | none => exact kept_refl m
      | some s =>
        simp only
        split_ifs <;> exact kept_replace (kept_refl m) member rfl rfl
    | resetStream id error size => exact kept_refl m
    | stopSending id error => exact kept_refl m
    | maxStreamData id maximum => exact kept_refl m
    | maxData maximum => exact kept_refl m
    | maxStreams dir maximum => exact kept_refl m
    | dataBlocked maximum => exact kept_refl m
    | streamDataBlocked id maximum => exact kept_refl m
    | streamsBlocked dir maximum => exact kept_refl m

/-- Spec done check 1, the limits: no input the peer drives changes the
connection receive limit, the stream-count limit of a type the peer opens,
or any stream's receive limit or written bytes. A stream the peer creates
starts with the receive limit from this endpoint's own transport parameters
and nothing written. So the bounds of `stream_count_bound`,
`stream_buffer_bound` and `connection_buffer_bound` move only when this
endpoint or its application moves them. -/
theorem peer_step_limits {m m' : Machine} {a : Action} {e : List Effect}
    (r : Reachable m) (h : MachineStep m a e m') (peer : PeerInput a) : Kept m m' := by
  have b := reachable_bounded r
  cases h with
  | receive valid => exact input_kept _ _ b
  | acknowledge => exact acknowledge_kept _
  | lost => exact lose_kept _
  | tick => exact kept_of_same rfl rfl rfl rfl rfl
  | closed => exact kept_of_same rfl rfl rfl rfl rfl
  | stream live member step priority sendCredit reserved =>
    cases step <;> exact absurd peer (by simp [PeerInput])
  | «open» live kind credit name => exact absurd peer (by simp [PeerInput])
  | blocked live kind limit => exact absurd peer (by simp [PeerInput])
  | cancelOpen => exact absurd peer (by simp [PeerInput])
  | notifyWriteBlocked live member waiting blocked first => exact absurd peer (by simp [PeerInput])
  | accept live kind => exact absurd peer (by simp [PeerInput])
  | maxData live range => exact absurd peer (by simp [PeerInput])
  | maxStreams live kind range => exact absurd peer (by simp [PeerInput])
  | dataBlocked live atLimit waiting => exact absurd peer (by simp [PeerInput])
  | streamsBlocked live kind atLimit waiting => exact absurd peer (by simp [PeerInput])
  | retire live member send receive first => exact absurd peer (by simp [PeerInput])

/-- A stream the peer creates gets its receive limit from this endpoint's
transport parameters, so it is at most the largest of the three initial
stream limits (RFC 9000 section 18.2). -/
theorem initial_receive_limit_config (m : Machine) (id : Nat) :
    (initial m id).receiveLimit ≤
      max m.localParameters.uni (max m.localParameters.bidiLocal m.localParameters.bidiRemote) := by
  simp only [initial, initialReceiveLimit]
  split_ifs <;> omega

#print axioms reachable_bounded
#print axioms stream_count_bound
#print axioms stream_buffer_bound
#print axioms connection_buffer_bound
#print axioms send_state_bound
#print axioms peer_step_limits

end

end QuicStreamSpec
