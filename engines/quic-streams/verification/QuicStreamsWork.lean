module
public import QuicStreamsProgress
@[expose] public section

/-!
# QUIC streams: work bound (spec done check 5)

The cost measure is the length of a step's output queue (`MachineStep`'s
effect list): every frame the engine sends and every application event it
raises is one entry. The only input that can make that list long is a frame
that names a peer stream above the next unused one of its type: RFC 9000
section 3.2 requires that "Before a stream is created, all streams of the same
type with lower-numbered stream IDs MUST be created", and section 2.4 makes
each creation observable (`opened`). That is the stream commitment attack of
section 21.8, and its refusal point is the stream limit this endpoint
advertises (section 4.6): a frame naming a stream at or above it closes the
connection with STREAM_LIMIT_ERROR (`prepare`).

So every step costs at most three entries plus the peer stream names it
creates (`step_work`), each name is created once, and over a run the cost is
at most three entries per step plus the peer stream limits
(`run_work_bound`). Those limits move only when this endpoint raises them
(`peer_step_limits`), and each is at most 2^60 (`Names`). A single peer input
costs at most three entries plus the stream credit it has left
(`peer_step_work`).

Received STREAM bytes touch only the offsets the frame carries
(`dataStream_local`): reassembly of many small out-of-order frames does work
per received byte, not per byte already held.
-/

namespace QuicStreamSpec

open scoped Classical

noncomputable section

/-- RFC 9000 sections 2.1 and 3.2: the cumulative names created of the two
stream types the peer initiates (client-initiated at a server, IDs with low
bit 0; server-initiated at a client, low bit 1). -/
def peerNames (m : Machine) : Nat :=
  if m.server then m.nextNames 0 + m.nextNames 2 else m.nextNames 1 + m.nextNames 3

/-- RFC 9000 section 4.6: the stream limits this endpoint advertised for the
two types the peer initiates. -/
def peerNameLimit (m : Machine) : Nat :=
  if m.server then m.nameLimit 0 + m.nameLimit 2 else m.nameLimit 1 + m.nameLimit 3

theorem createdIds_length (m : Machine) (id : Nat) :
    (createdIds m id).length ≤ id / 4 + 1 - m.nextNames (id % 4) := by
  unfold createdIds
  refine le_trans (List.length_filter_le _ _) ?_
  simp

theorem opened_length (m : Machine) (id : Nat) :
    (opened m id).length ≤ id / 4 + 1 - m.nextNames (id % 4) := by
  unfold opened
  rw [List.length_map]
  exact createdIds_length m id

theorem openThrough_nextNames (m : Machine) (id k : Nat) :
    (openThrough m id).nextNames k =
      if k = id % 4 then max (m.nextNames k) (id / 4 + 1) else m.nextNames k := rfl

/-- Opening through a name never lowers a mark. -/
theorem peerNames_le_openThrough (m : Machine) (id : Nat) :
    peerNames m ≤ peerNames (openThrough m id) := by
  unfold peerNames
  simp only [openThrough_nextNames]
  show (if m.server then _ else _) ≤ (if m.server then _ else _)
  split <;> split_ifs <;> omega

/-- Opening through a peer-initiated name raises that type's mark by the
names created. -/
theorem peerNames_openThrough (m : Machine) (id : Nat) (peer : Local m id = false) :
    peerNames m + (id / 4 + 1 - m.nextNames (id % 4)) ≤ peerNames (openThrough m id) := by
  have k4 : id % 4 < 4 := Nat.mod_lt _ (by omega)
  have k2 : id % 2 = id % 4 % 2 := by omega
  unfold Local at peer
  unfold peerNames
  simp only [openThrough_nextNames]
  show (if m.server then _ else _) + _ ≤ (if m.server then _ else _)
  cases hs : m.server
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at peer ⊢
    have odd : id % 2 = 1 := by
      cases h : id % 2 == 1 <;> simp_all
    have : id % 4 = 1 ∨ id % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] <;> simp <;> omega
  · simp only [hs, ↓reduceIte] at peer ⊢
    have even : id % 2 = 0 := by
      cases h : id % 2 == 1 <;> simp_all
    have : id % 4 = 0 ∨ id % 4 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> simp <;> omega

theorem replace_peerNames (m : Machine) (id : Nat) (s : Stream) :
    peerNames (replace m id s) = peerNames m := rfl

/-- Preparing a frame about a stream creates only the names it reports. -/
theorem prepare_work {m p : Machine} {id : Nat} {sending : Bool} {s : Stream}
    {events : List Effect} (h : prepare m id sending = .ok (p, s, events)) :
    events.length + peerNames m ≤ peerNames p := by
  unfold prepare at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h; simp
  · split at h
    · cases h
    split at h
    · cases h
    · rename_i peer _
      cases h
      have := opened_length m id
      have := peerNames_openThrough m id (by simpa using peer)
      omega

theorem commit_work {p m' : Machine} {id : Nat} {events e : List Effect}
    {r : Except Error Stream} (h : commit p id events r = .ok (m', e)) :
    e = events ∧ peerNames m' = peerNames p := by
  unfold commit at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- A frame the engine accepts costs at most three entries plus the peer
stream names it creates. -/
theorem receiveFrame_work {c : Choice} {m m' : Machine} {f : Frame} {e : List Effect}
    (h : receiveFrame c m f = .ok (m', e)) : e.length + peerNames m ≤ 3 + peerNames m' := by
  cases f with
  | stream id offset bytes fin =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp [peerNames]
    by_cases invalid : offset + bytes.length ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h
    · rename_i p s events prepared
      obtain ⟨rfl, same⟩ := commit_work h
      have := prepare_work prepared
      omega
  | resetStream id error size =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> simp [peerNames]
    by_cases invalid : error ≥ bound ∨ size ≥ bound
    · simp [receiveFrame, invalid] at h
    simp only [receiveFrame, ite_eq_right retired, ite_eq_right invalid] at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · rename_i p s events prepared
        obtain ⟨rfl, same⟩ := commit_work h
        have := prepare_work prepared
        omega
  | stopSending id error =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp [peerNames]
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        have := prepare_work prepared
        split at h
        · cases h
          simp only [List.length_append, replace_peerNames]
          split <;> simp <;> omega
        · split at h
          · cases h
            simp only [List.length_append, replace_peerNames]
            split <;> simp <;> omega
          · cases h
            simp only [List.length_append, replace_peerNames]
            split <;> simp <;> omega
  | maxStreamData id maximum =>
    by_cases retired : RetiredName m id true
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h
      cases h
      simp [peerNames]
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i p s events prepared
        cases h
        have := prepare_work prepared
        simp only [replace_peerNames]
        omega
  | streamDataBlocked id maximum =>
    by_cases retired : RetiredName m id false
    · simp only [receiveFrame, ite_eq_left retired] at h
      split_ifs at h <;> cases h <;> simp [peerNames]
    simp only [receiveFrame, ite_eq_right retired] at h
    split at h
    · cases h
    · split at h
      · cases h; simp
      · split at h
        · cases h
        · rename_i p s events prepared
          cases h
          have := prepare_work prepared
          omega
  | maxData maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; simp [peerNames]
  | maxStreams dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; simp [peerNames]
  | dataBlocked maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; simp
  | streamsBlocked dir maximum =>
    simp only [receiveFrame] at h
    split at h
    · cases h
    · cases h; simp

/-- Every received frame, accepted, dropped or closing the connection, costs
at most three entries plus the peer stream names it creates. -/
theorem input_work (c : Choice) (m : Machine) (f : Frame) :
    (input c m f).2.length + peerNames m ≤ 3 + peerNames (input c m f).1 := by
  unfold input
  split
  · simp
  · split
    · rename_i result h
      exact receiveFrame_work h
    · split
      · simp
      · show 2 + peerNames m ≤ 3 + peerNames m
        omega

theorem streamStep_length {s t : Stream} {a : Action} {e : List Effect}
    (h : StreamStep s a e t) : e.length ≤ 2 := by
  cases h <;> simp

theorem acknowledge_peerNames (m : Machine) (f : Frame) :
    peerNames (acknowledge m f) = peerNames m := by
  unfold acknowledge
  split
  · rfl
  · cases f <;> simp only <;> (try split) <;> (try split) <;> rfl

theorem lose_work (m : Machine) (f : Frame) :
    (lose m f).2.length ≤ 2 ∧ peerNames (lose m f).1 = peerNames m := by
  unfold lose
  split
  · simp
  · cases f with
    | stream id offset bytes fin =>
      simp only
      split
      · split <;> simp [replace_peerNames]
      · simp
    | _ => simp

theorem open_work (m : Machine) (streamId : Nat) (d : Dir → Bool) (x : Effect) :
    [x].length + peerNames m ≤ 3 + peerNames { openThrough m streamId with openDemand := d } := by
  have := peerNames_le_openThrough m streamId
  show 1 + peerNames m ≤ 3 + peerNames (openThrough m streamId)
  omega

/-- Spec done check 5, one step: a step's output queue holds at most three
entries plus the peer stream names the step creates. -/
theorem step_work {m m' : Machine} {a : Action} {e : List Effect}
    (h : MachineStep m a e m') : e.length + peerNames m ≤ 3 + peerNames m' := by
  cases h with
  | receive valid => exact input_work _ _ _
  | stream live member step priority sendCredit reserved =>
    have := streamStep_length step
    simp only [replace_peerNames]
    omega
  | «open» live kind credit name => exact open_work m _ _ _
  | blocked => simp [peerNames]
  | cancelOpen => simp [peerNames]
  | notifyWriteBlocked => simp [replace_peerNames]
  | accept => simp [peerNames]
  | maxData => simp [peerNames]
  | maxStreams => simp [peerNames]
  | dataBlocked => simp
  | streamsBlocked => simp
  | retire => simp [peerNames]
  | closed => split <;> simp [peerNames]
  | acknowledge => simp [acknowledge_peerNames]
  | lost =>
    obtain ⟨len, same⟩ := lose_work m ‹Frame›
    omega
  | tick => simp [peerNames]

/-- Every state of a run is reachable. -/
theorem run_reachable (r : Run) (n : Nat) : Reachable (r.state n) := by
  induction n with
  | zero => exact .start r.start
  | succ n ih => exact .step ih (r.step n)

/-- The cost of the first `n` steps of a run, telescoped. -/
theorem run_work (r : Run) (n : Nat) :
    (∑ i ∈ Finset.range n, (r.effects i).length) + peerNames (r.state 0) ≤
      3 * n + peerNames (r.state n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := step_work (r.step n)
    rw [Finset.sum_range_succ]
    omega

theorem peerNames_le_limit {m : Machine} (r : Reachable m) : peerNames m ≤ peerNameLimit m := by
  have limits := (reachable_bounded r).names.limits
  have l0 := (limits 0 (by omega)).1
  have l1 := (limits 1 (by omega)).1
  have l2 := (limits 2 (by omega)).1
  have l3 := (limits 3 (by omega)).1
  unfold peerNames peerNameLimit
  split <;> omega

theorem peerNameLimit_bound {m : Machine} (r : Reachable m) : peerNameLimit m ≤ 2 * streamBound := by
  have limits := (reachable_bounded r).names.limits
  have l0 := (limits 0 (by omega)).2
  have l1 := (limits 1 (by omega)).2
  have l2 := (limits 2 (by omega)).2
  have l3 := (limits 3 (by omega)).2
  unfold peerNameLimit
  split <;> omega

/-- Spec done check 5 over every run: the first `n` steps output at most
three entries per step plus the stream limits this endpoint has advertised
for the types the peer opens (RFC 9000 sections 3.2 and 4.6), and those
limits are at most 2^60 each. -/
theorem run_work_bound (r : Run) (n : Nat) :
    ∑ i ∈ Finset.range n, (r.effects i).length ≤ 3 * n + peerNameLimit (r.state n) ∧
      peerNameLimit (r.state n) ≤ 2 * streamBound := by
  have := run_work r n
  have := peerNames_le_limit (run_reachable r n)
  exact ⟨by omega, peerNameLimit_bound (run_reachable r n)⟩

/-- The peer cannot raise the stream limits it is charged against: an input
the peer drives leaves the limits of the types it opens as they were. -/
theorem peer_peerNameLimit {m m' : Machine} {a : Action} {e : List Effect}
    (r : Reachable m) (h : MachineStep m a e m') (peer : PeerInput a) :
    peerNameLimit m' = peerNameLimit m := by
  have kept := peer_step_limits r h peer
  unfold peerNameLimit
  rw [kept.server]
  cases hs : m.server
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kept.names 1 (by simp [hs]), kept.names 3 (by simp [hs])]
  · simp only [↓reduceIte]
    rw [kept.names 0 (by simp [hs]), kept.names 2 (by simp [hs])]

/-- Spec done check 5 for one peer input: its cost is at most three entries
plus the peer stream credit left before it, whatever stream ID it names. -/
theorem peer_step_work {m m' : Machine} {a : Action} {e : List Effect}
    (r : Reachable m) (h : MachineStep m a e m') (peer : PeerInput a) :
    e.length + peerNames m ≤ 3 + peerNameLimit m := by
  have := step_work h
  have := peerNames_le_limit (.step r h)
  have := peer_peerNameLimit r h peer
  omega

/-- RFC 9000 section 2.2: a STREAM frame changes the held bytes only at the
offsets it carries. -/
theorem dataStream_local (c : Choice) (s : Stream) (offset : Nat) (bytes : List UInt8)
    (fin : Bool) (i : Nat)
    (changed : (dataStream c s offset bytes fin).receiveBytes i ≠ s.receiveBytes i) :
    offset ≤ i ∧ i < offset + bytes.length := by
  simp only [dataStream] at changed
  split at changed
  · simp only [insertBytes, ByteStream.Sparse.store] at changed
    cases held : s.receiveBytes i with
    | some x => simp [held] at changed
    | none =>
      simp only [held, ByteStream.OffsetData.get] at changed
      split at changed
      · rename_i above
        refine ⟨above, ?_⟩
        by_contra beyond
        exact changed (by simp only [List.getElem?_eq_none_iff]; omega)
      · exact absurd rfl changed
  · exact absurd rfl changed

/-! ## The hypotheses are met -/

/-- Validated transport parameters with no credit and no streams. -/
def emptyParameters : Parameters :=
  { maxData := 0, bidiLocal := 0, bidiRemote := 0, uni := 0, streamsBidi := 0, streamsUni := 0 }

theorem emptyParameters_valid : emptyParameters.Valid := by
  constructor <;> simp [emptyParameters, bound, streamBound]

/-- A run exists: a server that only lets time pass. `run_work_bound` and
`peer_step_work` therefore hold of actual runs. -/
def idleRun : Run where
  state _ := init true emptyParameters emptyParameters
  action _ := .tick 0 0
  effects _ := []
  step _ := .tick
  start := ⟨true, emptyParameters, emptyParameters, 1000, 65536, 65536, ⟨16, 65536, 16384, 65536⟩,
    emptyParameters_valid, emptyParameters_valid, by omega,
    by simp [Configured, emptyParameters, ByteStream.Ownership.Limits.Valid], rfl⟩

#print axioms step_work
#print axioms run_work_bound
#print axioms peer_step_work
#print axioms dataStream_local

end

end QuicStreamSpec
