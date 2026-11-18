import QuicConnMemory

/-!
# QUIC connection: memory bound (spec done check 1)

Every state reachable from a valid start, under any sequence of inputs from
the peer and the network, keeps its peer-driven storage within limits computed
from the connection's configuration (`Bounded`, `reachable_bounded`).

The limits sit at the protocol's own refusal points:

* RFC 9000 section 12.3: each packet number space tracks at most
  `receiveWindow` numbers below the next expected one; the receive floor
  follows the largest received number (`WindowFloor`), and a packet below it
  is a duplicate. Numbers owed an acknowledgment stay tracked (section 13.2.1),
  so a packet that would push the floor past one is dropped (`WindowBlocked`).
* RFC 9000 section 7.5: at most `cryptoBuffer` (at least 4096) CRYPTO bytes per
  level are held for TLS; beyond that the frame is CRYPTO_BUFFER_EXCEEDED, or
  after the handshake it may be discarded (`CryptoFull`).
* RFC 9000 section 21.9 ("MAY respond ... by dropping packets"), RFC 9368
  section 2.3 and RFC 9001 section 4.3: Initial packets retained for version
  conversion, packets awaiting the stream engine's verdict and queued
  PATH_RESPONSE data each stay within their configured limits; a packet that
  would exceed one is dropped before processing (`ReceiveFull`).
-/

namespace QuicConnSpec

open QuicSpec

/-! ## Counting -/

theorem AtMost.mono {P Q : α → Prop} {n : Nat} (sub : ∀ x, Q x → P x) (h : AtMost P n) :
    AtMost Q n :=
  fun items distinct members => h items distinct (fun x member => sub x (members x member))

theorem AtMost.le {P : α → Prop} {n m : Nat} (le : n ≤ m) (h : AtMost P n) : AtMost P m :=
  fun items distinct members => Nat.le_trans (h items distinct members) le

/-- Nothing satisfies `P`, so it has at most zero members. -/
theorem AtMost.none {P : α → Prop} (empty : ∀ x, ¬ P x) : AtMost P 0 := by
  intro items _ members
  cases items with
  | nil => exact Nat.le_refl _
  | cons x _ => exact absurd (members x (by simp)) (empty x)

/-! ## The bound -/

/-- Spec done check 1: the peer-driven storage of a connection, each part within
a limit of its configuration.

* `window`, `owed`: the received packet numbers of a space that must be
  remembered lie in `[receiveFloor, Expected)`, at most `receiveWindow` of them;
  this is all the duplicate detection (`Fresh`), acknowledgment (`ackOwed`,
  `receivedAt`) and gap detection (`ImmediateAck`) state an implementation
  keeps per number. Numbers below the floor are dropped as duplicates.
* `crypto`: CRYPTO bytes held for TLS, per level.
* `firstFlight`, `pending`, `responses`: retained Initial packets, packets
  awaiting the stream engine, and queued PATH_RESPONSE data.

The rest of the state is scalars, per-space values, or storage that only
trusted inputs grow: TLS's handshake bytes (`sendData`), the application's
stream frames (`streamQueue`), the endpoint's connection IDs and tokens
(`localIds`, `tokenQueue`), packets this endpoint chose to send (`sent`,
`peerAcked`, which ACK frames set only for sent numbers, `sentPaths`,
`challenges`, `smallChallenges`, `controlAcked`) and the configuration. -/
structure Bounded (s : Machine) : Prop where
  window : ∀ sp, Expected s sp ≤ s.receiveFloor sp + s.config.receiveWindow
  owed : ∀ sp n, s.ackOwed sp n ≠ none → s.receiveFloor sp ≤ n ∧ n < Expected s sp
  crypto : ∀ sp, AtMost (CryptoHeld (s.crypto sp)) s.config.cryptoBuffer
  firstFlight : s.firstFlight.length ≤ s.config.firstFlightLimit
  pending : s.pendingStreamPackets.length ≤ s.config.pendingLimit
  responses : s.pathResponses.length ≤ s.config.responseLimit
  valid : LocalValid s.config

/-! ## Facts frames keep -/

/-- The fields a frame never changes that the bound reads. -/
private def View (s : Machine) :=
  (s.largestReceived, s.receiveFloor, s.firstFlight, s.pendingStreamPackets, s.role,
    s.versionKnown, s.config)

private theorem frame_view {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : View t = View s := by
  cases h <;> rfl

private theorem frames_preserve (R : Machine → Machine → Prop) (refl : ∀ s, R s s)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (step : ∀ {s t : Machine} {p : Packet} {f : Frame} {out : List Effect},
      FrameStep s p f out t → R s t)
    {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : R s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact refl _
  | stop => cases result; exact refl _
  | cons _ frame _ ih =>
    cases result
    exact trans _ _ _ (step frame) (ih rfl)
  | later => cases result
  | fail => cases result

private theorem frames_view {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : View t = View s :=
  frames_preserve (fun s t => View t = View s) (fun _ => rfl)
    (fun _ _ _ ab bc => bc.trans ab) frame_view h

/-- Acknowledgment obligations only disappear while frames are processed (a
key discard on confirmation). -/
private def OwedWithin (s t : Machine) : Prop :=
  ∀ sp n, t.ackOwed sp n ≠ none → s.ackOwed sp n ≠ none

private theorem discard_owed (s : Machine) (space : Space) : OwedWithin s (discard s space) := by
  intro sp n h
  simp only [discard, setAt] at h
  split at h
  · exact absurd rfl h
  · exact h

private theorem frame_owed {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : OwedWithin s t := by
  cases h <;> first
    | exact fun _ _ h => h
    | exact discard_owed _ _

private theorem frames_owed {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : OwedWithin s t :=
  frames_preserve OwedWithin (fun _ _ _ h => h) (fun _ _ _ ab bc sp n h => ab sp n (bc sp n h))
    frame_owed h

/-- CRYPTO storage stays within `limit` across a frame. -/
private def CryptoWithin (limit : Nat) (s t : Machine) : Prop :=
  (∀ sp, AtMost (CryptoHeld (s.crypto sp)) limit) → ∀ sp, AtMost (CryptoHeld (t.crypto sp)) limit

private theorem frame_crypto {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : CryptoWithin s.config.cryptoBuffer s t := by
  intro bounded
  cases h with
  | crypto keep insert room oldLevel =>
    intro sp
    simp only [setAt]
    split
    · exact room
    · exact bounded sp
  | ackConfirms => exact bounded
  | handshakeDone => exact bounded
  | _ => exact bounded

private theorem frames_crypto {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : CryptoWithin s.config.cryptoBuffer s t := by
  have both := frames_preserve
    (fun s t => t.config = s.config ∧ CryptoWithin s.config.cryptoBuffer s t)
    (fun _ => ⟨rfl, fun h => h⟩)
    (fun a b c ab bc => ⟨bc.1.trans ab.1, fun h => by
      have middle := ab.2 h
      rw [ab.1] at bc
      exact bc.2 middle⟩)
    (fun step => ⟨frame_config step, frame_crypto step⟩) h
  exact both.2

private theorem frame_responses {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) :
    t.pathResponses.length ≤ s.pathResponses.length + ChallengeFrames [f] := by
  cases h <;> simp [ChallengeFrames, discard, draining, addPeerId, validatePath]

private theorem challenge_frames_cons (f : Frame) (fs : List Frame) :
    ChallengeFrames (f :: fs) = ChallengeFrames [f] + ChallengeFrames fs := by
  cases f <;> simp [ChallengeFrames] <;> omega

private theorem frames_responses {s t : Machine} {p : Packet} {frames : List Frame}
    {out : List Effect} (h : Frames s p frames (.ok out t)) :
    t.pathResponses.length ≤ s.pathResponses.length + ChallengeFrames frames := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp
  | stop => cases result; omega
  | cons _ frame _ ih =>
    cases result
    have first := frame_responses frame
    have rest := ih rfl
    rw [challenge_frames_cons]
    omega
  | later => cases result
  | fail => cases result

/-! ## Facts sends keep -/

private def SendView (s : Machine) :=
  (s.largestReceived, s.receiveFloor, s.crypto, s.firstFlight, s.pendingStreamPackets, s.config)

private theorem send_frames_view (address : Address) (s : Machine) (frames : List Frame) :
    SendView (frames.foldl (sendFrameState address) s) = SendView s ∧
    (frames.foldl (sendFrameState address) s).ackOwed = s.ackOwed ∧
    (frames.foldl (sendFrameState address) s).pathResponses.length ≤ s.pathResponses.length := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons f frames ih =>
    obtain ⟨view, owed, responses⟩ := ih (sendFrameState address s f)
    have one : SendView (sendFrameState address s f) = SendView s ∧
        (sendFrameState address s f).ackOwed = s.ackOwed ∧
        (sendFrameState address s f).pathResponses.length ≤ s.pathResponses.length := by
      cases f <;> simp [sendFrameState, SendView, List.length_erase] <;> split <;> omega
    exact ⟨view.trans one.1, owed.trans one.2.1, Nat.le_trans responses one.2.2⟩

private theorem record_send_view (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    SendView (recordSend s space number bytes header frames) = SendView s ∧
    OwedWithin s (recordSend s space number bytes header frames) ∧
    (recordSend s space number bytes header frames).pathResponses.length ≤
      s.pathResponses.length := by
  obtain ⟨view, owed, responses⟩ := send_frames_view header.address s frames
  have base : OwedWithin s
      { (frames.foldl (sendFrameState header.address) s) with
        ackOwed := setAt s.ackOwed space (fun n =>
          if frames.any (fun f => f.ackCovers n) then none else s.ackOwed space n) } := by
    intro sp n h
    simp only [setAt] at h
    split at h
    · subst sp
      simp only at h
      split at h
      · exact absurd rfl h
      · exact h
    · exact h
  simp only [recordSend]
  split
  · refine ⟨?_, fun sp n h => base sp n (discard_owed _ _ sp n h), ?_⟩
    · simp only [SendView, discard] at view ⊢
      simpa using view
    · simpa [discard] using responses
  · refine ⟨?_, base, ?_⟩
    · simp only [SendView] at view ⊢
      simpa using view
    · simpa using responses

/-! ## Facts receiving keeps -/

private theorem apply_generation_view (s : Machine) (p : Packet) :
    View (applyGeneration s p) = View s ∧ (applyGeneration s p).ackOwed = s.ackOwed ∧
    (applyGeneration s p).crypto = s.crypto ∧
    (applyGeneration s p).pathResponses = s.pathResponses := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem expected_record (s : Machine) (p : Packet) (v : Bool) (sp : Space) :
    Expected (recordReceive s p v) sp =
      if sp = p.space then max (Expected s sp) (p.number + 1) else Expected s sp := by
  by_cases hs : sp = p.space
  · subst hs
    simp only [Expected, recordReceive, setAt, ite_true]
    cases s.largestReceived p.space with
    | none => simp
    | some largest => simp only [Option.map_some, Option.getD_some]; omega
  · simp [Expected, recordReceive, setAt, hs]

private theorem record_owed (s : Machine) (p : Packet) (v : Bool) (sp : Space) (n : Nat)
    (h : (recordReceive s p v).ackOwed sp n ≠ none) :
    (sp = p.space ∧ n = p.number) ∨ s.ackOwed sp n ≠ none := by
  by_cases hs : sp = p.space
  · subst hs
    by_cases hn : n = p.number
    · exact .inl ⟨rfl, hn⟩
    · right
      intro gone
      apply h
      show setAt s.ackOwed p.space _ p.space n = none
      unfold setAt
      repeat' split
      all_goals simp_all
  · right
    simpa [recordReceive, setAt, hs] using h

/-- The bound survives the bookkeeping of a received packet. -/
private theorem receive_bounded {s target : Machine} {p : Packet} {out : List Effect}
    (bounded : Bounded s) (fresh : Fresh s p) (capacity : ¬ ReceiveFull s p)
    (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) (v : Bool) :
    Bounded (recordReceive target p v) := by
  obtain ⟨gview, gowed, gcrypto, gresponses⟩ := apply_generation_view s p
  have view : View target = View s := (frames_view frames).trans gview
  simp only [View, Prod.mk.injEq] at view
  obtain ⟨largest, floor, flight, pending, role, known, config⟩ := view
  have owedWithin : OwedWithin s target := by
    intro sp n h
    have := frames_owed frames sp n h
    rwa [gowed] at this
  have crypto : ∀ sp, AtMost (CryptoHeld (target.crypto sp)) s.config.cryptoBuffer := by
    have within := frames_crypto frames
    unfold CryptoWithin at within
    rw [gcrypto, apply_generation_config] at within
    exact within bounded.crypto
  have responses := frames_responses frames
  rw [gresponses] at responses
  have expected : ∀ sp, Expected target sp = Expected s sp := by
    intro sp
    simp only [Expected, largest]
  have windowFloor : WindowFloor target p = WindowFloor s p := by
    simp only [WindowFloor, expected, floor, config]
  have notBlocked : ¬ WindowBlocked s p := fun h => capacity (.inl h)
  have notFlight : ¬ (s.role = .server ∧ s.versionKnown = false ∧
      s.config.firstFlightLimit ≤ s.firstFlight.length) := fun h => capacity (.inr (.inl h))
  have notPending : ¬ (CarriesStreamFrame p.frames = true ∧
      s.config.pendingLimit ≤ s.pendingStreamPackets.length) :=
    fun h => capacity (.inr (.inr (.inl h)))
  have notResponses : ¬ s.config.responseLimit < s.pathResponses.length + ChallengeFrames p.frames :=
    fun h => capacity (.inr (.inr (.inr h)))
  have window := bounded.window p.space
  have positive : 1 ≤ s.config.receiveWindow := bounded.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have low := fresh.1
  have floorR : ∀ sp, (recordReceive target p v).receiveFloor sp =
      if sp = p.space then WindowFloor s p else s.receiveFloor sp := by
    intro sp
    show setAt target.receiveFloor p.space (WindowFloor target p) sp = _
    rw [windowFloor, floor]
    rfl
  have configR : (recordReceive target p v).config = s.config := config
  have expR : ∀ sp, Expected (recordReceive target p v) sp =
      if sp = p.space then max (Expected s sp) (p.number + 1) else Expected s sp := by
    intro sp
    rw [expected_record, expected]
  -- The new floor never passes the received number: a number at or above the
  -- old expected one keeps itself in the window (the window is at least one),
  -- and a lower one is at or above the old floor, which then stays.
  have newFloor : WindowFloor s p ≤ p.number := by
    unfold WindowFloor
    refine Nat.max_le.mpr ⟨low, ?_⟩
    rcases Nat.le_total (Expected s p.space) (p.number + 1) with order | order
    · rw [Nat.max_eq_right order]; omega
    · rw [Nat.max_eq_left order]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sp
    rw [expR, floorR, configR]
    have other := bounded.window sp
    split
    · rename_i hs
      subst hs
      unfold WindowFloor
      have := Nat.le_max_right (s.receiveFloor p.space)
        (max (Expected s p.space) (p.number + 1) - s.config.receiveWindow)
      omega
    · exact other
  · intro sp n h
    rw [expR, floorR]
    rcases record_owed target p v sp n h with ⟨hs, hn⟩ | old
    · subst hs hn
      simp only [ite_true]
      exact ⟨newFloor, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
    · obtain ⟨atLeast, below⟩ := bounded.owed sp n (owedWithin sp n old)
      split
      · rename_i hs
        subst hs
        exact ⟨Nat.le_of_not_lt (fun lt => notBlocked ⟨n, lt, owedWithin _ n old⟩),
          Nat.lt_of_lt_of_le below (Nat.le_max_left _ _)⟩
      · exact ⟨atLeast, below⟩
  · intro sp
    show AtMost (CryptoHeld (target.crypto sp)) target.config.cryptoBuffer
    rw [config]
    exact crypto sp
  · show (if target.role = .server ∧ target.versionKnown = false
        then target.firstFlight ++ [p] else target.firstFlight).length ≤ target.config.firstFlightLimit
    rw [role, known, config, flight]
    by_cases server : s.role = .server ∧ s.versionKnown = false
    · simp only [server, and_self, ite_true]; rw [List.length_append, List.length_singleton]
      have : ¬ s.config.firstFlightLimit ≤ s.firstFlight.length :=
        fun full => notFlight ⟨server.1, server.2, full⟩
      omega
    · simp only [server, ite_false]
      exact bounded.firstFlight
  · show (if CarriesStreamFrame p.frames = true then (p.space, p.number) :: target.pendingStreamPackets
        else target.pendingStreamPackets).length ≤ target.config.pendingLimit
    rw [pending, config]
    by_cases carries : CarriesStreamFrame p.frames = true
    · simp only [carries, ite_true]; rw [List.length_cons]
      have : ¬ s.config.pendingLimit ≤ s.pendingStreamPackets.length :=
        fun full => notPending ⟨carries, full⟩
      omega
    · simp only [carries]
      exact bounded.pending
  · show target.pathResponses.length ≤ target.config.responseLimit
    rw [config]
    omega
  · show LocalValid target.config
    rw [config]
    exact bounded.valid

private theorem discard_bounded {s : Machine} (bounded : Bounded s) (space : Space) :
    Bounded (discard s space) := by
  refine ⟨bounded.window, fun sp n h => bounded.owed sp n (discard_owed s space sp n h),
    bounded.crypto, bounded.firstFlight, bounded.pending, bounded.responses, bounded.valid⟩

private theorem observe_bounded {s : Machine} (bounded : Bounded s) (p : Packet) (m : Bool) :
    Bounded (observePath s p m) :=
  ⟨bounded.window, bounded.owed, bounded.crypto, bounded.firstFlight, bounded.pending,
    bounded.responses, bounded.valid⟩

private theorem send_bounded {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (bounded : Bounded s) :
    Bounded (recordSend s space number bytes header frames) := by
  obtain ⟨view, owed, responses⟩ := record_send_view s space number bytes header frames
  simp only [SendView, Prod.mk.injEq] at view
  obtain ⟨a, b, c, d, e, f⟩ := view
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sp
    have := bounded.window sp
    unfold Expected at this ⊢
    rw [a, b, f]
    exact this
  · intro sp n h
    have := bounded.owed sp n (owed sp n h)
    unfold Expected at this ⊢
    rw [a, b]
    exact this
  · rw [c, f]; exact bounded.crypto
  · rw [d, f]; exact bounded.firstFlight
  · rw [e, f]; exact bounded.pending
  · rw [f]; exact Nat.le_trans responses bounded.responses
  · rw [f]; exact bounded.valid

/-- Every field the bound reads. -/
private def BView (s : Machine) :=
  (s.largestReceived, s.receiveFloor, s.ackOwed, s.crypto, s.firstFlight, s.pendingStreamPackets,
    s.pathResponses, s.config)

private theorem bounded_of_view {s u : Machine} (view : BView u = BView s) (bounded : Bounded s) :
    Bounded u := by
  simp only [BView, Prod.mk.injEq] at view
  obtain ⟨a, b, c, d, e, f, g, h⟩ := view
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sp; simp only [Expected, a, b, h]; exact bounded.window sp
  · intro sp n; simp only [Expected, a, b, c]; exact bounded.owed sp n
  · rw [d, h]; exact bounded.crypto
  · rw [e, h]; exact bounded.firstFlight
  · rw [f, h]; exact bounded.pending
  · rw [g, h]; exact bounded.responses
  · rw [h]; exact bounded.valid

private theorem acknowledge_bview (s : Machine) (space : Space) (frames : List Frame) :
    BView (acknowledge s space frames) = BView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have next := ih (acknowledgeFrame s space f)
    cases f <;> exact next

private theorem lose_bview (s : Machine) (record : Sent) : BView (lose s record) = BView s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have next := ih (loseFrame s f)
    cases f <;> exact next

/-! ## Every step keeps the bound -/

theorem step_bounded {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (bounded : Bounded s) : Bounded t := by
  cases step
  case receive =>
    apply observe_bounded
    split
    · exact discard_bounded (receive_bounded bounded (by assumption) (by assumption)
        (by assumption) _) _
    · exact receive_bounded bounded (by assumption) (by assumption) (by assumption) _
  case send => exact send_bounded bounded
  case deliver space data target live credit level delivery =>
    refine ⟨bounded.window, bounded.owed, ?_, bounded.firstFlight, bounded.pending,
      bounded.responses, bounded.valid⟩
    intro sp
    simp only [setAt]
    split
    · rename_i hs
      subst hs
      apply AtMost.mono _ (bounded.crypto sp)
      intro i held
      obtain ⟨bytes, cursor, _⟩ := delivery
      refine ⟨?_, ?_⟩
      · have := held.1; omega
      · rw [← bytes]; exact held.2
    · exact bounded.crypto sp
  case forget space floor live raise seen owed =>
    refine ⟨?_, ?_, bounded.crypto, bounded.firstFlight, bounded.pending, bounded.responses,
      bounded.valid⟩
    · intro sp
      have := bounded.window sp
      simp only [Expected, setAt] at this ⊢
      split
      · rename_i hs; subst hs; omega
      · exact this
    · intro sp n h
      obtain ⟨atLeast, below⟩ := bounded.owed sp n h
      simp only [Expected, setAt] at below ⊢
      refine ⟨?_, below⟩
      split
      · rename_i hs
        subst hs
        exact Nat.le_of_not_lt (fun lt => h (owed n lt))
      · exact atLeast
  case streamProcessed =>
    refine ⟨bounded.window, bounded.owed, bounded.crypto, bounded.firstFlight, ?_,
      bounded.responses, bounded.valid⟩
    exact Nat.le_trans List.length_erase_le bounded.pending
  case completeServer =>
    apply discard_bounded
    exact bounded_of_view (s := s) rfl bounded
  case acked => exact bounded_of_view (s := s) ((acknowledge_bview _ _ _).trans rfl) bounded
  case lost => exact bounded_of_view (s := s) ((lose_bview _ _).trans rfl) bounded
  all_goals exact bounded_of_view (s := s) rfl bounded

/-- Spec done check 1: every reachable state keeps its peer-driven storage
within the limits of its configuration. -/
theorem reachable_bounded {s : Machine} (reachable : Reachable s) : Bounded s := by
  induction reachable with
  | start valid choice =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, valid⟩
    · intro sp; simp [Expected, initial]
    · intro sp n h; simp [initial] at h
    · intro sp; exact AtMost.le (Nat.zero_le _) (AtMost.none (fun i h => h.2 rfl))
    · simp [initial]
    · simp [initial]
    · simp [initial]
  | step _ step ih => exact step_bounded step ih

#print axioms step_bounded
#print axioms reachable_bounded


end QuicConnSpec
