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
* RFC 9000 section 7.5: per level, at most `cryptoBuffer` (at least 4096)
  out-of-order CRYPTO bytes and at most `cryptoBuffer` in-order ones waiting
  for TLS are held (`CryptoRoom`, so `reachable_crypto_total` bounds the
  whole by twice that); beyond that the frame is CRYPTO_BUFFER_EXCEEDED, or
  after the handshake it may be discarded (`CryptoFull`). A frame within the
  section's 4096-byte minimum is always accepted (`crypto_minimum`).
* RFC 9000 section 21.9 ("MAY respond ... by dropping packets"), RFC 9368
  section 2.3 and RFC 9001 section 4.3: Initial packets retained for version
  conversion, packets awaiting the stream engine's verdict and queued
  PATH_RESPONSE data each stay within their configured limits; a packet that
  would exceed one is dropped before processing (`ReceiveFull`).
* RFC 9000 sections 8, 8.1, 9 and 9.6: the connection holds state for at most
  `pathLimit` peer addresses (`Known`); a client probes the server's
  preferred address only with room for it (`Step.preferred`). An address the
  connection no longer needs is forgotten (`Step.forgetAddress`), which makes
  room (`forget_room`), and the anti-amplification limit holds across
  forgetting (`reachable_amplification`). A server counts a datagram from a new address
  while it has room for one (`Step.datagramNew`, section 8.1's "MUST count");
  with no room the datagram, and a packet from a further new address, is
  dropped before processing, and ICMP reports and route failures about such
  an address are ignored. A client holds at most two addresses, the server's
  original and preferred ones (`reachable_client_addresses`). Only the latest
  connection ID that arrived from each address is kept (`recordReceive`).

* RFC 9000 sections 5.1.1, 5.1.2 and 19.15: at most active_connection_id_limit
  active peer connection IDs, plus the preferred address's, and at most twice
  the limit retirements not yet acknowledged. A retired ID is forgotten
  together with its queued retirement, and a late copy of its
  NEW_CONNECTION_ID frame is retired again (`addPeerId`), so the connection
  keeps at most `3 * active_connection_id_limit + 1` peer IDs
  (`reachable_peer_ids`), and one frame changes at most the limit plus two
  (`new_connection_id_work`).
* Send side, which the peer drives too (`SendBounded`): at most `sentLimit`
  outstanding sent packets, the sender's own refusal (`reachable_sent_held`;
  a closing connection's close packets are not tracked, RFC 9000 section
  10.2.1); connection ID and address pairs only for usable IDs
  (`reachable_sent_paths`, RFC 9000 section 9.5); at most `responseLimit`
  remembered PATH_CHALLENGE data, forgotten when its address is validated,
  expires, is abandoned or forgotten (`reachable_challenges`, section 8.2.1);
  only HANDSHAKE_DONE's acknowledgment recorded, with NEW_CONNECTION_ID and
  NEW_TOKEN tracked while unacknowledged (`reachable_control_acked`, section
  13.3); at most `pathLimit` NEW_TOKEN tokens (`reachable_tokens`); retired
  local connection IDs forgotten, at most the peer's
  active_connection_id_limit stored (`reachable_local_ids`).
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

/-- The receive part of the bound (see `Bounded`), each part within a limit of
the configuration.

* `window`, `owed`: the received packet numbers of a space that must be
  remembered lie in `[receiveFloor, Expected)`, at most `receiveWindow` of them;
  this is all the duplicate detection (`Fresh`), acknowledgment (`ackOwed`,
  `receivedAt`) and gap detection (`ImmediateAck`) state an implementation
  keeps per number. Numbers below the floor are dropped as duplicates.
* `crypto`: CRYPTO bytes held for TLS, per level.
* `firstFlight`, `pending`, `responses`: retained Initial packets, packets
  awaiting the stream engine, and queued PATH_RESPONSE data. -/
structure RecvBounded (s : Machine) : Prop where
  window : ∀ sp, Expected s sp ≤ s.receiveFloor sp + s.config.receiveWindow
  owed : ∀ sp n, s.ackOwed sp n ≠ none → s.receiveFloor sp ≤ n ∧ n < Expected s sp
  crypto : ∀ sp, CryptoRoom s.config.cryptoBuffer (s.crypto sp)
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
    (trans : ∀ a b c, R a b → R b c → R a c) {p : Packet}
    (step : ∀ {s t : Machine} {f : Frame} {out : List Effect}, FrameStep s p f out t → R s t)
    {s t : Machine} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : R s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact refl _
  | stop => cases result; exact refl _
  | cons _ frame _ ih =>
    cases result
    exact trans _ _ _ (step frame) (ih @step rfl)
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

/-! ## CRYPTO bytes: in order and out of order (RFC 9000 section 7.5) -/

/-- A held CRYPTO byte is either in order (waiting for TLS) or out of order. -/
theorem held_split {c : Crypto} {i : Nat} : CryptoHeld c i ↔ CryptoPending c i ∨ CryptoAhead c i := by
  constructor
  · intro ⟨lo, present⟩
    by_cases front : Frontier c (i + 1)
    · exact .inl ⟨lo, front⟩
    · exact .inr ⟨lo, present, front⟩
  · rintro (⟨lo, front⟩ | ⟨lo, present, _⟩)
    · exact ⟨lo, front.2 i lo (by omega)⟩
    · exact ⟨lo, present⟩

/-- At most `a + b` things satisfy `P ∨ Q` when at most `a` satisfy `P` and
at most `b` satisfy `Q`. -/
theorem AtMost.or {P Q : α → Prop} {a b : Nat} (hp : AtMost P a) (hq : AtMost Q b) :
    AtMost (fun x => P x ∨ Q x) (a + b) := by
  classical
  intro items distinct members
  have split : ∀ l : List α, l.length =
      (l.filter (fun x => decide (P x))).length + (l.filter (fun x => !decide (P x))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        by_cases p : P x
        · simp [p, ih]; omega
        · simp [p, ih]; omega
  have split := split items
  have first := hp (items.filter (fun x => decide (P x))) (distinct.filter _)
    (fun x mem => by simpa using (List.mem_filter.mp mem).2)
  have second := hq (items.filter (fun x => !decide (P x))) (distinct.filter _)
    (fun x mem => by
      obtain ⟨inside, notP⟩ := List.mem_filter.mp mem
      rcases members x inside with p | q
      · simp [p] at notP
      · exact q)
  omega

/-- Delivering to TLS neither adds out-of-order bytes nor in-order ones. -/
theorem deliver_room {limit : Nat} {c target : Crypto} {data : List UInt8}
    (delivery : Deliver c data target) (room : CryptoRoom limit c) : CryptoRoom limit target := by
  obtain ⟨bytes, cursor, held⟩ := delivery
  have contiguous : ∀ j, c.delivered ≤ j → j < c.delivered + data.length → c.bytes j ≠ none := by
    intro j lo hi
    obtain ⟨b, hb⟩ : ∃ b, data[j - c.delivered]? = some b :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have at_ := held _ _ hb
    rw [show c.delivered + (j - c.delivered) = j by omega] at at_
    rw [at_]; simp
  refine ⟨AtMost.mono (fun i ahead => ?_) room.1, AtMost.mono (fun i pending => ?_) room.2⟩
  · obtain ⟨lo, present, notFront⟩ := ahead
    refine ⟨by omega, by rwa [bytes] at present, fun front => notFront ⟨by omega, fun j lo' hi => ?_⟩⟩
    rw [bytes]
    exact front.2 j (by omega) hi
  · obtain ⟨lo, _, front⟩ := pending
    refine ⟨by omega, by omega, fun j lo' hi => ?_⟩
    by_cases before : j < target.delivered
    · exact contiguous j lo' (by omega)
    · have := front j (by omega) hi
      rwa [bytes] at this

/-- CRYPTO storage stays within `limit` across a frame. -/
private def CryptoWithin (limit : Nat) (s t : Machine) : Prop :=
  (∀ sp, CryptoRoom limit (s.crypto sp)) → ∀ sp, CryptoRoom limit (t.crypto sp)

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
    (bounded : RecvBounded s) (fresh : Fresh s p) (capacity : ¬ ReceiveFull s p)
    (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) (v : Bool) :
    RecvBounded (recordReceive target p v) := by
  obtain ⟨gview, gowed, gcrypto, gresponses⟩ := apply_generation_view s p
  have view : View target = View s := (frames_view frames).trans gview
  simp only [View, Prod.mk.injEq] at view
  obtain ⟨largest, floor, flight, pending, role, known, config⟩ := view
  have owedWithin : OwedWithin s target := by
    intro sp n h
    have := frames_owed frames sp n h
    rwa [gowed] at this
  have crypto : ∀ sp, CryptoRoom s.config.cryptoBuffer (target.crypto sp) := by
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
  have notBlocked : ¬ WindowBlocked s p := fun h => capacity (.inr (.inl h))
  have notFlight : ¬ (s.role = .server ∧ s.versionKnown = false ∧
      s.config.firstFlightLimit ≤ s.firstFlight.length) := fun h => capacity (.inr (.inr (.inl h)))
  have notPending : ¬ (CarriesStreamFrame p.frames = true ∧
      s.config.pendingLimit ≤ s.pendingStreamPackets.length) :=
    fun h => capacity (.inr (.inr (.inr (.inl h))))
  have notResponses : ¬ s.config.responseLimit < s.pathResponses.length + ChallengeFrames p.frames :=
    fun h => capacity (.inr (.inr (.inr (.inr (.inl h)))))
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
    show CryptoRoom target.config.cryptoBuffer (target.crypto sp)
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

private theorem discard_bounded {s : Machine} (bounded : RecvBounded s) (space : Space) :
    RecvBounded (discard s space) := by
  refine ⟨bounded.window, fun sp n h => bounded.owed sp n (discard_owed s space sp n h),
    bounded.crypto, bounded.firstFlight, bounded.pending, bounded.responses, bounded.valid⟩

private theorem observe_bounded {s : Machine} (bounded : RecvBounded s) (p : Packet) (m : Bool) :
    RecvBounded (observePath s p m) :=
  ⟨bounded.window, bounded.owed, bounded.crypto, bounded.firstFlight, bounded.pending,
    bounded.responses, bounded.valid⟩

private theorem send_bounded {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (bounded : RecvBounded s) :
    RecvBounded (recordSend s space number bytes header frames) := by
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

private theorem bounded_of_view {s u : Machine} (view : BView u = BView s) (bounded : RecvBounded s) :
    RecvBounded u := by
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

/-! ## Every step keeps the receive bound -/

private theorem credit_recv {s t : Machine} (p : Packet) (bounded : RecvBounded t) :
    RecvBounded (creditNew s p t) :=
  ⟨bounded.window, bounded.owed, bounded.crypto, bounded.firstFlight, bounded.pending,
    bounded.responses, bounded.valid⟩

theorem step_recv_bounded {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (bounded : RecvBounded s) : RecvBounded t := by
  cases step
  case receive =>
    apply credit_recv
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
      exact deliver_room delivery (bounded.crypto sp)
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

/-! ## Peer addresses -/

/-- The addresses `t` holds state for are those of `s`, or satisfy `x`. -/
def KnownWithin (s t : Machine) (x : Address → Prop) : Prop :=
  ∀ a, Known t a → Known s a ∨ x a

theorem KnownWithin.trans {s u t : Machine} {x : Address → Prop}
    (first : KnownWithin s u x) (second : KnownWithin u t x) : KnownWithin s t x := by
  intro a h
  rcases second a h with known | new
  · exact first a known
  · exact .inr new

theorem KnownWithin.weaken {s t : Machine} {x y : Address → Prop} (h : KnownWithin s t x)
    (sub : ∀ a, x a → Known s a ∨ y a) : KnownWithin s t y := by
  intro a known
  rcases h a known with old | new
  · exact .inl old
  · exact sub a new

/-- At most `n` addresses after a step that adds at most `x`, when `x` is
already held or there was room for one more. -/
theorem AtMost.add_one [DecidableEq α] {P Q : α → Prop} {n : Nat} {x : α}
    (within : ∀ a, Q a → P a ∨ a = x) (room : P x ∨ AtMost P (n - 1)) (h : AtMost P n)
    (positive : 1 ≤ n) : AtMost Q n := by
  rcases room with held | room
  · exact AtMost.mono (fun a q => by rcases within a q with p | e; exact p; exact e ▸ held) h
  · intro items distinct members
    have rest : (items.erase x).length ≤ n - 1 := by
      apply room _ (distinct.erase x)
      intro a member
      have ne : a ≠ x := fun e => by
        subst e
        exact (List.Nodup.not_mem_erase distinct) member
      rcases within a (members a (List.mem_of_mem_erase member)) with p | e
      · exact p
      · exact absurd e ne
    have := List.length_erase_le (l := items) (a := x)
    by_cases present : x ∈ items
    · rw [List.length_erase_of_mem present] at rest
      omega
    · rw [List.erase_of_not_mem present] at rest
      omega

/-- Everything a machine keeps for address `a`, other than the addresses it
names in its scalar fields. -/
private def AV (s : Machine) (a : Address) :=
  (s.receivedBytes a, s.sentBytes a, s.validated a, s.mtuValidated a, s.validating a,
    s.challengeAt a, s.challengeCount a, s.validationDeadline a, s.routeMtuKnown a, s.pathMtu a,
    s.pathTooSmall a, (∃ q ∈ s.datagram, q.address = a), (∃ data, (a, data) ∈ s.pathResponses),
    (∃ data, (a, data) ∈ s.challenges), (∃ cid, (cid, a) ∈ s.receivedPaths),
    (∃ cid, (cid, a) ∈ s.sentPaths))

/-- The addresses `t` names in its scalar fields are held by `s`, or satisfy `x`. -/
private def ScalarsKnown (s t : Machine) (x : Address → Prop) : Prop :=
  ∀ b, (b = t.peerAddress ∨ b = t.lastValidated ∨ b = t.handshakePeer ∨
      t.preferredTarget = some b ∨ ∃ bytes, t.closeDatagram = some (bytes, b)) →
    Known s b ∨ x b

private theorem scalars_self (s : Machine) (x : Address → Prop) : ScalarsKnown s s x := by
  intro b h
  left
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

private theorem known_within_of {s t : Machine} {x : Address → Prop}
    (same : ∀ a, ¬ x a → AV t a = AV s a) (scalars : ScalarsKnown s t x) : KnownWithin s t x := by
  intro a h
  by_cases xa : x a
  · exact .inr xa
  have e := same a xa
  simp only [AV, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := e
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact scalars a (.inl h)
  · exact scalars a (.inr (.inl h))
  · exact scalars a (.inr (.inr (.inl h)))
  · exact scalars a (.inr (.inr (.inr (.inl h))))
  · exact scalars a (.inr (.inr (.inr (.inr h))))
  all_goals
    left
    first
      | rw [e1] at h | rw [e2] at h | rw [e3] at h | rw [e4] at h | rw [e5] at h | rw [e6] at h
      | rw [e7] at h | rw [e8] at h | rw [e9] at h | rw [e10] at h | rw [e11] at h | rw [e12] at h
      | rw [e13] at h | rw [e14] at h | rw [e15] at h | rw [e16] at h
    unfold Known
    repeat (first | exact Or.inl h | exact h | apply Or.inr)

/-- The form used below: the step changes nothing for an address `s` holds no
state for, other than those satisfying `y`. -/
private theorem known_within {s t : Machine} {y : Address → Prop}
    (same : ∀ a, ¬ Known s a → ¬ y a → AV t a = AV s a)
    (scalars : ∀ b, (b = t.peerAddress ∨ b = t.lastValidated ∨ b = t.handshakePeer ∨
      t.preferredTarget = some b ∨ ∃ bytes, t.closeDatagram = some (bytes, b)) → Known s b ∨ y b) :
    KnownWithin s t y := by
  have h := known_within_of (x := fun a => Known s a ∨ y a)
    (fun a hx => same a (fun k => hx (.inl k)) (fun k => hx (.inr k)))
    (fun b hb => .inr (scalars b hb))
  intro a known
  rcases h a known with k | k | k
  · exact .inl k
  · exact .inl k
  · exact .inr k

private theorem ne_of_known {s : Machine} {a k : Address} (hk : Known s k) (ha : ¬ Known s a) :
    a ≠ k := fun e => ha (e ▸ hk)

/-- The scalar addresses of `s` are held by `s`. -/
private theorem scalar_known {s : Machine} {b : Address}
    (h : b = s.peerAddress ∨ b = s.lastValidated ∨ b = s.handshakePeer ∨
      s.preferredTarget = some b ∨ ∃ bytes, s.closeDatagram = some (bytes, b)) : Known s b := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

private theorem validate_known {s : Machine} {address : Address} {data : List UInt8}
    {reset : Bool} (sent : (address, data) ∈ s.challenges) :
    KnownWithin s (validatePath s address data reset) (fun _ => False) := by
  have held : Known s address := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨data, sent⟩)))))))
  apply known_within
  · intro a ha _
    have ne := ne_of_known held ha
    simp [AV, validatePath, setAt, ne]
  · intro b hb
    left
    simp only [validatePath] at hb
    rcases hb with h | h | h | h | h
    · split at h
      · exact h ▸ held
      · exact scalar_known (.inl h)
    · split at h
      · exact h ▸ held
      · exact scalar_known (.inr (.inl h))
    · exact scalar_known (.inr (.inr (.inl h)))
    · split at h
      · cases h
      · exact scalar_known (.inr (.inr (.inr (.inl h))))
    · exact scalar_known (.inr (.inr (.inr (.inr h))))

private theorem frame_known {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : KnownWithin s t (· = p.source) := by
  cases h
  case pathChallenge data =>
    apply known_within
    · intro a _ hy
      simp [AV, hy]
    · intro b hb
      exact .inl (scalar_known hb)
  case pathValidated address data reset sent choice =>
    exact (validate_known sent).weaken (fun a f => f.elim)
  all_goals
    apply known_within
    · intro a _ _
      rfl
    · intro b hb
      exact .inl (scalar_known hb)

private theorem frames_known {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : KnownWithin s t (· = p.source) :=
  frames_preserve (fun s t => KnownWithin s t (· = p.source)) (fun _ _ k => .inl k)
    (fun _ _ _ ab bc => ab.trans bc) frame_known h

private theorem apply_generation_known (s : Machine) (p : Packet) :
    KnownWithin s (applyGeneration s p) (fun _ => False) := by
  unfold applyGeneration
  split
  · exact fun _ k => .inl k
  · split <;> exact fun _ k => .inl k

private theorem discard_known (s : Machine) (space : Space) :
    KnownWithin s (discard s space) (fun _ => False) := fun _ k => .inl k

private theorem record_known (s : Machine) (p : Packet) (v : Bool) :
    KnownWithin s (recordReceive s p v) (· = p.source) := by
  apply known_within
  · intro a _ hy
    cases v <;> simp [AV, recordReceive, setAt, hy]
  · intro b hb
    exact .inl (scalar_known hb)

private theorem observe_known (s : Machine) (p : Packet) (m : Bool) :
    KnownWithin s (observePath s p m) (· = p.source) := by
  apply known_within
  · intro a ha hy
    have ne : a ≠ s.peerAddress := ne_of_known (scalar_known (.inl rfl)) ha
    simp [AV, observePath, hy, ne]
  · intro b hb
    simp only [observePath] at hb
    rcases hb with h | h | h | h | h
    · split at h
      · exact .inr h
      · exact .inl (scalar_known (.inl h))
    · split at h
      · exact .inr h
      · exact .inl (scalar_known (.inr (.inl h)))
    · exact .inl (scalar_known (.inr (.inr (.inl h))))
    · exact .inl (scalar_known (.inr (.inr (.inr (.inl h)))))
    · exact .inl (scalar_known (.inr (.inr (.inr (.inr h)))))

private theorem credit_known (s : Machine) (p : Packet) (t : Machine) :
    KnownWithin t (creditNew s p t) (· = p.source) := by
  apply known_within
  · intro a _ hy
    simp only [AV, creditNew, creditBytes]
    split <;> simp [setAt, hy]
  · intro b hb
    exact .inl (scalar_known hb)

private theorem mem_erase_ne {a b : α} [BEq α] [LawfulBEq α] {l : List α} (ne : a ≠ b) :
    a ∈ l.erase b ↔ a ∈ l :=
  List.mem_erase_of_ne ne

/-- The scalar addresses a machine names. -/
private def SV (s : Machine) :=
  (s.peerAddress, s.lastValidated, s.handshakePeer, s.preferredTarget, s.closeDatagram)

private theorem send_frame_av (address : Address) (s : Machine) (f : Frame) {a : Address}
    (ne : a ≠ address) :
    AV (sendFrameState address s f) a = AV s a ∧ SV (sendFrameState address s f) = SV s := by
  cases f
  case pathResponse data =>
    refine ⟨?_, rfl⟩
    have key : (∃ d, (a, d) ∈ s.pathResponses.erase (address, data)) =
        (∃ d, (a, d) ∈ s.pathResponses) := by
      apply propext
      constructor
      · rintro ⟨d, m⟩
        exact ⟨d, List.mem_of_mem_erase m⟩
      · rintro ⟨d, m⟩
        refine ⟨d, (mem_erase_ne ?_).mpr m⟩
        intro e
        exact ne (Prod.mk.inj e).1
    simp only [AV, sendFrameState, key]
  case pathChallenge data => exact ⟨by simp [AV, sendFrameState, setAt, ne], rfl⟩
  all_goals exact ⟨rfl, rfl⟩

private theorem send_frames_av (address : Address) (s : Machine) (frames : List Frame)
    {a : Address} (ne : a ≠ address) :
    AV (frames.foldl (sendFrameState address) s) a = AV s a ∧
      SV (frames.foldl (sendFrameState address) s) = SV s := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons f frames ih =>
    obtain ⟨av, sv⟩ := ih (sendFrameState address s f)
    obtain ⟨av', sv'⟩ := send_frame_av address s f ne
    exact ⟨av.trans av', sv.trans sv'⟩

private theorem send_frames_sv (address : Address) (s : Machine) (frames : List Frame) :
    SV (frames.foldl (sendFrameState address) s) = SV s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    refine (ih _).trans ?_
    cases f <;> rfl

private theorem known_sent_path {s : Machine} {a : Address} {cid : List UInt8}
    (h : (cid, a) ∈ s.sentPaths) : Known s a := by
  unfold Known
  right; right; right; right; right; right; right; right; right; left
  exact ⟨cid, h⟩

private theorem record_send_known (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    KnownWithin s (recordSend s space number bytes header frames) (· = header.address) := by
  have sv := send_frames_sv header.address s frames
  simp only [SV, Prod.mk.injEq] at sv
  obtain ⟨v1, v2, v3, v4, v5⟩ := sv
  apply known_within
  · intro a unknown hy
    obtain ⟨av, _⟩ := send_frames_av header.address s frames hy
    simp only [AV, Prod.mk.injEq] at av
    obtain ⟨b1, _, b3, b4, b5, b6, b7, b8, b9, b10, b11, _, b13, b14, b15, _⟩ := av
    simp only [recordSend]
    split
    all_goals
      simp only [AV, discard, Prod.mk.injEq]
      refine ⟨b1, ?_, b3, b4, b5, b6, b7, b8, b9, b10, b11, ?_, b13, b14, b15, ?_⟩
      · simp [setAt, hy]
      · have hy' : ¬ header.address = a := fun e => hy e.symm
        simp [hy']
      · simp only [hy, List.mem_cons, List.mem_filter, Prod.mk.injEq, and_false,
          false_or, eq_iff_iff]
        exact ⟨fun ⟨cid, m, _⟩ => ⟨cid, m⟩,
          fun ⟨cid, m⟩ => absurd (known_sent_path m) unknown⟩
  · intro b hb
    left
    apply scalar_known
    simp only [recordSend] at hb
    split at hb
    all_goals
      simp only [discard] at hb
      rw [v1, v2, v3, v4, v5] at hb
      exact hb

private theorem expire_known (s : Machine) (now : Nat) :
    KnownWithin s (expirePaths s now) (fun _ => False) := by
  apply known_within
  · intro a ha _
    have off : s.validating a = false := by
      cases h : s.validating a
      · rfl
      · exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inr (.inr (.inl h)))))))))))))) : Known s a) ha
    simp [AV, expirePaths, off]
  · intro b hb
    left
    simp only [expirePaths] at hb
    rcases hb with h | h | h | h | h
    · split at h
      · exact scalar_known (.inr (.inl h))
      · exact scalar_known (.inl h)
    · exact scalar_known (.inr (.inl h))
    · exact scalar_known (.inr (.inr (.inl h)))
    · rw [Option.filter_eq_some_iff] at h
      exact scalar_known (.inr (.inr (.inr (.inl h.1))))
    · exact scalar_known (.inr (.inr (.inr (.inr h))))

private theorem acknowledge_known (s : Machine) (space : Space) (frames : List Frame) :
    KnownWithin s (acknowledge s space frames) (fun _ => False) := by
  induction frames generalizing s with
  | nil => exact fun _ k => .inl k
  | cons f frames ih =>
    have rest := ih (acknowledgeFrame s space f)
    cases f <;> exact rest

private theorem lose_known (s : Machine) (record : Sent) :
    KnownWithin s (lose s record) (fun _ => False) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact fun _ k => .inl k
  | cons f frames ih =>
    have rest := ih (loseFrame s f)
    cases f <;> exact rest

/-- Writing one address's value keeps the addresses held, when that address is held. -/
private theorem only_known {s t : Machine} {k : Address} (held : Known s k)
    (same : ∀ a, a ≠ k → AV t a = AV s a) (sv : SV t = SV s) :
    KnownWithin s t (fun _ => False) := by
  apply known_within
  · intro a ha _
    exact same a (ne_of_known held ha)
  · intro b hb
    simp only [SV, Prod.mk.injEq] at sv
    obtain ⟨v1, v2, v3, v4, v5⟩ := sv
    rw [v1, v2, v3, v4, v5] at hb
    exact .inl (scalar_known hb)

private theorem known_validating {s : Machine} {a : Address} (h : s.validating a = true) :
    Known s a := by
  unfold Known
  simp [h]

private theorem known_response {s : Machine} {a : Address} {d : List UInt8}
    (h : (a, d) ∈ s.pathResponses) : Known s a := by
  unfold Known
  right; right; right; right; right; right; left
  exact ⟨d, h⟩

private theorem known_datagram {s : Machine} {q : Outgoing} (h : q ∈ s.datagram) :
    Known s q.address := by
  unfold Known
  right; right; right; right; right; left
  exact ⟨q, h, rfl⟩

private theorem known_cache {s : Machine} {a : Address} {bytes : Nat}
    (h : s.closeDatagram = some (bytes, a)) : Known s a := by
  unfold Known
  right; right; right; right; left
  exact ⟨bytes, h⟩

private theorem receive_known {s target : Machine} {p : Packet} {out : List Effect} {v m : Bool}
    (frames : Frames (applyGeneration s p) p p.frames (.ok out target)) :
    KnownWithin s (creditNew s p (observePath
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p v) .initial
       else recordReceive target p v) p m)) (· = p.source) := by
  have recorded : KnownWithin target
      (if s.role = .server ∧ p.space = .handshake
       then discard (recordReceive target p v) .initial
       else recordReceive target p v) (· = p.source) := by
    split
    · exact (record_known target p v).trans ((discard_known _ _).weaken (fun _ f => f.elim))
    · exact record_known target p v
  exact ((((apply_generation_known s p).weaken (fun _ f => f.elim)).trans
    (frames_known frames)).trans recorded |>.trans (observe_known _ p m)).trans
    (credit_known s p _)

private theorem send_known {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame}
    (path : (¬ Probing frames → header.address = s.peerAddress) ∧
      (header.address = s.peerAddress ∨ s.validating header.address = true ∨
        ∃ data, (header.address, data) ∈ s.pathResponses) ∧
      IdOnPath s header.destinationId header.address) :
    KnownWithin s (recordSend s space number bytes header frames) (fun _ => False) := by
  have held : Known s header.address := by
    rcases path.2.1 with h | h | ⟨data, h⟩
    · exact .inl h
    · exact known_validating h
    · exact known_response h
  exact (record_send_known s space number bytes header frames).weaken
    (fun a e => .inl (e ▸ held))

/-- `silence` drops the datagram, so it holds no address it did not hold. -/
private theorem known_silence {s : Machine} {a : Address} (k : Known (silence s) a) : Known s a := by
  unfold Known at k ⊢
  rcases k with h | h | h | h | h | ⟨q, hq, _⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · simp [silence] at hq
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

private theorem known_silence_now {s : Machine} {a : Address} {n : Nat}
    (k : Known { silence s with now := n } a) : Known s a := known_silence k

/-- Every step keeps the addresses held, apart from the source of a received
routable packet, the source of a datagram a server counts, and the address a
client probes as the server's preferred address. -/
theorem step_known {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) :
    KnownWithin s t (fun a => (∃ p, event = .packet p ∧ a = p.source ∧ Routable s p ∧
      (Known s a ∨ AtMost (Known s) (s.config.pathLimit - 1))) ∨
      (∃ bytes, event = .datagram bytes a ∧ s.role = .server ∧
        AtMost (Known s) (s.config.pathLimit - 1)) ∨
      event = .preferred a) := by
  cases step
  case receive =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ capacity _ _ _
    exact (receive_known (by assumption)).weaken (fun a e => .inr (.inl ⟨_, rfl, e,
      (by assumption : Routable s _), by
      by_cases known : Known s a
      · exact .inl known
      · exact .inr (Classical.byContradiction fun full =>
          capacity (.inr (.inr (.inr (.inr (.inr ⟨e ▸ known, full⟩))))))⟩))
  case send => exact (send_known (by assumption)).weaken (fun _ f => f.elim)
  case clock => exact (expire_known s _).weaken (fun _ f => f.elim)
  case datagram =>
    rename_i retained known
    refine (only_known known ?_ ?_).weaken (fun _ f => f.elim)
    · intro a ne
      simp [AV, setAt, ne]
    · rfl
  case datagramNew =>
    rename_i source bytes retained server unknown room
    apply known_within
    · intro a _ other
      have ne : a ≠ source := fun e => other (.inr (.inl ⟨bytes, by rw [e], server, room⟩))
      simp [AV, setAt, ne]
    · intro b hb
      exact .inl (scalar_known hb)
  case flush =>
    rename_i sending built singleResponse size to clientInitial serverInitial pathFrames
    obtain ⟨q, member⟩ := List.exists_mem_of_ne_nil s.datagram built
    have held := known_datagram member
    rw [to q member] at held
    apply known_within
    · intro a ha _
      have none : ¬ ∃ q ∈ s.datagram, q.address = a :=
        fun ⟨q, member, e⟩ => ha (e ▸ known_datagram member)
      have key : (∃ q ∈ ([] : List Outgoing), q.address = a) = (∃ q ∈ s.datagram, q.address = a) :=
        propext ⟨fun ⟨_, m, _⟩ => absurd m List.not_mem_nil, fun h => absurd h none⟩
      simp only [AV, key]
    · intro b hb
      left
      rcases hb with h | h | h | h | h
      · exact scalar_known (.inl h)
      · exact scalar_known (.inr (.inl h))
      · exact scalar_known (.inr (.inr (.inl h)))
      · exact scalar_known (.inr (.inr (.inr (.inl h))))
      · obtain ⟨bytes', h⟩ := h
        simp only at h
        split at h
        · cases h
          exact held
        · exact known_cache h
  case completeServer =>
    have held : Known s s.peerAddress := .inl rfl
    apply known_within
    · intro a ha _
      have ne := ne_of_known held ha
      simp [AV, discard, setAt, ne]
    · intro b hb
      left
      simp only [discard] at hb
      rcases hb with h | h | h | h | h
      · exact scalar_known (.inl h)
      · exact h ▸ held
      · exact scalar_known (.inr (.inr (.inl h)))
      · exact scalar_known (.inr (.inr (.inr (.inl h))))
      · exact scalar_known (.inr (.inr (.inr (.inr h))))
  case acked => exact (acknowledge_known _ _ _).weaken (fun _ f => f.elim)
  case lost => exact (lose_known _ _).weaken (fun _ f => f.elim)
  case abandon =>
    rename_i live underway reason
    have held := known_validating underway
    apply known_within
    · intro a ha _
      have ne := ne_of_known held ha
      simp [AV, setAt, ne]
    · intro b hb
      left
      rcases hb with h | h | h | h | h
      · simp only at h
        split at h
        · exact scalar_known (.inr (.inl h))
        · exact scalar_known (.inl h)
      · exact scalar_known (.inr (.inl h))
      · exact scalar_known (.inr (.inr (.inl h)))
      · simp only [Option.filter_eq_some_iff] at h
        exact scalar_known (.inr (.inr (.inr (.inl h.1))))
      · exact scalar_known (.inr (.inr (.inr (.inr h))))
  case preferred =>
    apply known_within
    · intro a _ hy
      have ne : a ≠ _ := fun e => hy (.inr (.inr (by rw [e])))
      simp [AV, setAt, ne]
    · intro b hb
      rcases hb with h | h | h | h | h
      · exact .inl (scalar_known (.inl h))
      · exact .inl (scalar_known (.inr (.inl h)))
      · exact .inl (scalar_known (.inr (.inr (.inl h))))
      · simp only [Option.some.injEq] at h
        exact .inr (.inr (.inr (by rw [h])))
      · exact .inl (scalar_known (.inr (.inr (.inr (.inr h)))))
  case routeMtu =>
    rename_i live bound initial known
    have held := (fun x (h : x = s.peerAddress ∨ s.validating x = true) =>
      (h.elim (fun e => .inl e) known_validating : Known s x)) _ known
    refine (only_known held ?_ ?_).weaken (fun _ f => f.elim)
    · intro a ne
      simp [AV, setAt, ne]
    · rfl
  case mtu =>
    rename_i live sent path minimum decrease known
    refine (only_known known ?_ ?_).weaken (fun _ f => f.elim)
    · intro a ne
      simp [AV, setAt, ne]
    · rfl
  case minimumMtuFailed =>
    rename_i live known
    refine (only_known known ?_ ?_).weaken (fun _ f => f.elim)
    · intro a ne
      simp [AV, setAt, ne]
    · rfl
  case replayClose =>
    rename_i closing pending cache rate amplification
    refine (only_known (known_cache cache) ?_ ?_).weaken (fun _ f => f.elim)
    · intro a ne
      simp [AV, setAt, ne]
    · rfl
  case forgetAddress =>
    rename_i a live evictable
    apply known_within
    · intro x unknown _
      have ne : x ≠ a := fun e => unknown (e ▸ evictable.1)
      simp [AV, forgetAddress, setAt, ne]
    · intro b hb
      exact .inl (scalar_known hb)
  all_goals first
    | exact fun _ k => .inl k
    | exact fun _ k => .inl (known_silence k)
    | exact fun _ k => .inl (known_silence_now k)


/-! ## Connection IDs per address and the preferred-address probe -/

private def PV (s : Machine) := (s.receivedPaths, s.preferredAttempted)

private theorem frame_pv {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : PV t = PV s := by
  cases h <;> rfl

private theorem frames_pv {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : PV t = PV s :=
  frames_preserve (fun s t => PV t = PV s) (fun _ => rfl) (fun _ _ _ ab bc => bc.trans ab)
    frame_pv h

private theorem apply_generation_pv (s : Machine) (p : Packet) : PV (applyGeneration s p) = PV s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

private theorem send_frames_pv (address : Address) (s : Machine) (frames : List Frame) :
    PV (frames.foldl (sendFrameState address) s) = PV s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    refine (ih _).trans ?_
    cases f <;> rfl

private theorem record_send_pv (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : PV (recordSend s space number bytes header frames) = PV s := by
  have base := send_frames_pv header.address s frames
  simp only [PV, Prod.mk.injEq] at base
  simp only [recordSend]
  split
  all_goals
    simp only [PV, discard, Prod.mk.injEq]
    exact base

private theorem acknowledge_pv (s : Machine) (space : Space) (frames : List Frame) :
    PV (acknowledge s space frames) = PV s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have next := ih (acknowledgeFrame s space f)
    cases f <;> exact next

private theorem lose_pv (s : Machine) (record : Sent) : PV (lose s record) = PV s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    have next := ih (loseFrame s f)
    cases f <;> exact next

/-- One connection ID per address: the receive step replaces the address's
earlier pairing. -/
private theorem paths_record {s : Machine} (p : Packet) (v : Bool)
    (distinct : (s.receivedPaths.map Prod.snd).Nodup) :
    ((recordReceive s p v).receivedPaths.map Prod.snd).Nodup := by
  show (((p.destinationId, p.source) ::
    s.receivedPaths.filter (fun entry => entry.2 != p.source)).map Prod.snd).Nodup
  rw [List.map_cons, List.nodup_cons]
  constructor
  · intro member
    obtain ⟨entry, kept, same⟩ := List.mem_map.mp member
    have := (List.mem_filter.mp kept).2
    rw [same] at this
    simp at this
  · exact distinct.sublist (List.Sublist.map _ List.filter_sublist)

private theorem record_send_paths (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    (recordSend s space number bytes header frames).receivedPaths = s.receivedPaths ∧
    (recordSend s space number bytes header frames).preferredAttempted = s.preferredAttempted := by
  have same := record_send_pv s space number bytes header frames
  simp only [PV, Prod.mk.injEq] at same
  exact same

private theorem acknowledge_paths (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).receivedPaths = s.receivedPaths ∧
    (acknowledge s space frames).preferredAttempted = s.preferredAttempted := by
  have same := acknowledge_pv s space frames
  simp only [PV, Prod.mk.injEq] at same
  exact same

private theorem lose_paths (s : Machine) (record : Sent) :
    (lose s record).receivedPaths = s.receivedPaths ∧
    (lose s record).preferredAttempted = s.preferredAttempted := by
  have same := lose_pv s record
  simp only [PV, Prod.mk.injEq] at same
  exact same

theorem step_paths {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (distinct : (s.receivedPaths.map Prod.snd).Nodup) :
    (t.receivedPaths.map Prod.snd).Nodup := by
  cases step
  case receive =>
    rename_i p _ target v m _ _ _ _ _ _ _ _ _ _ _ _ _ frames _ _
    have same := (frames_pv frames).trans (apply_generation_pv _ _)
    simp only [PV, Prod.mk.injEq] at same
    have base : (target.receivedPaths.map Prod.snd).Nodup := by
      rw [same.1]
      exact distinct
    show ((creditNew s p (observePath (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p v) .initial else recordReceive target p v) p m)).receivedPaths.map
      Prod.snd).Nodup
    simp only [creditNew, observePath]
    split
    all_goals exact paths_record (s := target) p v base
  case send =>
    rw [(record_send_paths _ _ _ _ _ _).1]
    exact distinct
  case acked =>
    rw [(acknowledge_paths _ _ _).1]
    exact distinct
  case lost =>
    rw [(lose_paths _ _).1]
    exact distinct
  case forgetAddress => exact distinct.sublist (List.Sublist.map _ List.filter_sublist)
  all_goals exact distinct

theorem step_attempted {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) :
    t.preferredAttempted = s.preferredAttempted ∨ ∃ a, event = .preferred a := by
  cases step
  case receive =>
    rename_i target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frames _ _
    have same := (frames_pv frames).trans (apply_generation_pv _ _)
    simp only [PV, Prod.mk.injEq] at same
    left
    split
    all_goals exact same.2
  case send => exact .inl (record_send_paths _ _ _ _ _ _).2
  case acked => exact .inl (acknowledge_paths _ _ _).2
  case lost => exact .inl (lose_paths _ _).2
  case preferred => exact .inr ⟨_, rfl⟩
  all_goals exact .inl rfl

/-! ## Peer connection IDs (RFC 9000 sections 5.1.1, 5.1.2 and 19.15) -/

/-- A peer connection ID the connection keeps anything for: the ID itself, a
queued retirement, or a retirement sent and not yet acknowledged. -/
def StoredPeer (s : Machine) (n : Nat) : Prop :=
  (s.peerIds n).isSome = true ∨ s.retireQueue n = true ∨ s.retireInFlight n = true

/-- A retirement of sequence number `n` is queued or not yet acknowledged
(RFC 9000 section 5.1.2). -/
def QueuedPeer (s : Machine) (n : Nat) : Prop :=
  s.retireQueue n = true ∨ s.retireInFlight n = true

/-- The one active peer ID the peer's transport parameters can add without
the NEW_CONNECTION_ID check of RFC 9000 section 5.1.1: the preferred
address's, sequence 1 (`preferredPeer`). -/
def PeerExtra (s : Machine) : Nat := if s.parameters.isSome then 1 else 0

/-- The peer connection ID part of the bound (see `Bounded`).

* `stored`: a stored ID is active (at or above `retirePriorTo`) and below
  `peerSeqBound`; `queued`: so is every retirement.
* `active`: at most active_connection_id_limit active IDs (RFC 9000 section
  5.1.1), plus the preferred address's.
* `held`: active IDs and retirements together, at most three times the limit
  (the retirements' own limit is twice it, section 5.1.2), plus the preferred
  address's. -/
structure PeerBounded (s : Machine) : Prop where
  stored : ∀ n, (s.peerIds n).isSome = true → s.retirePriorTo ≤ n ∧ n < s.peerSeqBound
  positive : 1 ≤ s.peerSeqBound
  queued : ∀ n, QueuedPeer s n → n < s.peerSeqBound
  active : AtMost (fun n => ActivePeer s n = true) (s.config.activeIdLimit + PeerExtra s)
  held : AtMost (fun n => ActivePeer s n = true ∨ QueuedPeer s n)
    (3 * s.config.activeIdLimit + PeerExtra s)

theorem active_eq (s : Machine) (n : Nat) :
    ActivePeer s n = ((n == 0 || (s.peerIds n).isSome) && decide (s.retirePriorTo ≤ n)) := by
  unfold ActivePeer PeerCid
  cases n <;> simp

theorem PeerBounded.active_below (h : PeerBounded s) (a : ActivePeer s n = true) :
    n < s.peerSeqBound := by
  rw [active_eq] at a
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at a
  rcases a.1 with zero | stored
  · have := h.positive; omega
  · exact (h.stored n stored).2

/-- Under the bound, a stored ID is an active one. -/
theorem PeerBounded.stored_active (h : PeerBounded s) (stored : (s.peerIds n).isSome = true) :
    ActivePeer s n = true := by
  rw [active_eq]
  simp [stored, (h.stored n stored).1]

/-- A count over `List.range B` is an `AtMost` when every member is below `B`. -/
theorem AtMost.of_range {P : Nat → Bool} {B L : Nat} (below : ∀ n, P n = true → n < B)
    (count : ((List.range B).filter P).length ≤ L) : AtMost (fun n => P n = true) L := by
  intro items distinct members
  have sub : items ⊆ (List.range B).filter P := fun x mem =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (below x (members x mem)), members x mem⟩
  exact Nat.le_trans (List.Nodup.length_le_of_subset distinct sub) count

/-- One more member allows one more. -/
theorem AtMost.insert [DecidableEq α] {P Q : α → Prop} {n : Nat} {x : α}
    (within : ∀ a, Q a → P a ∨ a = x) (h : AtMost P n) : AtMost Q (n + 1) :=
  AtMost.add_one within (.inr (by simpa using h)) (h.le (Nat.le_succ n)) (by omega)

/-- The fields the peer ID bound reads, other than the retirement queues. -/
private def PeerSame (s t : Machine) : Prop :=
  t.peerIds = s.peerIds ∧ t.peerSeqBound = s.peerSeqBound ∧ t.retirePriorTo = s.retirePriorTo ∧
    t.parameters = s.parameters ∧ t.config = s.config

private theorem peer_within {s t : Machine} (same : PeerSame s t)
    (sub : ∀ n, QueuedPeer t n → QueuedPeer s n) (h : PeerBounded s) : PeerBounded t := by
  obtain ⟨ids, bound, prior, parameters, config⟩ := same
  have active : ∀ n, ActivePeer t n = ActivePeer s n := fun n => by
    rw [active_eq, active_eq, ids, prior]
  have extra : PeerExtra t = PeerExtra s := by simp only [PeerExtra, parameters]
  refine ⟨fun n stored => ?_, by rw [bound]; exact h.positive,
    fun n q => by rw [bound]; exact h.queued n (sub n q), ?_, ?_⟩
  · rw [ids] at stored
    rw [prior, bound]
    exact h.stored n stored
  · rw [config, extra]
    exact AtMost.mono (fun n a => by rwa [active] at a) h.active
  · rw [config, extra]
    refine AtMost.mono (fun n a => ?_) h.held
    rcases a with a | q
    · exact .inl (by rwa [active] at a)
    · exact .inr (sub n q)

private def PeerView (s : Machine) :=
  (s.peerIds, s.peerSeqBound, s.retirePriorTo, s.retireQueue, s.retireInFlight, s.parameters,
    s.config)

private theorem peer_view {s t : Machine} (h : PeerBounded s) (same : PeerView t = PeerView s) :
    PeerBounded t := by
  simp only [PeerView, Prod.mk.injEq] at same
  obtain ⟨ids, bound, prior, queue, flight, parameters, config⟩ := same
  refine peer_within ⟨ids, bound, prior, parameters, config⟩ (fun n q => ?_) h
  unfold QueuedPeer at *
  rwa [queue, flight] at q

/-- What `addPeerId` keeps of the bound, without its two limits. -/
private theorem add_peer_shape (h : PeerBounded s) (seq retire : Nat) (cid token : List UInt8) :
    (∀ n, ((addPeerId s seq retire cid token).peerIds n).isSome = true →
      (addPeerId s seq retire cid token).retirePriorTo ≤ n ∧
        n < (addPeerId s seq retire cid token).peerSeqBound) ∧
    1 ≤ (addPeerId s seq retire cid token).peerSeqBound ∧
    (∀ n, QueuedPeer (addPeerId s seq retire cid token) n →
      n < (addPeerId s seq retire cid token).peerSeqBound) ∧
    (∀ n, ActivePeer (addPeerId s seq retire cid token) n = true →
      ActivePeer s n = true ∨ n = seq) ∧
    (∀ n, QueuedPeer (addPeerId s seq retire cid token) n →
      QueuedPeer s n ∨ ActivePeer s n = true ∨ n = seq) := by
  have positive := h.positive
  refine ⟨fun n stored => ?_, ?_, fun n q => ?_, fun n a => ?_, fun n q => ?_⟩
  · simp only [addPeerId] at stored ⊢
    split at stored
    · simp at stored
    · split at stored
      · rename_i fresh
        simp only [Bool.and_eq_true, beq_iff_eq] at fresh
        omega
      · have := h.stored n stored
        omega
  · simp only [addPeerId]; omega
  · simp only [QueuedPeer, addPeerId, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true'] at q ⊢
    rcases q with (((queue | ⟨_, stored⟩) | ⟨⟨zero, _⟩, _⟩) | ⟨⟨same, _⟩, _⟩) | flight
    · have := h.queued n (.inl queue); omega
    · have := h.stored n stored; omega
    · omega
    · omega
    · have := h.queued n (.inr flight); omega
  · rw [active_eq] at a ⊢
    simp only [addPeerId, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at a ⊢
    obtain ⟨present, above⟩ := a
    rcases present with zero | stored
    · left; exact ⟨.inl zero, by omega⟩
    · split at stored
      · simp at stored
      · split at stored
        · rename_i fresh
          exact .inr fresh.2
        · left; exact ⟨.inr stored, (h.stored n stored).1⟩
  · simp only [QueuedPeer, addPeerId, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.not_eq_true'] at q
    rcases q with (((queue | ⟨_, stored⟩) | ⟨⟨zero, prior⟩, _⟩) | ⟨⟨same, _⟩, _⟩) | flight
    · exact .inl (.inl queue)
    · exact .inr (.inl (h.stored_active stored))
    · refine .inr (.inl ?_)
      rw [active_eq]
      simp [zero, prior]
    · exact .inr (.inr same)
    · exact .inl (.inr flight)

/-- A NEW_CONNECTION_ID frame the connection accepted keeps the bound: its two
limits (RFC 9000 sections 5.1.1 and 5.1.2) are premises of the frame step. -/
private theorem add_peer_bounded (h : PeerBounded s) {seq retire : Nat} {cid token : List UInt8}
    (limit : ActivePeerCount (addPeerId s seq retire cid token) ≤ s.config.activeIdLimit)
    (backlog : RetireBacklog (addPeerId s seq retire cid token) ≤ 2 * s.config.activeIdLimit) :
    PeerBounded (addPeerId s seq retire cid token) := by
  obtain ⟨stored, positive, queued, _, _⟩ := add_peer_shape h seq retire cid token
  have below : ∀ n, ActivePeer (addPeerId s seq retire cid token) n = true →
      n < (addPeerId s seq retire cid token).peerSeqBound := by
    intro n a
    rw [active_eq] at a
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at a
    rcases a.1 with zero | present
    · omega
    · exact (stored n present).2
  have active := AtMost.of_range below limit
  have retirements : AtMost (QueuedPeer (addPeerId s seq retire cid token))
      (2 * s.config.activeIdLimit) := by
    refine AtMost.mono (fun n q => ?_) (AtMost.of_range
      (P := fun n => (addPeerId s seq retire cid token).retireQueue n ||
        (addPeerId s seq retire cid token).retireInFlight n)
      (fun n q => queued n (by simpa [QueuedPeer] using q)) backlog)
    simpa [QueuedPeer] using q
  refine ⟨stored, positive, queued, AtMost.le (Nat.le_add_right _ _) active, ?_⟩
  have both := AtMost.or active retirements
  exact AtMost.le (by show _ ≤ 3 * s.config.activeIdLimit + _; omega) both

private theorem frame_peer {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) (h : PeerBounded s) : PeerBounded t := by
  cases step
  case newConnectionId limit backlog => exact add_peer_bounded h limit backlog
  all_goals exact peer_view h rfl

private theorem frames_peer {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : PeerBounded s → PeerBounded t :=
  frames_preserve (fun s t => PeerBounded s → PeerBounded t) (fun _ h => h)
    (fun _ _ _ ab bc h => bc (ab h)) (fun step => frame_peer step) h

private theorem apply_generation_peer (s : Machine) (p : Packet) :
    PeerView (applyGeneration s p) = PeerView s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

private theorem send_frames_peer (address : Address) (s : Machine) (frames : List Frame) :
    PeerSame s (frames.foldl (sendFrameState address) s) ∧
    ∀ n, QueuedPeer (frames.foldl (sendFrameState address) s) n →
      QueuedPeer s n ∨ Frame.retireConnectionId n ∈ frames := by
  induction frames generalizing s with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => .inl q⟩
  | cons f frames ih =>
    obtain ⟨⟨ids, bound, prior, parameters, config⟩, sub⟩ := ih (sendFrameState address s f)
    have first : PeerSame s (sendFrameState address s f) ∧
        ∀ n, QueuedPeer (sendFrameState address s f) n →
          QueuedPeer s n ∨ Frame.retireConnectionId n ∈ [f] := by
      cases f
      case retireConnectionId seq =>
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => ?_⟩
        by_cases same : n = seq
        · exact .inr (by simp [same])
        · left
          simpa [QueuedPeer, sendFrameState, setAt, same] using q
      all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => .inl q⟩
    obtain ⟨⟨ids', bound', prior', parameters', config'⟩, sub'⟩ := first
    refine ⟨⟨ids.trans ids', bound.trans bound', prior.trans prior', parameters.trans parameters',
      config.trans config'⟩, fun n q => ?_⟩
    rcases sub n q with q | mem
    · rcases sub' n q with q | mem
      · exact .inl q
      · exact .inr (by simp at mem; simp [mem])
    · exact .inr (List.mem_cons_of_mem _ mem)

private theorem record_send_peer (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    PeerSame s (recordSend s space number bytes header frames) ∧
    ∀ n, QueuedPeer (recordSend s space number bytes header frames) n →
      QueuedPeer s n ∨ Frame.retireConnectionId n ∈ frames := by
  have base := send_frames_peer header.address s frames
  simp only [recordSend]
  split
  all_goals exact base

private theorem acknowledge_peer (s : Machine) (space : Space) (frames : List Frame) :
    PeerSame s (acknowledge s space frames) ∧
    ∀ n, QueuedPeer (acknowledge s space frames) n → QueuedPeer s n := by
  induction frames generalizing s with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => q⟩
  | cons f frames ih =>
    obtain ⟨⟨ids, bound, prior, parameters, config⟩, sub⟩ := ih (acknowledgeFrame s space f)
    have first : PeerSame s (acknowledgeFrame s space f) ∧
        ∀ n, QueuedPeer (acknowledgeFrame s space f) n → QueuedPeer s n := by
      cases f
      case retireConnectionId seq =>
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => ?_⟩
        by_cases same : n = seq
        · simp [QueuedPeer, acknowledgeFrame, setAt, same] at q
        · simpa [QueuedPeer, acknowledgeFrame, setAt, same] using q
      all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => q⟩
    obtain ⟨⟨ids', bound', prior', parameters', config'⟩, sub'⟩ := first
    exact ⟨⟨ids.trans ids', bound.trans bound', prior.trans prior', parameters.trans parameters',
      config.trans config'⟩, fun n q => sub' n (sub n q)⟩

private theorem lose_peer (s : Machine) (record : Sent) :
    PeerSame s (lose s record) ∧ ∀ n, QueuedPeer (lose s record) n → QueuedPeer s n := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => q⟩
  | cons f frames ih =>
    obtain ⟨⟨ids, bound, prior, parameters, config⟩, sub⟩ := ih (loseFrame s f)
    have first : PeerSame s (loseFrame s f) ∧ ∀ n, QueuedPeer (loseFrame s f) n → QueuedPeer s n := by
      cases f
      case retireConnectionId seq =>
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => ?_⟩
        by_cases same : n = seq
        · subst same
          simp only [QueuedPeer, loseFrame, setAt_same, Bool.or_eq_true] at q
          rcases q with (q | q) | q
          · exact .inl q
          · exact .inr q
          · exact .inr q
        · simpa [QueuedPeer, loseFrame, setAt, same] using q
      all_goals exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun n q => q⟩
    obtain ⟨⟨ids', bound', prior', parameters', config'⟩, sub'⟩ := first
    exact ⟨⟨ids.trans ids', bound.trans bound', prior.trans prior', parameters.trans parameters',
      config.trans config'⟩, fun n q => sub' n (sub n q)⟩

/-- Sending keeps the bound: a RETIRE_CONNECTION_ID frame is sent only for a
queued retirement, which stays counted until acknowledged. -/
private theorem send_peer_bounded (h : PeerBounded s)
    (valid : ∀ f ∈ frames, SendFrame s space header.address f) :
    PeerBounded (recordSend s space number bytes header frames) := by
  obtain ⟨same, sub⟩ := record_send_peer s space number bytes header frames
  refine peer_within same (fun n q => ?_) h
  rcases sub n q with q | mem
  · exact q
  · have frame := valid _ mem
    simp only [SendFrame] at frame
    exact .inl frame.2.2.2.2

/-- Retiring by prefix keeps the bound: what stays was active and what is
queued was active or queued. -/
private theorem retire_peer_bounded (h : PeerBounded s) (active : ActivePeer s seq = true) :
    PeerBounded (retirePeer s seq) := by
  have prior : s.retirePriorTo ≤ seq := by
    rw [active_eq] at active
    simp only [Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.2
  have stays : ∀ n, ActivePeer (retirePeer s seq) n = true → ActivePeer s n = true := by
    intro n a
    have floor : (retirePeer s seq).retirePriorTo = seq + 1 := rfl
    have ids : (retirePeer s seq).peerIds n = if n ≤ seq then none else s.peerIds n := rfl
    rw [active_eq, floor, ids] at a
    rw [active_eq]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at a ⊢
    obtain ⟨present, above⟩ := a
    have later : ¬ n ≤ seq := by omega
    refine ⟨?_, by omega⟩
    rcases present with zero | stored
    · exact .inl zero
    · simp only [later, ↓reduceIte] at stored
      exact .inr stored
  have queued : ∀ n, QueuedPeer (retirePeer s seq) n → QueuedPeer s n ∨ ActivePeer s n = true := by
    intro n q
    simp only [QueuedPeer, retirePeer, Bool.or_eq_true, Bool.and_eq_true] at q
    rcases q with (queue | ⟨_, a⟩) | flight
    · exact .inl (.inl queue)
    · exact .inr a
    · exact .inl (.inr flight)
  refine ⟨fun n stored => ?_, h.positive, fun n q => ?_, ?_, ?_⟩
  · simp only [retirePeer] at stored ⊢
    split at stored
    · simp at stored
    · rename_i above
      exact ⟨by omega, (h.stored n stored).2⟩
  · rcases queued n q with q | a
    · exact h.queued n q
    · exact h.active_below a
  · exact AtMost.mono (fun n a => stays n a) h.active
  · refine AtMost.mono (fun n a => ?_) h.held
    rcases a with a | q
    · exact .inl (stays n a)
    · rcases queued n q with q | a
      · exact .inr q
      · exact .inl a

/-- The peer's transport parameters keep the bound: the preferred address's
connection ID is the one active ID allowed beyond the limit. -/
private theorem parameters_peer_bounded (h : PeerBounded s) (once : s.parameters = none) :
    PeerBounded (takeParameters s p) := by
  have none_extra : PeerExtra s = 0 := by simp [PeerExtra, once]
  have extra : PeerExtra (takeParameters s p) = 1 := by simp [PeerExtra, takeParameters]
  unfold takeParameters
  unfold preferredPeer
  split
  · rename_i cid token preferred
    obtain ⟨stored, positive, queued, active, sub⟩ := add_peer_shape h 1 0 cid token
    have active' := h.active
    have held' := h.held
    rw [none_extra] at active' held'
    refine ⟨stored, positive, queued, ?_, ?_⟩
    · show AtMost _ (s.config.activeIdLimit + PeerExtra (takeParameters s p))
      rw [extra]
      refine AtMost.insert (x := 1) (fun n a => ?_) (by simpa using active')
      have : ActivePeer (addPeerId s 1 0 cid token) n = true := by
        rw [active_eq] at a ⊢
        exact a
      exact active n this
    · show AtMost _ (3 * s.config.activeIdLimit + PeerExtra (takeParameters s p))
      rw [extra]
      refine AtMost.insert (x := 1) (fun n a => ?_) (by simpa using held')
      rcases a with a | q
      · have : ActivePeer (addPeerId s 1 0 cid token) n = true := by
          rw [active_eq] at a ⊢
          exact a
        rcases active n this with a | e
        · exact .inl (.inl a)
        · exact .inr e
      · rcases sub n q with q | a | e
        · exact .inl (.inr q)
        · exact .inl (.inl a)
        · exact .inr e
  · refine ⟨h.stored, h.positive, h.queued, ?_, ?_⟩
    · show AtMost _ (s.config.activeIdLimit + PeerExtra (takeParameters s p))
      rw [extra]
      exact AtMost.mono (fun n a => by rw [active_eq] at a ⊢; exact a) (h.active.le (by omega))
    · show AtMost _ (3 * s.config.activeIdLimit + PeerExtra (takeParameters s p))
      rw [extra]
      refine AtMost.mono (fun n a => ?_) (h.held.le (by omega))
      rcases a with a | q
      · exact .inl (by rw [active_eq] at a ⊢; exact a)
      · exact .inr q

/-- Every step keeps the peer connection ID bound. -/
theorem step_peer {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (h : PeerBounded s) : PeerBounded t := by
  cases step
  case receive =>
    rename_i p _ target v m _ _ _ _ _ _ _ _ _ _ _ _ _ frames _ _
    have middle := frames_peer frames (peer_view h (apply_generation_peer s p))
    show PeerBounded (creditNew s p (observePath (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p v) .initial else recordReceive target p v) p m))
    split
    all_goals exact peer_view middle rfl
  case send => exact send_peer_bounded h (by assumption)
  case acked =>
    obtain ⟨same, sub⟩ := acknowledge_peer _ _ _
    exact peer_within same sub (peer_view h rfl)
  case lost =>
    obtain ⟨same, sub⟩ := lose_peer _ _
    exact peer_within same sub (peer_view h rfl)
  case retire => exact retire_peer_bounded h (by assumption)
  case parameters => exact parameters_peer_bounded h (by assumption)
  all_goals exact peer_view h rfl

/-- The peer connection ID bound holds at the start. -/
theorem initial_peer (valid : LocalValid config) :
    PeerBounded (initial role aead config localId original peer token address validatedToken) := by
  have limit : 2 ≤ config.activeIdLimit := valid.2.2.1
  have only : ∀ n, ActivePeer (initial role aead config localId original peer token address
      validatedToken) n = true → n = 0 := by
    intro n a
    rw [active_eq] at a
    simpa [initial] using a
  have single : AtMost (fun n : Nat => n = 0) 1 := by
    intro items distinct members
    match items, distinct, members with
    | [], _, _ => simp
    | [_], _, _ => simp
    | x :: y :: _, distinct, members =>
      have hx := members x (by simp)
      have hy := members y (by simp)
      exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1
  refine ⟨fun n stored => by simp [initial] at stored, by simp [initial],
    fun n q => by simp [QueuedPeer, initial] at q, ?_, ?_⟩
  · exact AtMost.le (by simp [initial]; omega) (AtMost.mono only single)
  · refine AtMost.le (by simp [initial]; omega) (AtMost.mono (fun n a => ?_) single)
    rcases a with a | q
    · exact only n a
    · simp [QueuedPeer, initial] at q

#print axioms step_peer

/-! ## Send-side histories -/

/-- At most `n - 1` once a member of an `AtMost P n` set is gone. -/
theorem AtMost.remove {P Q : α → Prop} {n : Nat} {x : α} (h : AtMost P n) (held : P x)
    (within : ∀ b, Q b → P b ∧ b ≠ x) : AtMost Q (n - 1) := by
  intro items distinct members
  have outside : x ∉ items := fun mem => (within x (members x mem)).2 rfl
  have := h (x :: items) (List.nodup_cons.mpr ⟨outside, distinct⟩) (fun b mem => by
    rcases List.mem_cons.mp mem with e | mem
    · exact e ▸ held
    · exact (within b (members b mem)).1)
  simp at this
  omega


/-- At most `n` things satisfy `Q` when each is the image under `f` of
something satisfying `P`, and at most `n` things satisfy `P`. -/
theorem AtMost.image {P : β → Prop} {Q : α → Prop} {n : Nat} (f : β → Option α)
    (h : AtMost P n) (cover : ∀ a, Q a → ∃ b, P b ∧ f b = some a) : AtMost Q n := by
  intro items distinct members
  have lift : ∀ items : List α, items.Nodup → (∀ x ∈ items, Q x) →
      ∃ bs : List β, bs.length = items.length ∧ bs.Nodup ∧
        ∀ b ∈ bs, P b ∧ ∃ a ∈ items, f b = some a := by
    intro items
    induction items with
    | nil => exact fun _ _ => ⟨[], rfl, List.nodup_nil, fun b mem => by simp at mem⟩
    | cons x xs ih =>
      intro distinct members
      obtain ⟨outside, rest⟩ := List.nodup_cons.mp distinct
      obtain ⟨bs, length, nodup, inside⟩ := ih rest (fun y mem => members y (by simp [mem]))
      obtain ⟨b, pb, fb⟩ := cover x (members x (by simp))
      refine ⟨b :: bs, by simp [length], List.nodup_cons.mpr ⟨fun mem => ?_, nodup⟩, ?_⟩
      · obtain ⟨_, a, ina, fa⟩ := inside b mem
        rw [fb] at fa
        cases fa
        exact outside ina
      · intro c mem
        rcases List.mem_cons.mp mem with e | mem
        · subst e; exact ⟨pb, x, by simp, fb⟩
        · obtain ⟨pc, a, ina, fa⟩ := inside c mem
          exact ⟨pc, a, by simp [ina], fa⟩
  obtain ⟨bs, length, nodup, inside⟩ := lift items distinct members
  rw [← length]
  exact h bs nodup (fun b mem => (inside b mem).1)

/-- A list of distinct pairs whose first components take at most `A` values and
second components at most `P` values has at most `A * P` members. -/
theorem pairs_le {L : List (α × β)} (distinct : L.Nodup) {A P : Nat}
    (fst : AtMost (fun c => ∃ b, (c, b) ∈ L) A) (snd : AtMost (fun b => ∃ c, (c, b) ∈ L) P) :
    L.length ≤ A * P := by
  classical
  induction A generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons x xs =>
      have := fst [x.1] (by simp) (fun c mem => ⟨x.2, by simp at mem; simp [mem]⟩)
      simp at this
  | succ A ih =>
    cases L with
    | nil => simp
    | cons x xs =>
      let L := x :: xs
      have split : L.length = (L.filter (fun e => decide (e.1 = x.1))).length +
          (L.filter (fun e => !decide (e.1 = x.1))).length := by
        clear ih fst snd distinct
        generalize L = l
        induction l with
        | nil => rfl
        | cons y ys ih =>
          by_cases p : y.1 = x.1
          · simp [p, ih]; omega
          · simp [p, ih]; omega
      have first : (L.filter (fun e => decide (e.1 = x.1))).length ≤ P := by
        have one : AtMost (fun e => e ∈ L.filter (fun e => decide (e.1 = x.1))) P :=
          AtMost.image (fun b => some (x.1, b)) snd (fun e mem => by
            obtain ⟨inside, same⟩ := List.mem_filter.mp mem
            simp only [decide_eq_true_eq] at same
            refine ⟨e.2, ⟨e.1, inside⟩, ?_⟩
            rw [← same])
        exact one _ (distinct.filter _) (fun e mem => mem)
      have second : (L.filter (fun e => !decide (e.1 = x.1))).length ≤ A * P := by
        apply ih (distinct.filter _)
        · have held : ∃ b, (x.1, b) ∈ x :: xs := ⟨x.2, by simp⟩
          have : AtMost (fun c => ∃ b, (c, b) ∈ L.filter (fun e => !decide (e.1 = x.1)))
              (A + 1 - 1) := AtMost.remove fst held (fun c ⟨b, mem⟩ => by
            obtain ⟨inside, other⟩ := List.mem_filter.mp mem
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at other
            exact ⟨⟨b, inside⟩, other⟩)
          exact this
        · exact AtMost.mono (fun b ⟨c, mem⟩ => ⟨c, (List.mem_filter.mp mem).1⟩) snd
      have total := split
      simp only [L] at total first second
      rw [total, Nat.succ_mul]
      omega

/-- The send-side part of the bound (see `Bounded`).

* `held`: outstanding sent packets (`SentHeld`), at most `sentLimit`.
* `pathsNodup`, `pathIds`: the connection ID and address pairs used to send,
  distinct, with at most active_connection_id_limit plus one connection IDs:
  only usable ones are kept (`recordSend`).
* `challenges`, `smallNodup`, `smallKept`: PATH_CHALLENGE data remembered, at
  most `responseLimit`, and the small-datagram marks only of those, once each.
* `control`: only HANDSHAKE_DONE's acknowledgment is recorded.
* `tokens`: NEW_TOKEN tokens queued or unacknowledged, at most `pathLimit`.
* `issued`, `localStored`, `localIds`: stored local connection IDs are issued,
  nonzero and at most the peer's active_connection_id_limit (`Step.issue`'s
  `limit`); retired ones are forgotten. -/
structure SendBounded (s : Machine) : Prop where
  held : AtMost (SentHeld s) s.config.sentLimit
  pathsNodup : s.sentPaths.Nodup
  pathIds : AtMost (fun cid => ∃ a, (cid, a) ∈ s.sentPaths) (s.config.activeIdLimit + 1)
  challenges : s.challenges.length ≤ s.config.responseLimit
  smallNodup : s.smallChallenges.Nodup
  smallKept : ∀ d ∈ s.smallChallenges, ∃ a, (a, d) ∈ s.challenges
  control : s.controlAcked = [] ∨ s.controlAcked = [.handshakeDone]
  tokens : s.tokenQueue.length + s.tokensInFlight.length ≤ s.config.pathLimit
  issued : 1 ≤ s.localIssued
  localStored : ∀ n, (s.localIds n).isSome = true → 1 ≤ n ∧ n < s.localIssued
  localIds : AtMost (fun n => (s.localIds n).isSome = true)
    ((s.parameters.map (·.activeIdLimit)).getD 0)

/-- The bound carries over to a state whose fields are no larger. -/
private theorem SendBounded.of {s t : Machine} (h : SendBounded s)
    (config : t.config = s.config) (paths : t.sentPaths.Sublist s.sentPaths)
    (sent : ∀ k, SentHeld t k → SentHeld s k)
    (challenges : t.challenges.length ≤ s.challenges.length)
    (smallNodup : t.smallChallenges.Nodup)
    (smallKept : ∀ d ∈ t.smallChallenges, ∃ a, (a, d) ∈ t.challenges)
    (control : t.controlAcked = [] ∨ t.controlAcked = [.handshakeDone])
    (tokens : t.tokenQueue.length + t.tokensInFlight.length ≤
      s.tokenQueue.length + s.tokensInFlight.length)
    (localIds : ∀ n, (t.localIds n).isSome = true → (s.localIds n).isSome = true)
    (issued : t.localIssued = s.localIssued) (parameters : t.parameters = s.parameters) :
    SendBounded t := by
  refine ⟨?_, ?_, ?_, ?_, smallNodup, smallKept, control, ?_, ?_, ?_, ?_⟩
  · rw [config]; exact AtMost.mono sent h.held
  · exact h.pathsNodup.sublist paths
  · rw [config]
    exact AtMost.mono (fun cid ⟨a, mem⟩ => ⟨a, paths.subset mem⟩) h.pathIds
  · rw [config]; exact Nat.le_trans challenges h.challenges
  · rw [config]; exact Nat.le_trans tokens h.tokens
  · rw [issued]; exact h.issued
  · intro n stored; rw [issued]; exact h.localStored n (localIds n stored)
  · rw [parameters]; exact AtMost.mono (fun n stored => localIds n stored) h.localIds

/-- Every field the send-side bound reads. -/
private def SView (s : Machine) :=
  (s.sent, s.sentPaths, s.challenges, s.smallChallenges, s.controlAcked, s.tokenQueue,
    s.tokensInFlight, s.localIds, s.localIssued, s.parameters, s.config)

private theorem SendBounded.view {s t : Machine} (h : SendBounded s) (view : SView t = SView s) :
    SendBounded t := by
  simp only [SView, Prod.mk.injEq] at view
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := view
  refine h.of e11 (e2 ▸ .refl _) (fun k held => by simpa [SentHeld, e1] using held)
    (by rw [e3]; exact Nat.le_refl _)
    (by rw [e4]; exact h.smallNodup) (by rw [e4, e3]; exact h.smallKept) (by rw [e5]; exact h.control)
    (by rw [e6, e7]; exact Nat.le_refl _) (fun n stored => by rwa [e8] at stored) e9 e10

/-- Clearing a number space's sent records keeps the bound. -/
private theorem SendBounded.discarded {s : Machine} (h : SendBounded s) (space : Space) :
    SendBounded (QuicConnSpec.discard s space) := by
  refine h.of rfl (.refl _) (fun k held => ?_) (Nat.le_refl _) h.smallNodup h.smallKept h.control
    (Nat.le_refl _) (fun _ stored => stored) rfl rfl
  obtain ⟨r, at_, rest⟩ := held
  by_cases same : k.1 = space
  · simp [QuicConnSpec.discard, setAt, same] at at_
  · exact ⟨r, by simpa [QuicConnSpec.discard, setAt, same] using at_, rest⟩

private theorem keep_small_nodup (C : List (Address × List UInt8)) {small : List (List UInt8)}
    (h : small.Nodup) : (keepSmall C small).Nodup := h.filter _

private theorem keep_small_kept (C : List (Address × List UInt8)) (small : List (List UInt8)) :
    ∀ d ∈ keepSmall C small, ∃ a, (a, d) ∈ C := by
  intro d mem
  obtain ⟨_, found⟩ := List.mem_filter.mp mem
  obtain ⟨e, inside, same⟩ := List.any_eq_true.mp found
  have : e.2 = d := by simpa using same
  exact ⟨e.1, by rw [← this]; exact inside⟩

/-- Forgetting some challenges, and the small-datagram marks of those, keeps the bound. -/
private theorem SendBounded.filter {s t : Machine} (h : SendBounded s) (q : Address × List UInt8 → Bool)
    (config : t.config = s.config) (paths : t.sentPaths.Sublist s.sentPaths)
    (sent : t.sent = s.sent) (challenges : t.challenges = s.challenges.filter q)
    (small : t.smallChallenges = keepSmall (s.challenges.filter q) s.smallChallenges)
    (control : t.controlAcked = s.controlAcked) (queue : t.tokenQueue = s.tokenQueue)
    (flight : t.tokensInFlight = s.tokensInFlight) (localIds : t.localIds = s.localIds)
    (issued : t.localIssued = s.localIssued) (parameters : t.parameters = s.parameters) :
    SendBounded t := by
  refine h.of config paths (fun k held => by simpa [SentHeld, sent] using held)
    (by rw [challenges]; exact List.length_filter_le _ _)
    (by rw [small]; exact keep_small_nodup _ h.smallNodup)
    (by rw [small, challenges]; exact keep_small_kept _ _) (by rw [control]; exact h.control)
    (by rw [queue, flight]; exact Nat.le_refl _) (fun n stored => by rwa [localIds] at stored)
    issued parameters

private theorem add_small_facts (C : List (Address × List UInt8)) (new : List (List UInt8)) :
    ∀ small : List (List UInt8), small.Nodup →
      (addSmall C small new).Nodup ∧
        ∀ d ∈ addSmall C small new, d ∈ small ∨ ∃ a, (a, d) ∈ C := by
  induction new with
  | nil => exact fun small h => ⟨h, fun d mem => .inl mem⟩
  | cons x xs ih =>
    intro small h
    simp only [addSmall, List.foldl_cons] at ih ⊢
    split
    · rename_i found
      have nodup : (small.insert x).Nodup := by
        by_cases present : x ∈ small
        · simpa [List.insert_of_mem present] using h
        · simpa [List.insert_of_not_mem present] using List.nodup_cons.mpr ⟨present, h⟩
      obtain ⟨nd, mem⟩ := ih (small.insert x) nodup
      refine ⟨nd, fun d inside => ?_⟩
      rcases mem d inside with old | new
      · rcases List.mem_insert_iff.mp old with e | old
        · subst e
          obtain ⟨e, inside, same⟩ := List.any_eq_true.mp found
          have : e.2 = d := by simpa using same
          exact .inr ⟨e.1, by rw [← this]; exact inside⟩
        · exact .inl old
      · exact .inr new
    · exact ih small h

/-- `sendFrameState` keeps the fields of the send-side bound it does not grow. -/
private theorem send_frames_send (address : Address) (frames : List Frame) :
    ∀ s : Machine,
      let t := frames.foldl (sendFrameState address) s
      t.sent = s.sent ∧ t.sentPaths = s.sentPaths ∧ t.smallChallenges = s.smallChallenges ∧
      t.controlAcked = s.controlAcked ∧ t.localIds = s.localIds ∧
      t.localIssued = s.localIssued ∧ t.parameters = s.parameters ∧ t.config = s.config ∧
      t.tokenQueue.length + t.tokensInFlight.length ≤ s.tokenQueue.length + s.tokensInFlight.length ∧
      (∀ x ∈ s.challenges, x ∈ t.challenges) ∧
      t.challenges.length ≤ s.challenges.length + ChallengeFrames frames := by
  induction frames with
  | nil => intro s; simp
  | cons f frames ih =>
    intro s
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih (sendFrameState address s f)
    simp only [List.foldl_cons]
    have one : (sendFrameState address s f).sent = s.sent ∧
        (sendFrameState address s f).sentPaths = s.sentPaths ∧
        (sendFrameState address s f).smallChallenges = s.smallChallenges ∧
        (sendFrameState address s f).controlAcked = s.controlAcked ∧
        (sendFrameState address s f).localIds = s.localIds ∧
        (sendFrameState address s f).localIssued = s.localIssued ∧
        (sendFrameState address s f).parameters = s.parameters ∧
        (sendFrameState address s f).config = s.config := by
      cases f <;> simp [sendFrameState]
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := one
    have tokens : (sendFrameState address s f).tokenQueue.length +
        (sendFrameState address s f).tokensInFlight.length ≤
        s.tokenQueue.length + s.tokensInFlight.length := by
      cases f <;> simp [sendFrameState]
      rename_i token
      split
      · rename_i present
        rw [List.length_erase_of_mem present]
        have : (s.tokensInFlight.insert token).length ≤ s.tokensInFlight.length + 1 := by
          by_cases inside : token ∈ s.tokensInFlight
          · rw [List.insert_of_mem inside]; omega
          · rw [List.insert_of_not_mem inside]; simp
        have : 0 < s.tokenQueue.length := List.length_pos_of_mem present
        omega
      · rename_i absent
        rw [List.erase_of_not_mem absent]
        exact Nat.le_refl _
    have keep : ∀ x ∈ s.challenges, x ∈ (sendFrameState address s f).challenges := by
      intro x mem
      cases f <;> simp [sendFrameState, mem]
    have count : (sendFrameState address s f).challenges.length + ChallengeFrames frames ≤
        s.challenges.length + ChallengeFrames (f :: frames) := by
      cases f <;> simp [sendFrameState, ChallengeFrames] <;> omega
    refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
      a7.trans b7, a8.trans b8, Nat.le_trans a9 tokens, fun x mem => a10 x (keep x mem), ?_⟩
    omega

/-- A packet with a PATH_CHALLENGE frame carries one. -/
private theorem challenge_of_frames {frames : List Frame} (h : ChallengeFrames frames ≠ 0) :
    ∃ data, Frame.pathChallenge data ∈ frames := by
  induction frames with
  | nil => simp [ChallengeFrames] at h
  | cons f fs ih =>
    cases f
    case pathChallenge d => exact ⟨d, by simp⟩
    all_goals
      obtain ⟨d, m⟩ := ih (by simpa [ChallengeFrames] using h)
      exact ⟨d, by simp [m]⟩

/-- What `recordSend` does to the fields of the send-side bound. -/
private theorem record_send_fields (s : Machine) (space : Space) (number bytes : Nat)
    (header : Header) (frames : List Frame) :
    let t := recordSend s space number bytes header frames
    let b := frames.foldl (sendFrameState header.address) s
    t.sentPaths = (header.destinationId, header.address) ::
        s.sentPaths.filter (fun e => usableCid s e.1 && e != (header.destinationId, header.address)) ∧
      t.challenges = b.challenges ∧ t.smallChallenges = b.smallChallenges ∧
      t.controlAcked = b.controlAcked ∧ t.tokenQueue = b.tokenQueue ∧
      t.tokensInFlight = b.tokensInFlight ∧ t.localIds = b.localIds ∧
      t.localIssued = b.localIssued ∧ t.parameters = b.parameters ∧ t.config = b.config ∧
      ∀ k, SentHeld t k → SentHeld s k ∨ (Tracked s frames = true ∧ k = (space, number)) := by
  intro t b
  have fields : t.sentPaths = (header.destinationId, header.address) ::
        s.sentPaths.filter (fun e => usableCid s e.1 && e != (header.destinationId, header.address)) ∧
      t.challenges = b.challenges ∧ t.smallChallenges = b.smallChallenges ∧
      t.controlAcked = b.controlAcked ∧ t.tokenQueue = b.tokenQueue ∧
      t.tokensInFlight = b.tokensInFlight ∧ t.localIds = b.localIds ∧
      t.localIssued = b.localIssued ∧ t.parameters = b.parameters ∧ t.config = b.config := by
    simp only [t, b, recordSend]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1,
    fields.2.2.2.2.2.1, fields.2.2.2.2.2.2.1, fields.2.2.2.2.2.2.2.1, fields.2.2.2.2.2.2.2.2.1,
    fields.2.2.2.2.2.2.2.2.2, ?_⟩
  intro k ⟨r, at_, rest⟩
  have inner : (if Tracked s frames = true then setAt s.sent space (setAt (s.sent space) number
      (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
      else s.sent) k.1 k.2 = some r := by
    simp only [t, recordSend] at at_
    split at at_
    · simp only [QuicConnSpec.discard, setAt] at at_
      split at at_
      · cases at_
      · exact at_
    · exact at_
  split at inner
  · rename_i live
    by_cases same : k = (space, number)
    · exact .inr ⟨live, same⟩
    · left
      refine ⟨r, ?_, rest⟩
      by_cases sp : k.1 = space
      · have : k.2 ≠ number := fun e => same (Prod.ext sp e)
        simpa [setAt, sp, this] using inner
      · simpa [setAt, sp] using inner
  · exact .inl ⟨r, inner, rest⟩

/-- Sending keeps the bound: an outstanding packet is added only with room,
a challenge only below `responseLimit`, and the connection IDs kept for paths
are usable ones. -/
private theorem send_send_bounded (h : SendBounded s) (peers : PeerBounded s)
    (valid : LocalValid s.config)
    (step : Step s (.send space number bytes header frames) out t) : SendBounded t := by
  cases step with
  | exhaust => exact h.view rfl
  | keysExhausted => exact h.view rfl
  | send sending keys reserve _ applicationReady fresh usable nonempty version negotiated framesValid
      encoded oldLevel headerOk path preferredId closingRate noAckLoop ackOnly ackPiggyback oneAck
      closeContents closeLevel pathUsable oneChallenge challengeRate challengeRoom room =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
      send_frames_send header.address frames s
    obtain ⟨paths, challenges, small, control, queue, flight, localIds, issued, parameters, config,
      sent⟩ := record_send_fields s space number bytes header frames
    have usableIds : ∀ cid, (∃ a, (cid, a) ∈ (recordSend s space number bytes header frames).sentPaths) →
        UsableDestination s cid := by
      intro cid ⟨a, mem⟩
      rw [paths] at mem
      rcases List.mem_cons.mp mem with e | mem
      · have : cid = header.destinationId := congrArg Prod.fst e
        rw [this]; exact headerOk.1
      · obtain ⟨_, both⟩ := List.mem_filter.mp mem
        simp only [Bool.and_eq_true] at both
        obtain ⟨seq, _, found⟩ := List.any_eq_true.mp both.1
        simp only [Bool.and_eq_true, beq_iff_eq] at found
        exact ⟨seq, found.1, found.2⟩
    have ids : AtMost (UsableDestination s) (s.config.activeIdLimit + 1) := by
      have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
      exact AtMost.image (PeerCid s) (peers.active.le (by omega))
        (fun cid ⟨seq, a, c⟩ => ⟨seq, a, c⟩)
    have two : 2 ≤ s.config.sentLimit := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have oneMost : ChallengeFrames frames ≤ 1 := oneChallenge
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [config, a8]
      by_cases tracked : Tracked s frames = true
      · have both := tracked
        simp only [Tracked, Bool.and_eq_true, decide_eq_true_eq] at both
        have more := AtMost.insert (x := (space, number)) (fun k held => by
          rcases sent k held with old | ⟨_, e⟩
          · exact .inl old
          · exact .inr e) (room both.1 both.2)
        exact AtMost.le (by split <;> omega) more
      · exact AtMost.mono (fun k held => by
          rcases sent k held with old | ⟨l, _⟩
          · exact old
          · exact absurd l tracked) h.held
    · rw [paths]
      refine List.nodup_cons.mpr ⟨fun mem => ?_, h.pathsNodup.filter _⟩
      obtain ⟨_, both⟩ := List.mem_filter.mp mem
      simp at both
    · rw [config, a8]
      exact AtMost.mono usableIds ids
    · rw [config, a8, challenges]
      by_cases none : ChallengeFrames frames = 0
      · have := h.challenges; omega
      · have := challengeRoom (challenge_of_frames none)
        omega
    · rw [small, a3]; exact h.smallNodup
    · intro d mem
      rw [small, a3] at mem
      obtain ⟨a, inside⟩ := h.smallKept d mem
      exact ⟨a, by rw [challenges]; exact a10 _ inside⟩
    · rw [control, a4]; exact h.control
    · rw [config, a8, queue, flight]; exact Nat.le_trans a9 h.tokens
    · rw [issued, a6]; exact h.issued
    · rw [localIds, a5, issued, a6]; exact h.localStored
    · rw [localIds, a5, parameters, a7]; exact h.localIds

/-- Processing one frame keeps the send-side bound: a retirement forgets its
local ID, a validated path forgets its challenges, and confirmation clears the
Handshake space's sent records. -/
private theorem frame_send {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (step : FrameStep s p f out t) (h : SendBounded s) : SendBounded t := by
  cases step with
  | ackConfirms => apply SendBounded.discarded; exact h.view rfl
  | handshakeDone => apply SendBounded.discarded; exact h.view rfl
  | pathValidated => exact h.filter _ rfl (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | retireConnectionId nonzero issued =>
    refine h.of rfl (.refl _) (fun k held => held) (Nat.le_refl _) h.smallNodup h.smallKept h.control
      (Nat.le_refl _) (fun n stored => ?_) rfl rfl
    rename_i seq
    simp only at stored
    split at stored
    · exact stored
    · simp only [setAt] at stored
      split at stored
      · simp at stored
      · exact stored
  | _ => exact h.view rfl

private theorem frames_send {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (step : Frames s p frames (.ok out t)) (h : SendBounded s) : SendBounded t :=
  frames_preserve (fun s t => SendBounded s → SendBounded t) (fun _ h => h)
    (fun _ _ _ ab bc h => bc (ab h)) (fun step h => frame_send step h) step h

private theorem apply_generation_send (s : Machine) (p : Packet) :
    SView (applyGeneration s p) = SView s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- Acknowledging a packet's frames keeps the send-side bound. -/
private theorem acknowledge_send (space : Space) (frames : List Frame) :
    ∀ s : Machine, SendBounded s → SendBounded (acknowledge s space frames) := by
  induction frames with
  | nil => exact fun _ h => h
  | cons f frames ih =>
    intro s h
    apply ih
    cases f
    case handshakeDone =>
      refine h.of rfl (.refl _) (fun k held => held) (Nat.le_refl _) h.smallNodup h.smallKept ?_
        (Nat.le_refl _) (fun _ stored => stored) rfl rfl
      right
      rcases h.control with e | e <;> simp [acknowledgeFrame, e, List.insert]
    case newToken token =>
      refine h.of rfl (.refl _) (fun k held => held) (Nat.le_refl _) h.smallNodup h.smallKept h.control
        ?_ (fun _ stored => stored) rfl rfl
      have := List.length_filter_le (fun x => x != token) s.tokenQueue
      have := List.length_filter_le (fun x => x != token) s.tokensInFlight
      simp only [acknowledgeFrame]
      omega
    all_goals exact h.view rfl

/-- Requeueing a lost packet's frames keeps the send-side bound: a lost
NEW_TOKEN token moves from the unacknowledged list back to the queue. -/
private theorem lose_send (s : Machine) (record : Sent) (h : SendBounded s) :
    SendBounded (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact h
  | cons f frames ih =>
    apply ih
    cases f
    case newToken token =>
      refine h.of rfl (.refl _) (fun k held => held) (Nat.le_refl _) h.smallNodup h.smallKept h.control
        ?_ (fun _ stored => stored) rfl rfl
      simp only [loseFrame]
      split
      · rename_i inside
        rw [List.length_append, List.length_erase_of_mem inside]
        have : 0 < s.tokensInFlight.length := List.length_pos_of_mem inside
        simp
        omega
      · rename_i outside
        rw [List.erase_of_not_mem outside]
        exact Nat.le_refl _
    all_goals exact h.view rfl

/-- Marking a sent record acknowledged or lost frees it. -/
private theorem held_marked {s t : Machine} {space : Space} {number : Nat} {r' : Sent}
    (sent : t.sent = setAt s.sent space (setAt (s.sent space) number (some r')))
    (marked : r'.acknowledged = true ∨ r'.lost = true) : ∀ k, SentHeld t k → SentHeld s k := by
  intro k ⟨r, at_, ack, lost⟩
  rw [sent] at at_
  simp only [setAt] at at_
  split at at_
  · rename_i sp
    unfold setAt at at_
    split at at_
    · cases at_
      rcases marked with m | m
      · rw [m] at ack; cases ack
      · rw [m] at lost; cases lost
    · exact ⟨r, by rw [sp]; exact at_, ack, lost⟩
  · exact ⟨r, at_, ack, lost⟩

private theorem credit_send {s t : Machine} (p : Packet) (h : SendBounded t) :
    SendBounded (creditNew s p t) := h.view rfl

private theorem observe_send {s : Machine} (p : Packet) (m : Bool) (h : SendBounded s) :
    SendBounded (observePath s p m) := h.view rfl

/-- A stored local connection ID is an active one. -/
private theorem stored_active (h : SendBounded s) (stored : (s.localIds n).isSome = true) :
    ActiveLocal s n = true := by
  have bounds := h.localStored n stored
  have ne : n ≠ 0 := by omega
  simp [ActiveLocal, LocalCid, Machine.localRetired, ne]
  cases e : s.localIds n
  · simp [e] at stored
  · simp

/-- An active local connection ID has an issued sequence number. -/
private theorem active_issued (h : SendBounded s) (active : ActiveLocal s n = true) :
    n < s.localIssued := by
  by_cases zero : n = 0
  · have := h.issued; omega
  · simp only [ActiveLocal, LocalCid, zero, ite_false, Bool.and_eq_true, Option.isSome_map] at active
    exact (h.localStored n active.1).2

/-- Every step keeps the send-side bound. -/
theorem step_send_bounded {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (h : SendBounded s) (peers : PeerBounded s)
    (valid : LocalValid s.config) : SendBounded t := by
  by_cases isSend : ∃ sp n b hd fs, event = .send sp n b hd fs
  · obtain ⟨sp, n, b, hd, fs, rfl⟩ := isSend
    exact send_send_bounded h peers valid step
  cases step
  case send => exact absurd ⟨_, _, _, _, _, rfl⟩ isSend
  case exhaust => exact absurd ⟨_, _, _, _, _, rfl⟩ isSend
  case keysExhausted => exact absurd ⟨_, _, _, _, _, rfl⟩ isSend
  case receive =>
    have target := frames_send (by assumption) (h.view (apply_generation_send s _))
    apply credit_send
    apply observe_send
    split
    · apply SendBounded.discarded; exact target.view rfl
    · exact target.view rfl
  case acked =>
    apply acknowledge_send
    exact h.of rfl (.refl _) (held_marked rfl (.inl rfl)) (Nat.le_refl _) h.smallNodup
      h.smallKept h.control (Nat.le_refl _) (fun _ stored => stored) rfl rfl
  case lost =>
    apply lose_send
    exact h.of rfl (.refl _) (held_marked rfl (.inr rfl)) (Nat.le_refl _) h.smallNodup
      h.smallKept h.control (Nat.le_refl _) (fun _ stored => stored) rfl rfl
  case retry =>
    refine h.of rfl (.refl _) (fun k held => ?_) (Nat.le_refl _) h.smallNodup h.smallKept h.control
      (Nat.le_refl _) (fun _ stored => stored) rfl rfl
    obtain ⟨r, at_, rest⟩ := held
    refine ⟨r, ?_, rest⟩
    by_cases sp : k.1 = .initial
    · simp [setAt, sp] at at_
    · simpa [setAt, sp] using at_
  case flush =>
    obtain ⟨nodup, mem⟩ := add_small_facts s.challenges
      (s.datagram.map (·.challenges)).flatten s.smallChallenges h.smallNodup
    refine h.of rfl (.refl _) (fun k held => held) (Nat.le_refl _) ?_ ?_ h.control
      (Nat.le_refl _) (fun _ stored => stored) rfl rfl
    · simp only
      split
      · exact nodup
      · exact h.smallNodup
    · intro d inside
      simp only at inside ⊢
      split at inside
      · rcases mem d inside with old | new
        · exact h.smallKept d old
        · exact new
      · exact h.smallKept d inside
  case clock => exact h.filter _ rfl (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case abandon => exact h.filter _ rfl (.refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case forgetAddress => exact h.filter _ rfl List.filter_sublist rfl rfl rfl rfl rfl rfl rfl rfl rfl
  case completeServer => apply SendBounded.discarded; exact h.view rfl
  case newToken room =>
    refine ⟨h.held, h.pathsNodup, h.pathIds, h.challenges, h.smallNodup, h.smallKept, h.control,
      ?_, h.issued, h.localStored, h.localIds⟩
    simp only [List.length_append, List.length_singleton]
    omega
  case parameters p live once values versions ids =>
    refine ⟨h.held, h.pathsNodup, h.pathIds, h.challenges, h.smallNodup, h.smallKept, h.control,
      h.tokens, h.issued, h.localStored, ?_⟩
    have none := h.localIds
    rw [once] at none
    exact none.le (Nat.zero_le _)
  case issue =>
    rename_i p _ _ _ _ _ _ parameters _ _ _ _ limit
    have count : AtMost (fun n => ActiveLocal s n = true) (ActiveLocalCount s) :=
      AtMost.of_range (fun n active => active_issued h active) (Nat.le_refl _)
    have room : AtMost (fun n => (s.localIds n).isSome = true) (ActiveLocalCount s) :=
      count.mono (fun n stored => stored_active h stored)
    refine ⟨h.held, h.pathsNodup, h.pathIds, h.challenges, h.smallNodup, h.smallKept, h.control,
      h.tokens, by simp, ?_, ?_⟩
    · intro n stored
      simp only [setAt] at stored ⊢
      split at stored
      · rename_i e; have := h.issued; omega
      · have := h.localStored n stored; omega
    · show AtMost _ ((s.parameters.map (·.activeIdLimit)).getD 0)
      rw [parameters]
      show AtMost _ (Parameters.activeIdLimit _)
      refine AtMost.le limit (AtMost.insert (x := s.localIssued) (fun n stored => ?_) room)
      simp only [setAt] at stored
      split at stored
      · exact .inr ‹_›
      · exact .inl stored
  all_goals exact h.view rfl

/-- The send-side bound holds at the start. -/
theorem initial_send (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    SendBounded (initial role aead config localId original peer token address validatedToken) := by
  refine ⟨AtMost.le (Nat.zero_le _) (AtMost.none (fun k held => ?_)), by simp [initial],
    AtMost.le (Nat.zero_le _) (AtMost.none (fun c ⟨_, mem⟩ => by simp [initial] at mem)),
    by simp [initial], by simp [initial], by simp [initial], by simp [initial],
    by simp [initial], by simp [initial], by simp [initial],
    AtMost.le (Nat.zero_le _) (AtMost.none (fun n stored => by simp [initial] at stored))⟩
  obtain ⟨r, at_, _⟩ := held
  simp [initial] at at_

#print axioms step_send_bounded

/-! ## The whole bound -/

/-- Spec done check 1: the peer-driven storage of a connection, each part within
a limit of its configuration.

* `receive` (`RecvBounded`): tracked packet numbers, CRYPTO bytes held for TLS,
  first-flight packets, packets awaiting the stream engine and queued
  PATH_RESPONSE data.
* `addresses`: the peer addresses the connection holds any state for (`Known`):
  every per-address count, flag, timer and path value, the PATH_CHALLENGE data
  sent to it, the connection IDs used with it and the datagram and cached close
  addressed to it. At most `pathLimit`.
* `paths`: the connection IDs that arrived from each address, one per address.
* `peers` (`PeerBounded`): the peer's connection IDs and their retirements
  (`peerIds`, `retireQueue`, `retireInFlight`).
* `send` (`SendBounded`): the send-side state the peer drives, since it makes
  the connection send ACK, PATH_RESPONSE, PATH_CHALLENGE on an address change
  and NEW_CONNECTION_ID on each retirement: outstanding sent packets (at most
  `sentLimit`), the connection ID and address pairs used to send, the
  PATH_CHALLENGE data remembered and its small-datagram marks, acknowledged
  control frames, NEW_TOKEN tokens and the local connection IDs.

`sent` and `peerAcked` also keep the records of acknowledged and lost packets,
like `received`, as a history: an implementation forgets them, and only the
outstanding ones (`SentHeld`) are bounded. The rest is scalars, per-space
values, or storage only trusted inputs grow: TLS's handshake bytes
(`sendData`), the application's stream frames (`streamQueue`), TLS's transport
parameters and the configuration. -/
structure Bounded (s : Machine) : Prop where
  receive : RecvBounded s
  addresses : AtMost (Known s) s.config.pathLimit
  paths : (s.receivedPaths.map Prod.snd).Nodup
  peers : PeerBounded s
  send : SendBounded s
/-- At most `n` after a step whose one possible new member came with room. -/
theorem AtMost.extend [DecidableEq α] {P Q : α → Prop} {n : Nat} {x : α}
    (within : ∀ a, Q a → P a ∨ (a = x ∧ (P x ∨ AtMost P (n - 1)))) (h : AtMost P n)
    (positive : 1 ≤ n) : AtMost Q n := by
  by_cases room : P x ∨ AtMost P (n - 1)
  · refine AtMost.add_one (x := x) (fun a q => ?_) room h positive
    rcases within a q with p | ⟨e, _⟩
    · exact .inl p
    · exact .inr e
  · refine AtMost.mono (fun a q => ?_) h
    rcases within a q with p | ⟨_, r⟩
    · exact p
    · exact absurd r room

theorem step_bounded {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (bounded : Bounded s) : Bounded t := by
  have config := step_config step
  have positive : 1 ≤ s.config.pathLimit := bounded.receive.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨step_recv_bounded step bounded.receive, ?_, step_paths step bounded.paths,
    step_peer step bounded.peers,
    step_send_bounded step bounded.send bounded.peers bounded.receive.valid⟩
  have within := step_known step
  rw [config]
  by_cases preferred : ∃ a, event = .preferred a
  · obtain ⟨a, rfl⟩ := preferred
    have room : Known s a ∨ AtMost (Known s) (s.config.pathLimit - 1) := by
      cases step
      assumption
    refine AtMost.extend (x := a) (fun b known => ?_) bounded.addresses positive
    rcases within b known with old | ⟨_, e, _⟩ | ⟨_, e, _⟩ | e
    · exact .inl old
    · cases e
    · cases e
    · cases e; exact .inr ⟨rfl, room⟩
  by_cases packet : ∃ p, event = .packet p
  · obtain ⟨p, rfl⟩ := packet
    refine AtMost.extend (x := p.source) (fun b known => ?_) bounded.addresses positive
    rcases within b known with old | ⟨p', e, source, _, fits⟩ | ⟨_, e, _⟩ | e
    · exact .inl old
    · cases e
      exact .inr ⟨source, source ▸ fits⟩
    · cases e
    · cases e
  by_cases datagram : ∃ bytes a, event = .datagram bytes a
  · obtain ⟨bytes, a, rfl⟩ := datagram
    refine AtMost.extend (x := a) (fun b known => ?_) bounded.addresses positive
    rcases within b known with old | ⟨_, e, _⟩ | ⟨_, e, _, fits⟩ | e
    · exact .inl old
    · cases e
    · cases e
      exact .inr ⟨rfl, .inr fits⟩
    · cases e
  · refine AtMost.mono (fun b known => ?_) bounded.addresses
    rcases within b known with old | ⟨p, e, _⟩ | ⟨bytes, e, _⟩ | e
    · exact old
    · exact absurd ⟨p, e⟩ packet
    · exact absurd ⟨bytes, b, e⟩ datagram
    · exact absurd ⟨b, e⟩ preferred

/-- Spec done check 1: every reachable state keeps its peer-driven storage
within the limits of its configuration, whatever the peer and the network send. -/
theorem reachable_bounded {s : Machine} (reachable : Reachable s) : Bounded s := by
  induction reachable with
  | start valid choice _fits =>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, valid⟩, ?_, ?_, initial_peer valid,
      initial_send _ _ _ _ _ _ _ _ _⟩
    · intro sp; simp [Expected, initial]
    · intro sp n h; simp [initial] at h
    · intro sp
      exact ⟨AtMost.le (Nat.zero_le _) (AtMost.none (fun i h => h.2.1 rfl)),
        AtMost.le (Nat.zero_le _) (AtMost.none (fun i h => h.2.2 i h.1 (by omega) rfl))⟩
    · simp [initial]
    · simp [initial]
    · simp [initial]
    · rename_i role aead config localId original peer token address validatedToken
      have single : AtMost (fun a : Address => a = address) 1 := by
        intro items distinct members
        match items, distinct, members with
        | [], _, _ => simp
        | [_], _, _ => simp
        | x :: y :: _, distinct, members =>
          have hx := members x (by simp)
          have hy := members y (by simp)
          exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1
      have positive : 1 ≤ config.pathLimit := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      refine AtMost.le (by simp [initial]; omega) (AtMost.mono (fun a h => ?_) single)
      simp only [Known, initial] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      all_goals first
        | exact h
        | (simp at h; exact h.2)
        | simp at h
    · simp [initial]
  | step _ step ih => exact step_bounded step ih

#print axioms step_bounded
#print axioms reachable_bounded

/-- RFC 9002 section 2: in every reachable state the connection tracks at most
`sentLimit` outstanding sent packets. -/
theorem reachable_sent_held (r : Reachable s) : AtMost (SentHeld s) s.config.sentLimit :=
  (reachable_bounded r).send.held

/-- RFC 9000 section 9.5: in every reachable state the connection keeps at most
`(active_connection_id_limit + 1) * pathLimit` connection ID and address pairs
it sent with. -/
theorem reachable_sent_paths (r : Reachable s) :
    s.sentPaths.length ≤ (s.config.activeIdLimit + 1) * s.config.pathLimit := by
  have b := reachable_bounded r
  exact pairs_le b.send.pathsNodup b.send.pathIds
    (AtMost.mono (fun a ⟨cid, mem⟩ => known_sent_path mem) b.addresses)

/-- RFC 9000 section 8.2.1: in every reachable state the connection remembers at
most `responseLimit` PATH_CHALLENGE data, and at most that many small-datagram
marks. -/
theorem reachable_challenges (r : Reachable s) :
    s.challenges.length ≤ s.config.responseLimit ∧
      s.smallChallenges.length ≤ s.config.responseLimit := by
  have b := (reachable_bounded r).send
  refine ⟨b.challenges, Nat.le_trans ?_ b.challenges⟩
  have sub : s.smallChallenges ⊆ s.challenges.map Prod.snd := fun d mem => by
    obtain ⟨a, inside⟩ := b.smallKept d mem
    exact List.mem_map.mpr ⟨(a, d), inside, rfl⟩
  simpa using List.Nodup.length_le_of_subset b.smallNodup sub

/-- RFC 9000 section 13.3: in every reachable state at most one acknowledged
control frame is recorded, HANDSHAKE_DONE's. -/
theorem reachable_control_acked (r : Reachable s) : s.controlAcked.length ≤ 1 := by
  rcases (reachable_bounded r).send.control with e | e <;> simp [e]

/-- RFC 9000 sections 8.1.3 and 13.3: in every reachable state at most
`pathLimit` NEW_TOKEN tokens are queued or unacknowledged. -/
theorem reachable_tokens (r : Reachable s) :
    s.tokenQueue.length + s.tokensInFlight.length ≤ s.config.pathLimit :=
  (reachable_bounded r).send.tokens

/-- RFC 9000 sections 5.1.1 and 19.16: in every reachable state the connection
stores at most the peer's active_connection_id_limit local connection IDs
besides the handshake one, and none before the peer's transport parameters.
`Step.issue` comes from the endpoint, which caps it again by its own
`localIdLimit`. -/
theorem reachable_local_ids (r : Reachable s) :
    AtMost (fun n => (s.localIds n).isSome = true) ((s.parameters.map (·.activeIdLimit)).getD 0) :=
  (reachable_bounded r).send.localIds

#print axioms reachable_sent_held
#print axioms reachable_sent_paths
#print axioms reachable_challenges
#print axioms reachable_control_acked
#print axioms reachable_tokens
#print axioms reachable_local_ids

/-- RFC 9000 sections 5.1.1 and 5.1.2: in every reachable state the
connection keeps at most `3 * active_connection_id_limit + 1` peer connection
IDs, counting stored ones, queued retirements and retirements not yet
acknowledged: at most the limit active, twice the limit retiring, and the
preferred address's. Retired IDs are forgotten, so a peer that keeps issuing
and retiring IDs does not grow the state. -/
theorem reachable_peer_ids (r : Reachable s) :
    AtMost (StoredPeer s) (3 * s.config.activeIdLimit + 1) := by
  have h := (reachable_bounded r).peers
  have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
  refine AtMost.mono (fun n stored => ?_) (h.held.le (by omega))
  rcases stored with stored | queue | flight
  · exact .inl (h.stored_active stored)
  · exact .inr (.inl queue)
  · exact .inr (.inr flight)

/-- Spec done check 5 for the retirement loop: one NEW_CONNECTION_ID frame
changes the stored ID or the retirement queue of at most
`active_connection_id_limit + 2` sequence numbers: the IDs active before it
(at most the limit and the preferred address's) and its own. -/
theorem new_connection_id_work (r : Reachable s)
    (h : FrameStep s p (.newConnectionId seq rpt cid token) out t) :
    AtMost (fun n => t.peerIds n ≠ s.peerIds n ∨ t.retireQueue n ≠ s.retireQueue n)
      (s.config.activeIdLimit + 2) := by
  have b := (reachable_bounded r).peers
  have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
  cases h with
  | stream kind => cases kind
  | newConnectionId =>
    refine AtMost.le (by omega) (AtMost.insert (x := seq) (fun n changed => ?_) b.active)
    simp only [addPeerId] at changed
    rcases changed with ids | queue
    · split at ids
      · rename_i below
        cases stored : s.peerIds n with
        | none => rw [stored] at ids; exact absurd rfl ids
        | some _ => exact .inl (b.stored_active (by simp [stored]))
      · split at ids
        · rename_i fresh
          simp only [Bool.and_eq_true, beq_iff_eq] at fresh
          exact .inr fresh.2
        · exact absurd rfl ids
    · cases old : s.retireQueue n
      · rw [old] at queue
        have added : (false || (decide (n < max s.retirePriorTo rpt) && (s.peerIds n).isSome) ||
            (n == 0 && decide (s.retirePriorTo = 0) && decide (0 < max s.retirePriorTo rpt)) ||
            (n == seq && decide (seq < max s.retirePriorTo rpt) && !s.retireInFlight seq)) = true := by
          revert queue
          cases (false || (decide (n < max s.retirePriorTo rpt) && (s.peerIds n).isSome) ||
            (n == 0 && decide (s.retirePriorTo = 0) && decide (0 < max s.retirePriorTo rpt)) ||
            (n == seq && decide (seq < max s.retirePriorTo rpt) && !s.retireInFlight seq))
          · simp
          · simp
        simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_true'] at added
        rcases added with ((⟨_, stored⟩ | ⟨⟨zero, prior⟩, _⟩) | ⟨⟨same, _⟩, _⟩)
        · exact .inl (b.stored_active stored)
        · refine .inl ?_
          rw [active_eq]
          simp [zero, prior]
        · exact .inr same
      · rw [old] at queue
        simp at queue

#print axioms reachable_peer_ids
#print axioms new_connection_id_work

/-! ## Forgetting an address (RFC 9000 sections 8, 8.1, 8.2, 9.5 and 14.2.1) -/

/-- After `forgetAddress`, the connection holds no state for the address. -/
theorem forget_unknown (h : Step s (.forgetAddress a) out t) : ¬ Known t a := by
  cases h with
  | forgetAddress live evictable =>
    intro k
    apply evictable.2.1
    rcases k with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    all_goals simp [forgetAddress] at h

/-- Forgetting an address makes room for another: a reachable connection then
holds state for at most `pathLimit - 1` addresses. -/
theorem forget_room (r : Reachable s) (h : Step s (.forgetAddress a) out t) :
    AtMost (Known t) (t.config.pathLimit - 1) := by
  have bounded := reachable_bounded r
  have within := step_known h
  have gone := forget_unknown h
  have config := step_config h
  rw [config]
  cases h with
  | forgetAddress live evictable =>
    refine AtMost.remove bounded.addresses evictable.1 (fun b k => ⟨?_, fun e => gone (e ▸ k)⟩)
    rcases within b k with old | new
    · exact old
    · simp at new

/-- The amplification counts of every unvalidated address are within the
limit (RFC 9000 section 8.1). -/
def AmpOk (s : Machine) : Prop :=
  ∀ a, s.validated a = false → s.sentBytes a ≤ 3 * s.receivedBytes a

/-- A transition that sends nothing, receives no less and validates no less. -/
private def AmpMono (s t : Machine) : Prop :=
  ∀ a, t.sentBytes a ≤ s.sentBytes a ∧ s.receivedBytes a ≤ t.receivedBytes a ∧
    (t.validated a = false → s.validated a = false)

private def AmpView (s : Machine) := (s.sentBytes, s.receivedBytes, s.validated)

private theorem amp_view {s t : Machine} (same : AmpView t = AmpView s) : AmpMono s t := by
  simp only [AmpView, Prod.mk.injEq] at same
  obtain ⟨sent, received, validated⟩ := same
  intro a
  rw [sent, received, validated]
  exact ⟨Nat.le_refl _, Nat.le_refl _, id⟩

private theorem amp_trans {s u t : Machine} (first : AmpMono s u) (second : AmpMono u t) :
    AmpMono s t := by
  intro a
  obtain ⟨s1, r1, v1⟩ := first a
  obtain ⟨s2, r2, v2⟩ := second a
  exact ⟨Nat.le_trans s2 s1, Nat.le_trans r1 r2, fun v => v1 (v2 v)⟩

private theorem amp_ok {s t : Machine} (h : AmpOk s) (mono : AmpMono s t) : AmpOk t := by
  intro a v
  obtain ⟨sent, received, validated⟩ := mono a
  have := h a (validated v)
  omega

private theorem amp_validates {s t : Machine} {x : Address} (sent : t.sentBytes = s.sentBytes)
    (received : t.receivedBytes = s.receivedBytes) (validated : t.validated = setAt s.validated x true) :
    AmpMono s t := by
  intro a
  rw [sent, received, validated]
  refine ⟨Nat.le_refl _, Nat.le_refl _, fun v => ?_⟩
  simp only [setAt] at v
  split at v
  · cases v
  · exact v

private theorem frame_amp {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : AmpMono s t := by
  cases h
  case pathValidated => exact amp_validates rfl rfl rfl
  all_goals exact amp_view rfl

private theorem frames_amp {s t : Machine} {p : Packet} {frames : List Frame} {out : List Effect}
    (h : Frames s p frames (.ok out t)) : AmpMono s t :=
  frames_preserve AmpMono (fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _, id⟩)
    (fun _ _ _ ab bc => amp_trans ab bc) frame_amp h

private theorem apply_generation_amp (s : Machine) (p : Packet) :
    AmpView (applyGeneration s p) = AmpView s := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

private theorem record_receive_amp (s : Machine) (p : Packet) (v : Bool) :
    AmpMono s (recordReceive s p v) := by
  cases v
  · exact amp_view rfl
  · exact amp_validates rfl rfl rfl

private theorem credit_amp (s : Machine) (p : Packet) (t : Machine) : AmpMono t (creditNew s p t) := by
  intro a
  refine ⟨Nat.le_refl _, ?_, id⟩
  show t.receivedBytes a ≤ creditBytes s p t a
  unfold creditBytes
  split
  · exact Nat.le_refl _
  · simp only [setAt]
    split
    · rename_i e
      subst e
      omega
    · exact Nat.le_refl _

private theorem amp_credit {s t : Machine} {x : Address} {k : Nat}
    (sent : t.sentBytes = s.sentBytes) (validated : t.validated = s.validated)
    (received : t.receivedBytes = setAt s.receivedBytes x (s.receivedBytes x + k)) :
    AmpMono s t := by
  intro a
  rw [sent, validated, received]
  refine ⟨Nat.le_refl _, ?_, id⟩
  simp only [setAt]
  split
  · rename_i e
    subst e
    omega
  · exact Nat.le_refl _

private theorem send_frames_amp (address : Address) (s : Machine) (frames : List Frame) :
    AmpView (frames.foldl (sendFrameState address) s) = AmpView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    refine (ih _).trans ?_
    cases f <;> rfl

private theorem acknowledge_amp (s : Machine) (space : Space) (frames : List Frame) :
    AmpView (acknowledge s space frames) = AmpView s := by
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    refine (ih _).trans ?_
    cases f <;> rfl

private theorem lose_amp (s : Machine) (record : Sent) : AmpView (lose s record) = AmpView s := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons f frames ih =>
    refine (ih _).trans ?_
    cases f <;> rfl

private theorem record_send_amp (h : AmpOk s) (permit : SendPermit s header.address bytes frames) :
    AmpOk (recordSend s space number bytes header frames) := by
  have base := send_frames_amp header.address s frames
  simp only [AmpView, Prod.mk.injEq] at base
  have fields : (recordSend s space number bytes header frames).sentBytes =
        setAt s.sentBytes header.address (s.sentBytes header.address + bytes) ∧
      (recordSend s space number bytes header frames).receivedBytes = s.receivedBytes ∧
      (recordSend s space number bytes header frames).validated = s.validated := by
    simp only [recordSend]
    split
    all_goals exact ⟨rfl, base.2.1, base.2.2⟩
  obtain ⟨sent, received, validated⟩ := fields
  intro a v
  rw [validated] at v
  rw [sent, received]
  simp only [setAt]
  split
  · rename_i e
    subst e
    have := permit.1 v
    omega
  · exact h a v

/-- Every step keeps the amplification counts of unvalidated addresses within
the limit. -/
theorem step_amp {s t : Machine} {event : Event} {out : List Effect}
    (step : Step s event out t) (h : AmpOk s) : AmpOk t := by
  cases step
  case receive =>
    rename_i p _ target v m _ _ _ _ _ _ _ _ _ _ _ _ _ frames _ _
    have middle := amp_trans (amp_view (apply_generation_amp s p)) (frames_amp frames)
    refine amp_ok h (amp_trans ?_ (credit_amp s p _))
    show AmpMono s (observePath (if s.role = .server ∧ p.space = .handshake
      then discard (recordReceive target p v) .initial else recordReceive target p v) p m)
    split
    all_goals exact amp_trans (amp_trans middle (record_receive_amp target p v)) (amp_view rfl)
  case send => exact record_send_amp h (by assumption)
  case replayClose =>
    rename_i bytes address _ _ _ _ amplification
    intro a v
    show setAt s.sentBytes address (s.sentBytes address + bytes) a ≤ 3 * s.receivedBytes a
    simp only [setAt]
    split
    · rename_i e
      subst e
      have := amplification v
      omega
    · exact h a v
  case forgetAddress =>
    rename_i address _ _
    intro a v
    show setAt s.sentBytes address 0 a ≤ 3 * setAt s.receivedBytes address 0 a
    simp only [setAt]
    split
    · omega
    · exact h a (by simpa [forgetAddress, setAt, *] using v)
  case datagram => exact amp_ok h (amp_credit rfl rfl rfl)
  case datagramNew => exact amp_ok h (amp_credit rfl rfl rfl)
  case completeServer => exact amp_ok h (amp_validates rfl rfl rfl)
  case preferred => exact amp_ok h (amp_validates rfl rfl rfl)
  case acked => exact amp_ok h (amp_view (acknowledge_amp _ _ _))
  case lost => exact amp_ok h (amp_view (lose_amp _ _))
  all_goals exact amp_ok h (amp_view rfl)

theorem reachable_amp_ok (r : Reachable s) : AmpOk s := by
  induction r with
  | start => intro a _; simp [initial]
  | step _ step ih => exact step_amp step ih

/-- RFC 9000 section 8.1: "Prior to validating the client address, servers MUST
NOT send more than three times as many bytes as the number of bytes they have
received." In every reachable state, every address not validated has been
sent at most three times what it sent, across forgetting: a forgotten address
restarts both counts at zero (`forgetAddress`). -/
theorem reachable_amplification (r : Reachable s) (a : Address) (unvalidated : s.validated a = false) :
    s.sentBytes a ≤ 3 * s.receivedBytes a :=
  reachable_amp_ok r a unvalidated

#print axioms forget_unknown
#print axioms forget_room
#print axioms step_amp
#print axioms reachable_amplification

/-! ## The CRYPTO minimum (RFC 9000 section 7.5) -/

/-- In every reachable state each level holds at most twice the configured
buffer in CRYPTO bytes: the in-order ones and the out-of-order ones. -/
theorem reachable_crypto_total (r : Reachable s) (sp : Space) :
    AtMost (CryptoHeld (s.crypto sp)) (2 * s.config.cryptoBuffer) := by
  have room := (reachable_bounded r).receive.crypto sp
  rw [Nat.two_mul]
  exact AtMost.mono (fun i h => held_split.mp h) (AtMost.or room.2 room.1)

/-- With finitely many in-order bytes, the gap-free run from the delivery
cursor ends: some frontier is followed by a missing byte. -/
theorem frontier_ends {c : Crypto} {limit : Nat} (pending : AtMost (CryptoPending c) limit) :
    ∃ k, Frontier c k ∧ c.bytes k = none := by
  apply Classical.byContradiction
  intro never
  have extend : ∀ m, Frontier c (c.delivered + m) := by
    intro m
    induction m with
    | zero => exact ⟨by omega, fun _ lo hi => absurd hi (by omega)⟩
    | succ m ih =>
        have present : c.bytes (c.delivered + m) ≠ none := fun missing => never ⟨_, ih, missing⟩
        refine ⟨by omega, fun i lo hi => ?_⟩
        by_cases last : i = c.delivered + m
        · rw [last]; exact present
        · exact ih.2 i lo (by omega)
  have bound := pending (List.range' c.delivered (limit + 1)) List.nodup_range'
    (fun i mem => by
      obtain ⟨lo, hi⟩ := List.mem_range'_1.mp mem
      have := extend (i - c.delivered + 1)
      rw [show c.delivered + (i - c.delivered + 1) = i + 1 by omega] at this
      exact ⟨lo, this⟩)
  simp at bound
  omega

/-- RFC 9000 section 7.5: "Implementations MUST support buffering at least
4096 bytes of data received in out-of-order CRYPTO frames." In a reachable
state that keeps CRYPTO data, a CRYPTO frame that leaves at most 4096
out-of-order bytes, and no more in-order bytes than the buffer, is accepted,
and it is never a CRYPTO_BUFFER_EXCEEDED error. -/
theorem crypto_minimum (r : Reachable s) (keep : s.cryptoDiscarding = false)
    (insert : Insert (s.crypto p.space) offset data target)
    (ahead : AtMost (CryptoAhead target) 4096)
    (pending : AtMost (CryptoPending target) s.config.cryptoBuffer)
    (level : p.space.rank < s.tlsReadLevel.rank → offset + data.length ≤ s.receiveHigh p.space) :
    (∃ out t, FrameStep s p (.crypto offset data) out t) ∧
    ¬ FrameFail s p (.crypto offset data) .cryptoBuffer := by
  have minimum : 4096 ≤ s.config.cryptoBuffer :=
    (reachable_bounded r).receive.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have room : CryptoRoom s.config.cryptoBuffer target := ⟨ahead.le minimum, pending⟩
  refine ⟨⟨_, _, .crypto keep insert room level⟩, fun fail => ?_⟩
  cases fail with
  | crypto beyond _ =>
      rcases beyond with beyond | full
      · obtain ⟨k, front, missing⟩ := frontier_ends pending
        obtain ⟨buffered, distinct, over, held⟩ := beyond target k insert front
        have within := ahead buffered distinct (fun i mem => by
          obtain ⟨above, present⟩ := held i mem
          refine ⟨by have := front.1; omega, present, fun next => ?_⟩
          have : i ≠ k := fun same => present (same ▸ missing)
          exact absurd (next.2 k (by have := front.1; omega) (by omega)) (by rw [missing]; simp))
        omega
      · exact full target insert room
  | cryptoLimit large => have := insert.1; omega

/-- The case RFC 9000 section 7.5 rules on: at a level TLS reads, with 100
in-order bytes TLS has not taken yet and a frame bringing 4096 bytes after a
gap, the connection holds 4196 bytes, but only 4096 are out of order. With
the minimum buffer the frame is accepted, and it is no CRYPTO_BUFFER_EXCEEDED
error, even during the handshake. Before the split the spec counted all 4196
against a 4096-byte buffer, and during the handshake only that error applied.
`QuicTlsFitReceive.crypto_counterexample_reached` meets every premise on a
reachable server state. -/
theorem crypto_counterexample (r : Reachable s) (keep : s.cryptoDiscarding = false)
    (limit : s.config.cryptoBuffer = 4096) (space : p.space = sp)
    (start : (s.crypto sp).delivered = 0)
    (inOrder : ∀ i, (s.crypto sp).bytes i = if i < 100 then some 0 else none)
    (level : ¬ sp.rank < s.tlsReadLevel.rank) (data : List UInt8) (size : data.length = 4096) :
    (∃ out t, FrameStep s p (.crypto 200 data) out t) ∧
    ¬ FrameFail s p (.crypto 200 data) .cryptoBuffer := by
  let target : Crypto :=
    ⟨fun i => if i < 100 then some 0 else if 200 ≤ i then data[i - 200]? else none, 0⟩
  have insert : Insert (s.crypto p.space) 200 data target := by
    rw [space]
    refine ⟨by omega, by simp [target, start], fun i => ?_⟩
    rw [inOrder i]
    by_cases low : i < 100
    · simp [target, low]
    · simp only [target, low, ite_false]
  have frontier : ∀ i, Frontier target (i + 1) → i < 100 := by
    intro i front
    apply Classical.byContradiction
    intro ge
    exact front.2 100 (by simp [target]) (by omega) (by simp [target])
  have ahead : AtMost (CryptoAhead target) 4096 := by
    intro items distinct members
    have sub : items ⊆ List.range' 200 4096 := by
      intro i mem
      obtain ⟨_, present, notFront⟩ := members i mem
      by_cases low : i < 100
      · refine absurd ⟨by simp [target], fun j _ hj => ?_⟩ notFront
        have : j < 100 := by omega
        simp [target, this]
      · by_cases ge : 200 ≤ i
        · have : i - 200 < 4096 := by
            apply Classical.byContradiction
            intro big
            apply present
            simp only [target, low, ge, ite_false, ite_true]
            exact List.getElem?_eq_none (by omega)
          exact List.mem_range'_1.mpr ⟨ge, by omega⟩
        · exact absurd (by simp [target, low, ge]) present
    simpa using List.Nodup.length_le_of_subset distinct sub
  have pending : AtMost (CryptoPending target) s.config.cryptoBuffer := by
    rw [limit]
    intro items distinct members
    have sub : items ⊆ List.range 100 := fun i mem =>
      List.mem_range.mpr (frontier i (members i mem).2)
    have := List.Nodup.length_le_of_subset distinct sub
    simp at this
    omega
  exact crypto_minimum r keep insert ahead pending
    (fun lower => absurd (space ▸ lower) level)

#print axioms reachable_crypto_total
#print axioms crypto_minimum
#print axioms crypto_counterexample

/-! ## A client's addresses

A client probes the server's preferred address (`Step.preferred`) when the
address state has room for it. RFC 9000 section 9.6.1: "Once the handshake
is confirmed, the client SHOULD select one of the two addresses provided by
the server and initiate path validation", and section 9.6.3 has a client
validate "both the original and preferred server address" concurrently. The
preferred address is the only way a client's address
state grows: a client counts no datagram from an unknown address (section
8.1, `Step.datagramUnknown`), and it processes packets only from the server
address it uses or the preferred one (`Routable`, section 9.6: it "SHOULD
discard" packets from other server addresses). So a client holds state for
at most two addresses, the server's original one and its preferred one,
whatever the server and the network send (`reachable_client_addresses`). -/

theorem frame_role (h : FrameStep s p f out t) : t.role = s.role := by
  cases h <;> rfl

theorem frames_role (h : Frames s p fs (.ok out t)) : t.role = s.role := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; rfl
  | stop => cases result; rfl
  | cons _ frame _ ih => cases result; exact (ih rfl).trans (frame_role frame)
  | later => cases result
  | fail => cases result

theorem acknowledge_role (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).role = s.role := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_role (s : Machine) (record : Sent) : (lose s record).role = s.role := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_role (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).role = s.role := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_role :
    (recordSend s space number bytes header frames).role = s.role := by
  have base := send_frames_role header.address s frames
  simp only [recordSend]
  split <;> exact base

/-- RFC 9000 section 7.2: an endpoint's role never changes. -/
theorem step_role (h : Step s event out t) : t.role = s.role := by
  cases h <;> try rfl
  case receive frames _ _ =>
    have same := frames_role frames
    simp only [applyGeneration] at same
    simp only [creditNew, observePath]
    split <;> split at same <;> (try split at same) <;> simp [discard, recordReceive, same]
  case send => exact record_send_role
  case acked => exact acknowledge_role _ _ _
  case lost => exact lose_role _ _

/-- On a client, a step adds no address except the preferred one it probes. -/
theorem client_step_known (step : Step s event out t) (client : s.role = .client) :
    KnownWithin s t (fun a => event = .preferred a) := by
  refine (step_known step).weaken (fun a new => ?_)
  rcases new with ⟨p, _, rfl, routable, _⟩ | ⟨_, _, server, _⟩ | preferred
  · rcases routable.1 client with current | target
    · exact .inl (.inl current)
    · exact .inl (.inr (.inr (.inr (.inl target))))
  · rw [client] at server; cases server
  · exact .inr preferred

/-- A client holds state for at most two addresses: the server's original
one and, once it probes it, the server's preferred one (RFC 9000 sections
9.6.1 and 9.6.3), whatever the server and the network send. -/
theorem reachable_client_addresses (reachable : Reachable s) (client : s.role = .client) :
    AtMost (Known s) (1 + if s.preferredAttempted then 1 else 0) := by
  induction reachable with
  | start valid choice _fits =>
    rename_i role aead config localId original peer token address validatedToken
    have single : AtMost (fun a : Address => a = address) 1 := by
      intro items distinct members
      match items, distinct, members with
      | [], _, _ => simp
      | [_], _, _ => simp
      | x :: y :: _, distinct, members =>
        have hx := members x (by simp)
        have hy := members y (by simp)
        exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1
    refine AtMost.le (by simp) (AtMost.mono (fun a h => ?_) single)
    simp only [Known, initial] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | exact h
      | (simp at h; exact h.2)
      | simp at h
  | step reached step ih =>
    rename_i s' t' event out
    have role := step_role step
    have before := ih (role ▸ client)
    have within := client_step_known step (role ▸ client)
    by_cases preferred : ∃ a, event = .preferred a
    · obtain ⟨a, rfl⟩ := preferred
      cases step
      have once : s'.preferredAttempted = false := by assumption
      rw [once] at before
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at before
      simp only [ite_true]
      refine AtMost.add_one (x := a) (fun b known => ?_) (.inr (by simpa using before))
        (AtMost.le (by omega) before) (by omega)
      rcases within b known with old | e
      · exact .inl old
      · cases e; exact .inr rfl
    · have same := (step_attempted step).resolve_right preferred
      rw [same]
      refine AtMost.mono (fun b known => ?_) before
      rcases within b known with old | e
      · exact old
      · exact absurd ⟨b, e⟩ preferred

#print axioms step_role
#print axioms reachable_client_addresses

end QuicConnSpec
