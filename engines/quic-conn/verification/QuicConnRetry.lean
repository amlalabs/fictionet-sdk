import QuicConnDutiesWitness

/-!
# An accepted Retry resets recovery and drops the datagram being built (RFC 9002 section 6.3)

RFC 9002 section 6.3: "Clients that receive a Retry packet reset congestion
control and loss recovery state, including resetting any pending timers. Other
connection state, in particular cryptographic handshake messages, is
retained." RFC 9000 section 17.2.5.3: later Initial packets use the Retry's
connection ID and token, and "A client MUST NOT reset the packet number for
any packet number space after processing a Retry packet".

* `retry_cancels_old_probe`: at every accepted Retry the owed probe, its
  datagram budget, the recovery credit, the congestion window, the burst count
  and the datagram being built start again, and the Initial packet number and
  CRYPTO send offset stay.
* `retry_datagram_initial`: in a reachable state where a Retry is accepted,
  every packet of the datagram being built is an Initial packet, so dropping
  it drops nothing of another space (`ClientDatagram`, kept by every step).
* The run from `c5` (a PTO probe owed): the Retry cancels the probe
  (`retry_probe_run`).
* The run from `c6` (Initial 1, the probe, built and not flushed): after the
  Retry the flush is refused (`retry_flush_refused`); the client then sends
  its first Initial since the Retry, Initial 2 to the Retry's connection ID
  with its token, and flushes it (`retry_flush_run`, `f9_reachable`).
-/

namespace QuicConnSpec

open QuicSpec

/-! ## The step -/

/-- RFC 9002 section 6.3 and RFC 9000 section 17.2.5.3: an accepted Retry
(the step reports `.recoveryReset`; an ignored one, `Step.noRetry`, reports
nothing) resets recovery and keeps the packet numbers and the CRYPTO offsets. -/
theorem retry_cancels_old_probe (h : Step s (.retry peer token) out t) (accepted : out ≠ []) :
    t.probeOwed = none ∧ t.probeBudget = 0 ∧ t.datagram = [] ∧ t.datagramProbe = false ∧
      t.recoveryCredit = false ∧ t.window = InitialWindow s.maxDatagram ∧ t.burst = 0 ∧
      t.ptoCount = 0 ∧ t.timerSet = s.now ∧ (∀ n, t.sent .initial n = none) ∧
      t.next .initial = s.next .initial ∧ t.sendOffset .initial = s.sendOffset .initial ∧
      t.peerId = peer ∧ t.token = token ∧ out = [.recoveryDiscard .initial, .recoveryReset] := by
  cases h with
  | retry => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [setAt], rfl, rfl,
      rfl, rfl, rfl⟩
  | noRetry => exact absurd rfl accepted

/-- A Retry step is either accepted, with the conditions of RFC 9000 section
17.2.5.2, or changes nothing. -/
theorem retry_step_cases (h : Step s (.retry peer token) out t) :
    (out = [] ∧ t = s) ∨
      (out = [.recoveryDiscard .initial, .recoveryReset] ∧ s.role = .client ∧
        s.phase = .handshaking ∧ s.retryId = none ∧ s.authenticated = false ∧
        s.discarded .initial = false) := by
  cases h with
  | retry client phase first before _ _ _ _ kept => exact .inr ⟨rfl, client, phase, first, before, kept⟩
  | noRetry => exact .inl ⟨rfl, rfl⟩

/-! ## The datagram a client builds before its Handshake keys are used

A client puts a Handshake packet in a datagram only by sending it, which
discards its Initial space (RFC 9001 section 4.9.1, `recordSend`), and a 1-RTT
packet only once the handshake is no longer in progress (`Step.send`'s
`applicationReady`). Neither condition is ever undone. -/

/-- A client's datagram holds a Handshake packet only once Initial is
discarded, and a 1-RTT packet only after the handshake. -/
def ClientDatagram (s : Machine) : Prop :=
  s.role = .client → ∀ q ∈ s.datagram,
    (q.space = .handshake → s.discarded .initial = true) ∧
    (q.space = .application → s.phase ≠ .handshaking)

/-- The facts `ClientDatagram` reads, kept by a transition that leaves the
datagram as it was. -/
structure DatagramKept (s t : Machine) : Prop where
  role : t.role = s.role
  datagram : t.datagram = s.datagram
  disc : s.discarded .initial = true → t.discarded .initial = true
  phase : s.phase ≠ .handshaking → t.phase ≠ .handshaking

theorem DatagramKept.refl (s : Machine) : DatagramKept s s := ⟨rfl, rfl, id, id⟩

theorem DatagramKept.trans {a b c : Machine} (ab : DatagramKept a b) (bc : DatagramKept b c) :
    DatagramKept a c :=
  ⟨bc.role.trans ab.role, bc.datagram.trans ab.datagram, fun h => bc.disc (ab.disc h),
    fun h => bc.phase (ab.phase h)⟩

theorem DatagramKept.inv {s t : Machine} (k : DatagramKept s t) (inv : ClientDatagram s) :
    ClientDatagram t := by
  intro client q mem
  rw [k.role] at client
  rw [k.datagram] at mem
  obtain ⟨hs, app⟩ := inv client q mem
  exact ⟨fun e => k.disc (hs e), fun e => k.phase (app e)⟩

theorem cleared_inv {t : Machine} (empty : t.datagram = []) : ClientDatagram t := by
  intro _ q mem
  rw [empty] at mem
  cases mem

theorem discard_kept (s : Machine) (space : Space) : DatagramKept s (discard s space) := by
  refine ⟨rfl, rfl, fun h => ?_, id⟩
  simp only [discard, setAt]
  split
  · rfl
  · exact h

theorem frame_datagram_kept {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) : DatagramKept s t := by
  cases h
  case ackConfirms =>
    refine DatagramKept.trans ?_ (discard_kept _ _)
    exact ⟨rfl, rfl, id, fun _ => by simp⟩
  case handshakeDone =>
    refine DatagramKept.trans ?_ (discard_kept _ _)
    exact ⟨rfl, rfl, id, fun _ => by simp⟩
  case transportClose => exact ⟨rfl, rfl, id, fun _ => by simp [draining]⟩
  case applicationClose => exact ⟨rfl, rfl, id, fun _ => by simp [draining]⟩
  all_goals exact ⟨rfl, rfl, id, id⟩

theorem frames_datagram_kept {s t : Machine} {p : Packet} {fs : List Frame} {out : List Effect}
    (h : Frames s p fs (.ok out t)) : DatagramKept s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact ⟨rfl, rfl, id, id⟩
  | stop => cases result; exact ⟨rfl, rfl, id, id⟩
  | cons _ frame _ ih =>
      cases result
      exact (frame_datagram_kept frame).trans (ih rfl)
  | later => cases result
  | fail => cases result

theorem send_frames_datagram (address : Address) (s : Machine) (frames : List Frame) :
    DatagramKept s (frames.foldl (sendFrameState address) s) := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, id, id⟩
  | cons frame frames ih =>
      refine DatagramKept.trans ?_ (ih (sendFrameState address s frame))
      cases frame <;> exact ⟨rfl, rfl, id, id⟩

theorem acknowledge_datagram (s : Machine) (space : Space) (frames : List Frame) :
    DatagramKept s (acknowledge s space frames) := by
  unfold acknowledge
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, id, id⟩
  | cons frame frames ih =>
      refine DatagramKept.trans ?_ (ih (acknowledgeFrame s space frame))
      cases frame <;> exact ⟨rfl, rfl, id, id⟩

theorem lose_datagram (s : Machine) (record : Sent) : DatagramKept s (lose s record) := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl, id, id⟩
  | cons frame frames ih =>
      refine DatagramKept.trans ?_ (ih (loseFrame s frame))
      cases frame <;> exact ⟨rfl, rfl, id, id⟩

theorem apply_generation_datagram (s : Machine) (p : Packet) :
    DatagramKept s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, id, id⟩
  · split <;> exact ⟨rfl, rfl, id, id⟩

theorem receive_datagram (s target : Machine) (p : Packet) (v m : Bool) (c : Prop) [Decidable c] :
    DatagramKept target (creditNew s p (observePath
      (if c then discard (recordReceive target p v) .initial else recordReceive target p v) p m)) := by
  split
  · refine DatagramKept.trans (DatagramKept.trans (b := recordReceive target p v) ⟨rfl, rfl, id, id⟩
      (discard_kept _ .initial)) ?_
    exact ⟨rfl, rfl, id, id⟩
  · exact ⟨rfl, rfl, id, id⟩

/-- What a send does to the facts `ClientDatagram` reads: it appends one packet
of its space, keeps role and phase, never undoes a discard, and a client's
Handshake packet discards Initial. -/
theorem record_send_parts (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) :
    (recordSend s space number bytes header frames).role = s.role ∧
      (∃ q', (recordSend s space number bytes header frames).datagram = s.datagram ++ [q'] ∧
        q'.space = space) ∧
      (s.discarded .initial = true →
        (recordSend s space number bytes header frames).discarded .initial = true) ∧
      (s.role = .client → space = .handshake →
        (recordSend s space number bytes header frames).discarded .initial = true) ∧
      (recordSend s space number bytes header frames).phase = s.phase := by
  have base := send_frames_datagram header.address s frames
  have phase := (record_send_stable (s := s) (space := space) (number := number) (bytes := bytes)
    (header := header) (frames := frames)).1
  refine ⟨?_, ?_, ?_, ?_, phase⟩
  · simp only [recordSend]; split <;> exact base.role
  · simp only [recordSend]
    split <;> exact ⟨_, rfl, rfl⟩
  · intro h
    simp only [recordSend]
    split
    · simp [discard, setAt]
    · exact base.disc h
  · intro client hs
    simp only [recordSend]
    split
    · simp [discard, setAt]
    · rename_i no
      exact absurd ⟨client, hs⟩ no

/-- A send appends its packet; the client's first Handshake packet discards
Initial, and a 1-RTT packet is sent only after the handshake. -/
theorem send_inv {s : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} (inv : ClientDatagram s)
    (ready : space = .application → s.phase ≠ .handshaking ∨ s.role = .server) :
    ClientDatagram (recordSend s space number bytes header frames) := by
  obtain ⟨role, ⟨q', dg, qs⟩, mono, hsDisc, phase⟩ := record_send_parts s space number bytes header frames
  intro client q mem
  rw [role] at client
  rw [dg] at mem
  rw [phase]
  rcases List.mem_append.mp mem with old | new
  · exact ⟨fun e => mono ((inv client q old).1 e), (inv client q old).2⟩
  · rw [List.mem_singleton] at new
    subst new
    refine ⟨fun e => hsDisc client (qs ▸ e), fun e => ?_⟩
    rcases ready (qs ▸ e) with h | h
    · exact h
    · rw [client] at h; cases h

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Every transition keeps `ClientDatagram`. -/
theorem step_client_datagram {s t : Machine} {ev : Event} {out : List Effect}
    (h : Step s ev out t) (inv : ClientDatagram s) : ClientDatagram t := by
  cases h
  case receive =>
    have frames := ‹Frames (applyGeneration s _) _ _ (.ok _ _)›
    exact (((apply_generation_datagram s _).trans (frames_datagram_kept frames)).trans
      (receive_datagram _ _ _ _ _ _)).inv inv
  case send =>
    rename_i _ _ _ _ _ _ ok _
    exact send_inv inv ok.applicationReady
  case acked =>
    refine DatagramKept.inv (DatagramKept.trans ?_ (acknowledge_datagram _ _ _)) inv
    exact ⟨rfl, rfl, id, id⟩
  case lost =>
    refine DatagramKept.inv (DatagramKept.trans ?_ (lose_datagram _ _)) inv
    exact ⟨rfl, rfl, id, id⟩
  all_goals
    first
      | exact inv
      | exact cleared_inv rfl
      | (refine DatagramKept.inv ?_ inv
         first
           | exact ⟨rfl, rfl, id, id⟩
           | exact ⟨rfl, rfl, id, fun _ => by simp [closing, draining]⟩
           | exact discard_kept _ _
           | (refine DatagramKept.trans ?_ (discard_kept _ _)
              first
                | exact ⟨rfl, rfl, id, id⟩
                | exact ⟨rfl, rfl, id, fun _ => by simp⟩))

theorem initial_client_datagram (role : Role) (aead : Aead) (config : Local)
    (localId original peer token : List UInt8) (address : Address) (validatedToken : Bool) :
    ClientDatagram (initial role aead config localId original peer token address validatedToken) :=
  cleared_inv (by simp [initial])

theorem reachable_client_datagram {s : Machine} (r : Reachable s) : ClientDatagram s := by
  induction r with
  | start => exact initial_client_datagram _ _ _ _ _ _ _ _ _
  | step _ h ih => exact step_client_datagram h ih

/-- RFC 9002 section 6.3: where a Retry is accepted, the datagram being built
holds Initial packets only, so dropping it (`Step.retry`) drops nothing of
another space. -/
theorem retry_datagram_initial {s : Machine} (r : Reachable s)
    (h : Step s (.retry peer token) out t) (accepted : out ≠ []) :
    ∀ q ∈ s.datagram, q.space = .initial := by
  rcases retry_step_cases h with ⟨none_, -⟩ | ⟨-, client, phase, -, -, kept⟩
  · exact absurd none_ accepted
  intro q mem
  obtain ⟨hs, app⟩ := reachable_client_datagram r client q mem
  cases e : q.space with
  | initial => rfl
  | handshake => rw [hs e] at kept; cases kept
  | application => exact absurd phase (app e)

end QuicConnSpec

/-! ## The runs from `c5` and `c6`

`c5` is `TrackedWitness`'s client after its first PTO at 1001 ms: one probe is
owed in Initial, with a budget of two probe datagrams. `c6` is the same client
after it built the probe, Initial 1 (a padded PING), into a datagram it has
not flushed. A Retry with an 8-byte connection ID and a 16-byte token reaches
each. -/

namespace QuicConnSpec.RetryRun

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

/-- The state after an accepted `Step.retry`. -/
def retried (s : Machine) (peer token : List UInt8) : Machine :=
  { s with
    peerId := peer, initialId := peer, retryId := some peer, token := token,
    readKeys := setAt s.readKeys .initial true, writeKeys := setAt s.writeKeys .initial true,
    sealed := setAt s.sealed .initial 0, sent := setAt s.sent .initial (fun _ => none),
    initialSealed := setAt s.initialSealed s.config.startVersion 0,
    initialFailures := setAt s.initialFailures s.config.startVersion 0,
    inFlight := s.inFlight - SpaceFlight s .initial,
    rtt := initialRtt, ptoCount := 0, timerSet := s.now,
    lastEliciting := setAt s.lastEliciting .initial none,
    datagram := [], datagramProbe := false,
    probeOwed := none, probeBudget := 0,
    window := InitialWindow s.maxDatagram, recoveryCredit := false, burst := 0 }

/-- The header of the client's Initial packets after the Retry: to the Retry's
connection ID, with its token (RFC 9000 sections 7.2 and 17.2.5.3). -/
def retryHdr (n : Nat) : Header :=
  { address := addr, destinationId := retryPeer, sourceId := own, token := shortToken, bits := 8,
    truncated := n, keyPhase := false }

/-- The ClientHello again, padded so the Initial with the 16-byte token is
1200 bytes. -/
def againFrames : List Frame := chCore ++ pad 1134

set_option linter.unusedSimpArgs false in
theorem again_size :
    PacketBytes .initial retryPeer own shortToken 1 (FramesBytes againFrames) = 1200 := by
  simp [-List.reduceReplicate, againFrames, chCore, hello, PacketBytes, TagBytes, VarintBytes, FrameBytes,
    frames_bytes_append, retryPeer, own, shortToken]

/-- `c5` after the Retry. -/
def p6 : Machine := retried c5 retryPeer shortToken
/-- `c6` after the Retry. -/
def f7 : Machine := retried c6 retryPeer shortToken
/-- The first Initial since the Retry, Initial 2: the packet number goes on. -/
def f8 : Machine := recordSend f7 .initial 2 1200 (retryHdr 2) againFrames
def f9 : Machine := flushed f8 1200 addr

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this section's states. -/
macro "rrsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  p6, f7, f8, f9, retried, retryHdr, againFrames, retryPeer, shortToken,
  c6, c5, c4, c3, c2, c1, c0, clocked, probed, BurstLimit, peerMaxAckDelay, initial_smoothed,
  rec0, rec1, initial, hdr, chFrames, chCore, pingFrames, hello, cfg, addr, cid, own,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked, Space.rank,
  Frame.isAck, List.filter_cons, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The Retry is accepted at `c5`. -/
theorem retry5 : Step c5 (.retry retryPeer shortToken) [.recoveryDiscard .initial, .recoveryReset] p6 :=
  .retry (by rrsimp) (by rrsimp) (by rrsimp) (by rrsimp) (by simp [shortToken]) (by simp [retryPeer])
    (by rrsimp) (by rw [show c5.localId = own by rrsimp]; decide) (by rrsimp)

theorem c5_reachable : Reachable c5 := .step (.step c3_reachable clock3) probe4

theorem p6_reachable : Reachable p6 := .step c5_reachable retry5

/-- RFC 9002 section 6.3, the run from `c5`: the PTO probe owed before the
Retry is gone after it, with its two-datagram budget, and the backoff and the
timer start again from the Retry. -/
theorem retry_probe_run :
    c5.probeOwed = some .initial ∧ c5.probeBudget = 2 ∧
      p6.probeOwed = none ∧ p6.probeBudget = 0 ∧ p6.ptoCount = 0 ∧ p6.timerSet = 1001 ∧
      p6.next .initial = c5.next .initial ∧ p6.sendOffset .initial = c5.sendOffset .initial := by
  refine ⟨by rrsimp, by rrsimp, ?_⟩
  obtain ⟨h1, h2, -, -, -, -, -, h3, h4, -, h5, h6, -⟩ := retry_cancels_old_probe retry5 (by simp)
  exact ⟨h1, h2, h3, by rw [h4]; rrsimp, h5, h6⟩

/-- The Retry is accepted at `c6`, where the probe Initial 1 is built and not
flushed. -/
theorem retry6 : Step c6 (.retry retryPeer shortToken) [.recoveryDiscard .initial, .recoveryReset] f7 :=
  .retry (by rrsimp) (by rrsimp) (by rrsimp) (by rrsimp) (by simp [shortToken]) (by simp [retryPeer])
    (by rrsimp) (by rw [show c6.localId = own by rrsimp]; decide) (by rrsimp)

theorem c6_reachable : Reachable c6 := .step c5_reachable send5

/-- At `c6` the datagram holds Initial 1, an Initial packet. -/
theorem c6_datagram : c6.datagram ≠ [] ∧ ∀ q ∈ c6.datagram, q.space = .initial :=
  ⟨by rrsimp, retry_datagram_initial c6_reachable retry6 (by simp)⟩

/-- RFC 9002 section 6.3 and RFC 9000 section 17.2.5.3: after the Retry, the
Initial 1 sealed with the old keys and destination ID is not sent: the
datagram is empty, so no flush applies. -/
theorem retry_flush_refused : ¬ ∃ out t, Step f7 (.flush bytes) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | flush _ built => exact built (by rrsimp)

/-- The first Initial since the Retry: Initial 2, to the Retry's connection
ID, with its token and the ClientHello again from offset 0. -/
theorem send7 : Step f7 (.send .initial 2 1200 (retryHdr 2) againFrames)
    (sendOut f7 .initial 2 1200 (retryHdr 2) againFrames) f8 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by rrsimp) (by decide) (fun h => by rrsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => atMost_empty _ (fun sp k => by cases sp <;> rrsimp), responseCount := ?_,
      doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_,
      packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> rrsimp))
  all_goals first | (rrsimp; done) | (rrsimp; intro higher; cases higher <;> simp) | rrsimp

theorem flush8 : Step f8 (.flush 1200) [.datagram 1200 addr] f9 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rrsimp

theorem f9_reachable : Reachable f9 :=
  .step (.step (.step c6_reachable retry6) send7) flush8

/-- The run from `c6`: Initial 1 is never flushed, and the next datagram is
Initial 2 to the Retry's connection ID with its token. -/
theorem retry_flush_run :
    (¬ ∃ out t, Step f7 (.flush 1200) out t) ∧
      Effect.transmit .initial 2 1200 (retryHdr 2) againFrames ∈
        sendOut f7 .initial 2 1200 (retryHdr 2) againFrames ∧
      (retryHdr 2).destinationId = retryPeer ∧ (retryHdr 2).token = shortToken ∧
      f9.next .initial = 3 :=
  ⟨retry_flush_refused, by simp [sendOut], rfl, rfl, by rrsimp⟩

end QuicConnSpec.RetryRun

#print axioms QuicConnSpec.retry_cancels_old_probe
#print axioms QuicConnSpec.reachable_client_datagram
#print axioms QuicConnSpec.retry_datagram_initial
#print axioms QuicConnSpec.RetryRun.retry_probe_run
#print axioms QuicConnSpec.RetryRun.c6_datagram
#print axioms QuicConnSpec.RetryRun.retry_flush_refused
#print axioms QuicConnSpec.RetryRun.f9_reachable
#print axioms QuicConnSpec.RetryRun.retry_flush_run
