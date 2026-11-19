import TcpEngineSpec.WorkSend

/-!
# Work of the receive and acknowledgment path (check 5)

Same unit model as `WorkSend`. Text and FIN of an arrival cost
`ReassemblyWork.receiveDataW` and the SACK scoreboard costs
`Scoreboard.scoreboardWork`, both counted mirrors with value theorems.
Every bound is over a TCB that satisfies the send-side invariant and the
receive-storage invariant (`Fine`), which every reachable state and every
intermediate state of a step does (`SendSide`, `SendHandlers`,
`ReceiveReach`).
-/

namespace TcpSpec.Work

set_option autoImplicit false

open TcpSpec.SendReach
open TcpSpec.Scoreboard (optionCells scoreboardWork ackRemoveW)

/-- Both invariants: the send side with send buffer `S`, retained arrivals of
    at most `Y` and at most `D` deferred segments, and the receive storage
    with buffer `C`. -/
def Fine (C S Y D : Nat) (t : Tcb) : Prop := Side S Y D t ∧ ReceiveReach.TcbOk C t

/-- One number above every list a step walks, the flight, the receive buffer
    and an arrival. -/
def bnd (C S Y D : Nat) : Nat := sizeBound C S Y D + C + S + Y + 2

theorem Fine.size {C S Y D : Nat} {t : Tcb} (h : Fine C S Y D t) : size t ≤ bnd C S Y D := by
  have := size_bound t h.1 h.2.2.1 h.2.1 h.2.2.2
  unfold bnd; omega

theorem Fine.flight {C S Y D : Nat} {t : Tcb} (h : Fine C S Y D t) :
    (t.sndNext - t.sndUna).toNat ≤ bnd C S Y D := by
  have := h.1.flight; unfold bnd; omega

theorem Fine.cap {C S Y D : Nat} {t : Tcb} (h : Fine C S Y D t) :
    t.receiveCapacity ≤ bnd C S Y D := by
  rw [h.2.1]; unfold bnd; omega

theorem Fine.next {C S Y D : Nat} {t u : Tcb} (h : Fine C S Y D t) (side : Side S Y D u)
    (k : ReceiveReach.Keeps t u) : Fine C S Y D u :=
  ⟨side, k.1.trans h.2.1, k.fits h.2.2.1, k.2.2.1 h.2.2.2⟩

/-! ## Acknowledgment -/

/-- `ackAdvance`: the scoreboard; the cumulative cut of the queue; the
    duplicate-ACK test (a walk of the queue); the timestamp sample (a walk of
    the history, a walk of the queue reading each entry's length, a walk of
    the arrival's options); the history cut. -/
def ackAdvanceWork (t : Tcb) (p : Segment) (ack : Int) : Nat :=
  scoreboardWork t p + (ackRemoveW t.outstanding ack).2 + (t.outstanding.length + 1) +
    2 * (t.tsHistory.length + 1) + (outCells t.outstanding + 1) + (p.options.length + 1) + 20

/-- `receiveAck`: `ackAdvance`; three more duplicate-ACK tests; the
    retransmission (written twice in the definition, so charged twice); the
    count of the follow-up dispatch (unsent length, `payloadLimit`) and the
    dispatch, on the state they run on; the effect appends. -/
def receiveAckWork (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Nat :=
  let advanced := reactEcn t (ackAdvance t c p ack) p
  let u := ackFin t ack (ackWindow t p ack advanced)
  let current := if isDuplicateAck t p ack ∧ advanced.congestion.duplicateAcks = 3 ∧
      ¬t.congestion.fastRecovery then (retransmitHead u).1 else u
  ackAdvanceWork t p ack + 3 * (t.outstanding.length + 1) + 2 * retransmitHeadWork u +
    (current.unsent.length + 1) + payloadLimitWork current + dispatchWork current + 20

def receiveAckW (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (Tcb × List Effect) × Nat := (receiveAck t c p ack, receiveAckWork t c p ack)

theorem receiveAckW_result (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (receiveAckW t c p ack).1 = receiveAck t c p ack := rfl

theorem outCells_le (t : Tcb) : outCells t.outstanding ≤ size t := by unfold size; omega

theorem optionsLength_le (p : Segment) : p.options.length ≤ optionCells p := by
  unfold optionCells
  induction p.options with
  | nil => simp
  | cons o rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ Scoreboard.optionCell o := by cases o <;> simp [Scoreboard.optionCell]
    omega

theorem ackAdvanceWork_le {C S Y D : Nat} (t : Tcb) (p : Segment) (ack : Int)
    (h : Fine C S Y D t) (pfits : p.data.length + optionCells p ≤ Y) :
    ackAdvanceWork t p ack ≤ 60 * sq (bnd C S Y D) := by
  have sz := h.size
  have fl := h.flight
  have sw := Scoreboard.scoreboard_work t p h.2.2.2
  have k := (Scoreboard.peerSackBlocksW_work t p).2
  rw [Scoreboard.peerSackBlocksW_result] at k
  have ar := Scoreboard.ackRemoveW_work t.outstanding ack
  have ent : (t.outstanding.map Scoreboard.entryCells).sum = outCells t.outstanding := by
    induction t.outstanding with
    | nil => rfl
    | cons s rest ih => simp only [List.map_cons, List.sum_cons, ih, outCells, Scoreboard.entryCells]
  have parts := size_parts t
  have oc := outCells_le t
  have ol := optionsLength_le p
  have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
  have prod : ((peerSackBlocks t p).length + 1) *
      (2 * (t.sndNext - t.sndUna).toNat + (peerSackBlocks t p).length + 4) ≤
        3 * sq (bnd C S Y D) := by
    unfold sq
    have := Nat.mul_le_mul (show (peerSackBlocks t p).length + 1 ≤ bnd C S Y D + 2 by
      omega) (show 2 * (t.sndNext - t.sndUna).toNat + (peerSackBlocks t p).length + 4 ≤
        3 * (bnd C S Y D + 2) by omega)
    rw [Nat.mul_left_comm] at this
    omega
  have := lin_sq (B := bnd C S Y D) (le_refl _)
  unfold ackAdvanceWork
  omega


/-- The acknowledged state `receiveAck` retransmits and dispatches on, and
    its invariants. -/
theorem receiveAck_fine {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Fine C S Y D t) (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    Fine C S Y D (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) := by
  have ha : Side S Y D (reactEcn t (ackAdvance t c p ack) p) :=
    (ackAdvance_side t c p ack h.1 holds notSent).of_view (reactEcn_view _ _ p)
  have hast : (reactEcn t (ackAdvance t c p ack) p).state = t.state :=
    (reactEcn_state _ _ p).trans (ackAdvance_st t c p ack)
  have hw : Side S Y D (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)) :=
    ha.of_view (ackWindow_view _ _ _ _)
  have hu := ackFin_side t ack _ hw (by rw [ackWindow_state, hast]; exact holds)
  refine h.next hu ?_
  exact ((ReceiveReach.ackAdvance_keeps t c p ack).trans (ReceiveReach.reactEcn_keeps _ _ p)).trans
    ((ReceiveReach.ackWindow_keeps t p ack _).trans (ReceiveReach.ackFin_keeps t ack _))

theorem receiveAckWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Fine C S Y D t) (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent)
    (pfits : p.data.length + optionCells p ≤ Y) :
    receiveAckWork t c p ack ≤ 400 * sq (bnd C S Y D) := by
  have hu := receiveAck_fine t c p ack h holds notSent
  have hr : Fine C S Y D (retransmitHead
      (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)))).1 :=
    hu.next (retransmitHead_side _ hu.1).1 (ReceiveReach.retransmitHead_keeps _)
  have a := ackAdvanceWork_le t p ack h pfits
  have r := retransmitHeadWork_le _ hu.size
  have parts := size_parts t
  have sz := h.size
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  unfold receiveAckWork
  dsimp only
  split
  · have pl := payload_sq _ hr.size
    have d := dispatchWork_le _ hr.size
    have ul := (size_parts _).2.1.trans hr.size
    omega
  · have pl := payload_sq _ hu.size
    have d := dispatchWork_le _ hu.size
    have ul := (size_parts _).2.1.trans hu.size
    omega


/-! ## Text, the retained SYN and the whole acceptable-ACK step -/

theorem receiveDataW_sq {C S Y D : Nat} (t : Tcb) (p : Segment) (h : Fine C S Y D t)
    (d : p.data.length ≤ Y) : (receiveDataW t p).2 ≤ 43 * sq (bnd C S Y D) := by
  have w := receiveDataW_work t p h.2.2.1
  have cap := h.cap
  have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
  have p1 : (2 * t.receiveCapacity + 3) * t.receiveCapacity ≤ 3 * sq (bnd C S Y D) := by
    unfold sq
    have := Nat.mul_le_mul (show 2 * t.receiveCapacity + 3 ≤ 3 * (bnd C S Y D + 2) by omega)
      (show t.receiveCapacity ≤ bnd C S Y D + 2 by omega)
    rw [Nat.mul_assoc] at this
    exact this
  have p2 : 40 * (t.receiveCapacity + 1) * (p.data.length + 1) ≤ 40 * sq (bnd C S Y D) := by
    unfold sq
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  omega

/-- The state `completeAck` hands to `receiveAck`. -/
def startedOf (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Tcb :=
  if t.state = .synReceived then
    { ackStart t c ack with
      sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
      sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack }
  else ackStart t c ack

/-- `retainedData`: the text of the retained SYN, when the handshake
    completes. -/
def retainedDataWork (t : Tcb) (ack : Int) (u : Tcb) : Nat :=
  if completes t ack then
    match t.retainedSyn with
    | none => 1
    | some syn => (receiveDataW { u with retainedSyn := none } syn).2 + 1
  else 1

/-- `completeAck`: `ackStart`; `receiveAck`; the retained SYN's text; the
    arrival's text; the acknowledgment; the five appends of effect lists of
    at most eleven entries each. -/
def completeAckWork (t : Tcb) (c : Choice) (p : Segment) (ack : Int) : Nat :=
  let u := receiveAck (startedOf t c p ack) c p ack
  let retained := retainedData t ack u.1
  receiveAckWork (startedOf t c p ack) c p ack + retainedDataWork t ack u.1 +
    (receiveDataW retained.1 p).2 + 80

theorem startedOf_fine {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Fine C S Y D t) (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    Fine C S Y D (startedOf t c p ack) ∧ holdsSequence (startedOf t c p ack).state = true ∧
      (startedOf t c p ack).state ≠ .synSent := by
  obtain ⟨hs, hs1, hs2⟩ := ackStart_side t c ack h.1 holds notSent
  have k := ReceiveReach.ackStart_keeps t c ack
  unfold startedOf
  split
  · exact ⟨h.next (hs.of_view rfl) (k.via rfl rfl rfl rfl rfl), hs1, hs2⟩
  · exact ⟨h.next hs k, hs1, hs2⟩

theorem completeAckWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Fine C S Y D t) (sync : synchronized t.state = true)
    (pfits : p.data.length + optionCells p ≤ Y) :
    completeAckWork t c p ack ≤ 600 * sq (bnd C S Y D) := by
  obtain ⟨holds, notSent⟩ := synchronized_facts sync
  obtain ⟨hs, hs1, hs2⟩ := startedOf_fine t c p ack h holds notSent
  have ra := receiveAckWork_le _ c p ack hs hs1 hs2 pfits
  have hu : Fine C S Y D (receiveAck (startedOf t c p ack) c p ack).1 :=
    hs.next (receiveAck_side _ c p ack hs.1 hs1 hs2).1 (ReceiveReach.receiveAck_keeps _ c p ack)
  have hr : Fine C S Y D (retainedData t ack (receiveAck (startedOf t c p ack) c p ack).1).1 :=
    hu.next (retainedData_side t ack _ hu.1).1 (ReceiveReach.retainedData_keeps t ack _)
  have rd := receiveDataW_sq _ p hr (by omega)
  have rt : retainedDataWork t ack (receiveAck (startedOf t c p ack) c p ack).1 ≤
      44 * sq (bnd C S Y D) := by
    unfold retainedDataWork
    split
    · split
      · have := lin_sq (B := bnd C S Y D) (le_refl _); omega
      · rename_i syn e
        have hn : Fine C S Y D { (receiveAck (startedOf t c p ack) c p ack).1 with
            retainedSyn := none } :=
          ⟨Side.make hu.1.capacity hu.1.room hu.1.chain hu.1.idle hu.1.syns hu.1.fins
            hu.1.finNone hu.1.synSent hu.1.order hu.1.flight hu.1.tsNodup hu.1.tsLen
            hu.1.tsUpper hu.1.sackRange hu.1.sackHist hu.1.deferred hu.1.deferredLen
            (fun q e => by cases e), hu.2⟩
        have rd2 := receiveDataW_sq _ syn hn (by have := h.1.retained syn e; omega)
        have := lin_sq (B := bnd C S Y D) (le_refl _)
        exact (Nat.add_le_add_right rd2 1).trans (by omega)
    · have := lin_sq (B := bnd C S Y D) (le_refl _); omega
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  unfold completeAckWork
  dsimp only
  omega


/-! ## Arrivals in a synchronized state -/

/-- `receiveAccepted`: the ACK classification; the reset reply (the
    arrival's options for its timestamp, its text for its length); the
    acceptable-ACK step. -/
def receiveAcceptedWork (t : Tcb) (c : Choice) (p : Segment) : Nat :=
  match p.ack with
  | none => 1
  | some a => (p.options.length + 1) + (p.data.length + 1) + 10 +
      completeAckWork t c p (liftSeq t.sndUna a)

/-- The state `receiveSynchronized` hands to `receiveAccepted`. -/
def syncStateOf (t : Tcb) (p : Segment) (ce : Bool) : Tcb :=
  if t.ecnActive && !p.syn then
    { updateRecent t p with
      echoCe := (ce && !p.data.isEmpty && decide (acceptable t p)) ||
        (t.echoCe && !p.header.flags.cwr) }
  else updateRecent t p

/-- `receiveSynchronized`: the timestamp tests (`missingTimestamp`,
    `pawsReject`, `updateRecent` twice: walks of the options), the sequence
    tests (`segmentLength` and `acceptable`: walks of the text), the
    challenge and reset handlers (scalar), and `receiveAccepted`. -/
def receiveSynchronizedWork (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) : Nat :=
  8 * (p.options.length + 1) + 8 * (p.data.length + 1) + 30 +
    receiveAcceptedWork (syncStateOf t p ce) c (trimSyn t p)

theorem trimSyn_payload (t : Tcb) (p : Segment) :
    (trimSyn t p).data = p.data ∧ (trimSyn t p).options = p.options := by
  unfold trimSyn; split <;> exact ⟨rfl, rfl⟩

theorem receiveAcceptedWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment)
    (h : Fine C S Y D t) (sync : synchronized t.state = true)
    (pfits : p.data.length + optionCells p ≤ Y) :
    receiveAcceptedWork t c p ≤ 610 * sq (bnd C S Y D) := by
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
  have ol := optionsLength_le p
  unfold receiveAcceptedWork
  split
  · omega
  · rename_i a _
    have := completeAckWork_le t c p (liftSeq t.sndUna a) h sync pfits
    omega

theorem receiveSynchronizedWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : Fine C S Y D t) (sync : synchronized t.state = true)
    (pfits : p.data.length + optionCells p ≤ Y) :
    receiveSynchronizedWork t c p ce ≤ 650 * sq (bnd C S Y D) := by
  have hr := updateRecent_side t p h.1
  have k := ReceiveReach.updateRecent_keeps t p
  have hs : Fine C S Y D (syncStateOf t p ce) := by
    unfold syncStateOf
    split
    · exact h.next (hr.of_view rfl) (k.via rfl rfl rfl rfl rfl)
    · exact h.next hr k
  have st : (syncStateOf t p ce).state = t.state := by
    unfold syncStateOf; split <;> exact updateRecent_state t p
  obtain ⟨td, tdo⟩ := trimSyn_payload t p
  have pf : (trimSyn t p).data.length + optionCells (trimSyn t p) ≤ Y := by
    unfold optionCells; rw [td, tdo]; exact pfits
  have a := receiveAcceptedWork_le _ c _ hs (st ▸ sync) pf
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
  have ol := optionsLength_le p
  unfold receiveSynchronizedWork
  omega


/-! ## Arrivals in every state -/

/-- The TCB a peer's SYN sets up in LISTEN and SYN-SENT. -/
def synReplyOf (t : Tcb) (c : Choice) (p : Segment) : Tcb :=
  { negotiate t c p with
    rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
    sndWl1 := p.seq.toNat, retainedSyn := some p }

/-- SYN-SENT on a SYN without ACK (simultaneous open). -/
def crossedOf (t : Tcb) (c : Choice) (p : Segment) : Tcb :=
  { synReplyOf t c p with state := .synReceived, passive := false }

/-- SYN-SENT on an acceptable SYN,ACK. -/
def establishedOf (t : Tcb) (c : Choice) (p : Segment) (a : Int) : Tcb :=
  finishHandshake { takeTimestampSample (synReplyOf t c p) p a with
    state := if (synReplyOf t c p).closeQueued then .finWaitOne else .established,
    sndUna := a, sndWl2 := a, retainedSyn := none,
    outstanding := (synReplyOf t c p).outstanding.filter
      (fun s => decide (a < s.start + s.length)) } c

/-- `receiveSegment`: TIME-WAIT reuse (`canReopen`, `negotiate`), LISTEN and
    SYN-SENT (`negotiate`, `startSyn`, reset replies: walks of the arrival's
    options and text), the SYN-SENT acknowledgment (the timestamp sample: the
    history and the queue with each entry's length; the queue cut), the
    crossed SYN's retransmission, the SYN,ACK's text, and in a synchronized
    state `receiveSynchronized`. -/
def receiveSegmentWork (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) : Nat :=
  20 * (p.options.length + 1) + 4 * (p.data.length + 1) + 2 * (t.tsHistory.length + 1) +
    3 * (outCells t.outstanding + 1) + 40 +
    (if t.state = .synSent then
      retransmitHeadWork (crossedOf t c p) +
        (match p.ack.map (liftSeq t.sndUna) with
         | none => 0
         | some a => (receiveDataW (establishedOf t c p a) p).2)
     else 0) +
    (if synchronized t.state = true then receiveSynchronizedWork t c p ce else 0)

def receiveSegmentW (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    (Tcb × List Effect × Bool) × Nat :=
  (receiveSegment t c p iss ce, receiveSegmentWork t c p ce)

theorem receiveSegmentW_result (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    (receiveSegmentW t c p iss ce).1 = receiveSegment t c p iss ce := rfl

theorem receiveSegmentWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : Fine C S Y D t) (pfits : p.data.length + optionCells p ≤ Y) :
    receiveSegmentWork t c p ce ≤ 800 * sq (bnd C S Y D) := by
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
  have ol := optionsLength_le p
  have parts := size_parts t
  have oc := outCells_le t
  have sz := h.size
  have kr : ReceiveReach.Keeps t (synReplyOf t c p) :=
    (ReceiveReach.negotiate_keeps t c p).via rfl rfl rfl rfl rfl
  have crossed : t.state = .synSent → retransmitHeadWork (crossedOf t c p) ≤ 60 * sq (bnd C S Y D) := by
    intro sent
    have hr : Side S Y D (synReplyOf t c p) := retained_side t _ p h.1 pfits rfl
    have hc : Side S Y D (crossedOf t c p) :=
      state_side _ _ hr (by show holdsSequence t.state = true; rw [sent]; rfl) rfl (by simp [crossedOf])
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    exact retransmitHeadWork_le _ (Fine.size (h.next hc (kr.via rfl rfl rfl rfl rfl)))
  have est : ∀ a, (receiveDataW (establishedOf t c p a) p).2 ≤ 43 * sq (bnd C S Y D) := by
    intro a
    have k : ReceiveReach.Keeps t (establishedOf t c p a) := by
      refine (ReceiveReach.Keeps.trans ?_ (ReceiveReach.finishHandshake_keeps _ c))
      refine ReceiveReach.Keeps.via (u := takeTimestampSample (synReplyOf t c p) p a) ?_ rfl rfl rfl rfl rfl
      exact kr.trans (ReceiveReach.takeTimestampSample_keeps _ p a)
    have fits := k.fits h.2.2.1
    have w := receiveDataW_work _ p fits
    have cap : (establishedOf t c p a).receiveCapacity ≤ bnd C S Y D := by
      rw [k.1]; exact h.cap
    have p1 : (2 * (establishedOf t c p a).receiveCapacity + 3) *
        (establishedOf t c p a).receiveCapacity ≤ 3 * sq (bnd C S Y D) := by
      unfold sq
      have := Nat.mul_le_mul (show 2 * (establishedOf t c p a).receiveCapacity + 3 ≤
        3 * (bnd C S Y D + 2) by omega)
        (show (establishedOf t c p a).receiveCapacity ≤ bnd C S Y D + 2 by omega)
      rw [Nat.mul_assoc] at this
      exact this
    have p2 : 40 * ((establishedOf t c p a).receiveCapacity + 1) * (p.data.length + 1) ≤
        40 * sq (bnd C S Y D) := by
      unfold sq
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    omega
  have sync : synchronized t.state = true → receiveSynchronizedWork t c p ce ≤ 650 * sq (bnd C S Y D) :=
    fun s => receiveSynchronizedWork_le t c p ce h s pfits
  unfold receiveSegmentWork
  have s1 : (if t.state = .synSent then
      retransmitHeadWork (crossedOf t c p) +
        (match p.ack.map (liftSeq t.sndUna) with
         | none => 0
         | some a => (receiveDataW (establishedOf t c p a) p).2)
     else 0) ≤ 103 * sq (bnd C S Y D) := by
    split
    · rename_i sent
      have := crossed sent
      split
      · omega
      · rename_i a _
        have := est a
        omega
    · omega
  have s2 : (if synchronized t.state = true then receiveSynchronizedWork t c p ce else 0) ≤
      650 * sq (bnd C S Y D) := by
    split
    · rename_i s; exact sync s
    · omega
  omega

end TcpSpec.Work
