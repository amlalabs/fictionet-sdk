import TcpEngineSpec.Words
import TcpEngineSpec.AllowanceWord
import TcpEngineSpec.SendShort
import TcpEngineSpec.Capacity

/-!
# The counting words over one step (T0 07:44 ruling 5 (c), 07:48 (B))

One step grows each counting word by at most four steps of `2^42`
(`step_grows`): an ACK adds at most the flight to `bytesAcked` and at most
an MSS to cwnd, a duplicate one to the count, a loss sets the threshold
from the flight, a retransmission adds one to the head entry's count, a
send adds at most an MSS to the octets sent by limited transmit, and a
delivery at most the ready octets to the delivered count. Every other
function keeps the words, or sets them below `2^42`.

What the bound reads of the TCB the step starts from (`Tcb.StepSized`):
the flight below `2^41` (it is at most `sendCapacity + 2`, `Side.flight`,
and the machine's send capacity is below `2^40`), the ready text below
`2^42` (at most `receiveCapacity`, `Tcb.WindowFits`, below `2^32`), the
MSS word (`Tcb.MssWord`) and the queue ordered by its counts
(`Tcb.SentOrder`).

`Tcb.WordsWithin n` is the margin `Engine.words_of_live` gives at a passing
`Engine.Spent` test plus `n` events: the machine runs at most three events
between two passing tests (ruling 5 (c)), and `WordsWithin 3` is inside
`Tcb.WordsNear`.
-/

namespace TcpSpec

set_option autoImplicit false
set_option maxRecDepth 8192

/-! ## Frames -/

/-- `u` has `t`'s congestion words, queue and delivered count. -/
def Tcb.WordsSame (t u : Tcb) : Prop :=
  u.congestion = t.congestion ∧ u.outstanding = t.outstanding ∧ u.delivered = t.delivered

theorem Tcb.WordsSame.refl (t : Tcb) : t.WordsSame t := ⟨rfl, rfl, rfl⟩

theorem Tcb.WordsSame.trans {t u v : Tcb} (a : t.WordsSame u) (b : u.WordsSame v) :
    t.WordsSame v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem Tcb.WordsSame.grows {t u : Tcb} (h : t.WordsSame u) : t.Grows 0 u :=
  Tcb.Grows.of_same h.1 (Tcb.HeadLe.same (Or.inl h.2.1)) h.2.2

/-- A function that empties the queue and keeps the rest grows nothing. -/
theorem Tcb.Grows.of_empty {t u : Tcb} (cong : u.congestion = t.congestion)
    (out : u.outstanding = []) (delivered : u.delivered = t.delivered) : t.Grows 0 u :=
  Tcb.Grows.of_same cong (Tcb.HeadLe.same (Or.inr out)) delivered

/-- `u` has `t`'s words: no growth, whatever the count asked. -/
theorem Tcb.WordsSame.up {t u : Tcb} (h : t.WordsSame u) (n : Nat) : t.Grows n u :=
  h.grows.mono (Nat.zero_le _)

/-- A function that grows the congestion words by `n` steps, keeps the
delivered count and only appends entries sent once to the queue grows `n`
steps: a new head entry was sent once. -/
theorem Tcb.Grows.of_append {t u : Tcb} {n : Nat}
    (cong : ∀ b, 2 ^ 42 ≤ b → t.congestion.Below b → u.congestion.Below (b + n * 2 ^ 42))
    (delivered : u.delivered = t.delivered) (extra : List Sent)
    (out : u.outstanding = t.outstanding ++ extra) (once : ∀ s ∈ extra, s.transmissions = 1) :
    t.Grows n u := by
  intro b hb h
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cong b hb ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨e1, e2, e3, e4, e5, e6, by rw [delivered]; omega, fun x hx => ?_⟩
  rw [out] at hx
  cases ht : t.outstanding with
  | nil =>
    rw [ht, List.nil_append] at hx
    have m : x ∈ extra := List.mem_of_mem_head? (Option.mem_def.mpr hx)
    rw [once x m]
    omega
  | cons y rest =>
    rw [ht, List.cons_append, List.head?_cons] at hx
    have e : y = x := Option.some.inj hx
    rw [← e]
    have := hh y (by rw [ht]; rfl)
    omega

/-- The same congestion words grow by no step. -/
theorem Congestion.below_same {c d : Congestion} (h : d = c) :
    ∀ b, 2 ^ 42 ≤ b → c.Below b → d.Below (b + 0 * 2 ^ 42) := by
  intro b _ hc
  rw [h, Nat.zero_mul, Nat.add_zero]
  exact hc

/-! ## Functions that keep the words -/

theorem flush_grows (t : Tcb) (state : State) : t.Grows 0 (flush t state) :=
  Tcb.Grows.of_empty rfl rfl rfl

theorem returnToListen_grows (t : Tcb) : t.Grows 0 (returnToListen t) :=
  Tcb.Grows.of_empty rfl rfl rfl

theorem enterTimeWait_same (t : Tcb) : t.WordsSame (enterTimeWait t) := ⟨rfl, rfl, rfl⟩

theorem updateRecent_same (t : Tcb) (p : Segment) : t.WordsSame (updateRecent t p) :=
  updateRecent_words t p


theorem takeSample_same (t : Tcb) (ack : Int) : t.WordsSame (takeSample t ack) := by
  unfold takeSample
  dsimp only
  repeat' (first | exact Tcb.WordsSame.refl _ | split)

theorem takeTimestampSample_same (t : Tcb) (p : Segment) (ack : Int) :
    t.WordsSame (takeTimestampSample t p ack) := by
  unfold takeTimestampSample
  repeat' (first | exact takeSample_same t ack | exact Tcb.WordsSame.refl _ | split)

theorem receiveText_same (t : Tcb) (p : Segment) : t.WordsSame (receiveText t p).1 := by
  unfold receiveText
  dsimp only
  repeat' (first | exact Tcb.WordsSame.refl _ | split)

theorem settleFin_same (u : Tcb) : u.WordsSame (settleFin u) := by
  unfold settleFin
  split
  · exact enterTimeWait_same u
  · exact Tcb.WordsSame.refl u

theorem takeFin_same (t : Tcb) : t.WordsSame (takeFin t) := by
  unfold takeFin
  exact settleFin_same _

theorem receiveFin_same (t : Tcb) (p : Segment) : t.WordsSame (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact Tcb.WordsSame.refl _ | exact takeFin_same t | split)

theorem receiveUrgent_same (t : Tcb) (p : Segment) : t.WordsSame (receiveUrgent t p).1 := by
  unfold receiveUrgent
  dsimp only
  repeat' (first | exact Tcb.WordsSame.refl _ | split)

theorem receiveData_same (t : Tcb) (p : Segment) : t.WordsSame (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  refine Tcb.WordsSame.trans ?_ (receiveFin_same _ p)
  refine Tcb.WordsSame.trans ?_ (receiveText_same _ p)
  split_ifs <;> exact receiveUrgent_same t p

theorem acknowledge_same (t : Tcb) (c : Choice) (need : AckNeed) :
    t.WordsSame (acknowledge t c need).1 := by
  unfold acknowledge
  repeat' (first | exact Tcb.WordsSame.refl _ | split)

theorem challenge_same (t : Tcb) : t.WordsSame (challenge t).1 := by
  unfold challenge
  dsimp only
  split_ifs <;> exact Tcb.WordsSame.refl _

theorem retainedData_same (t : Tcb) (ack : Int) (u : Tcb) :
    u.WordsSame (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact Tcb.WordsSame.refl _
    · rename_i syn _
      refine Tcb.WordsSame.trans (u := { u with retainedSyn := none }) ?_
        (receiveData_same _ syn)
      exact Tcb.WordsSame.refl _
  · exact Tcb.WordsSame.refl _

theorem receiveReset_grows (t : Tcb) : t.Grows 0 (receiveReset t).1 := by
  unfold receiveReset
  split_ifs
  · exact returnToListen_grows t
  all_goals exact flush_grows t _

theorem reject_grows (t : Tcb) : t.Grows 0 (reject t).1 := flush_grows t _

theorem abort_grows (t : Tcb) : t.Grows 0 (abort t).1 := by
  unfold abort
  split
  · exact (Tcb.WordsSame.refl t).grows
  · exact reject_grows t
  all_goals exact flush_grows t _

theorem holdAcks_same (more : Bool) (r : Tcb × List Effect × Bool) :
    r.1.WordsSame (holdAcks more r).1 := by
  unfold holdAcks
  dsimp only
  split <;> exact Tcb.WordsSame.refl _

theorem finishEffects_same (before t : Tcb) (effects : List Effect) :
    t.WordsSame (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => t.WordsSame acc.1)
  · intro acc e h
    split <;> exact h
  · exact Tcb.WordsSame.refl t

theorem finalize_same (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : after.WordsSame (finalize before c refresh after effects).1 := by
  unfold Tcb.WordsSame finalize
  dsimp only
  exact ⟨(finishEffects_same _ _ _).1, (finishEffects_same _ _ _).2.1,
    (finishEffects_same _ _ _).2.2⟩

/-! ## Functions that set or grow a word -/

/-- RFC 9293 section 3.10.7.2 and RFC 5681 section 3.1: the SYN sets the
threshold to the largest window and zeroes the counts, and the queue holds
the SYN alone, sent once. -/
theorem startSyn_grows (t : Tcb) (iss : Int) (passive : Bool) :
    t.Grows 0 (startSyn t iss passive).1 := by
  intro b hb h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, -, -, -, -, -, d, -⟩ := h
  have lw : largestWindow < 2 ^ 42 := by unfold largestWindow; norm_num
  unfold startSyn Tcb.WordsBelow
  dsimp only
  refine ⟨c1, by omega, by omega, by omega, by omega, by omega, d, fun x hx => ?_⟩
  simp only [List.head?_cons, Option.some.injEq] at hx
  subst hx
  show 1 < b
  omega

/-- RFC 9293 sections 3.6 and 3.10.4: the FIN goes last in the queue, sent
once. -/
theorem sendFin_grows (t : Tcb) : t.Grows 0 (sendFin t).1 := by
  unfold sendFin
  split
  · exact Tcb.Grows.of_append (Congestion.below_same rfl) rfl _ rfl
      (fun s m => by simp only [List.mem_singleton] at m; subst m; rfl)
  · exact (Tcb.WordsSame.refl t).grows

theorem idleRestart_mss (c : Congestion) (ch : Choice) (idle rto : Nat) :
    (idleRestart c ch idle rto).mss = c.mss := by
  unfold idleRestart
  split <;> rfl

/-- RFC 9293 section 3.8.6.2.1 and RFC 5681 section 3.2: one segment of a
send, from the TCB after the idle restart, adds at most one MSS (the most
`mayDispatch` lets one segment carry) to the octets sent by limited
transmit and appends one entry sent once; the FIN after it appends another. -/
theorem dispatchSend_grows (u : Tcb) (count : Nat) (may : mayDispatch u count)
    (mss : u.congestion.mss ≤ 65535) :
    u.Grows 1 (sendFin { u with
      sndNext := u.sndNext + count, unsent := u.unsent.drop count, lastSentAt := u.now,
      outstanding := u.outstanding ++ [{
        start := u.sndNext, data := u.unsent.take count,
        psh := decide (count = u.unsent.length), firstSentAt := u.now, sentAt := u.now }],
      congestion := { u.congestion with
        limitedSent := u.congestion.limitedSent + beyondCwnd u count },
      timing := u.timing.or (some ⟨u.sndNext, u.sndNext + count, u.now⟩) }).1 := by
  have hc : count ≤ 65535 := by
    have := may.2.2.1
    have := SendShort.payloadLimit_le u
    omega
  have hb : beyondCwnd u count ≤ 65535 := by
    unfold beyondCwnd
    omega
  refine (Tcb.Grows.trans (m := 1) (n := 0) ?_ (sendFin_grows _)).mono (by norm_num)
  refine Tcb.Grows.of_append (fun b _ hc' => ?_) rfl _ rfl
    (fun s m => by simp only [List.mem_singleton] at m; subst m; rfl)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- RFC 9293 section 3.8.6.2.1 and RFC 5681 sections 3.2 and 4.1: a send
lowers cwnd at most (the idle restart), then sends one segment
(`dispatchSend_grows`) or only the FIN. -/
theorem dispatch_grows (t : Tcb) (c : Choice) (count : Nat) (mss : t.congestion.mss ≤ 65535) :
    t.Grows 1 (dispatch t c count).1 := by
  have r : t.Grows 0 (restarted t c) := restarted_grows t c
  have rm : (restarted t c).congestion.mss = t.congestion.mss :=
    idleRestart_mss t.congestion c _ _
  unfold dispatch
  dsimp only
  split
  · rename_i h
    exact r.then (dispatchSend_grows (restarted t c) count h.2 (by rw [rm]; exact mss))
  · exact (sendFin_grows t).mono (Nat.zero_le _)

theorem retransmitHead_congestion (t : Tcb) : (retransmitHead t).1.congestion = t.congestion := by
  unfold retransmitHead
  dsimp only
  repeat' (first | rfl | split)

theorem ackAdvance_mss (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).congestion.mss = t.congestion.mss := by
  unfold ackAdvance newAck duplicateAck
  dsimp only
  repeat' (first | rfl | split)

theorem reactEcn_mss (before after : Tcb) (p : Segment) :
    (reactEcn before after p).congestion.mss = after.congestion.mss := by
  unfold reactEcn
  dsimp only
  repeat' (first | rfl | split)

theorem ackWindow_congestion (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).congestion = u.congestion := by
  unfold ackWindow
  split <;> rfl

theorem ackFin_congestion (t : Tcb) (ack : Int) (u : Tcb) :
    (ackFin t ack u).congestion = u.congestion := by
  unfold ackFin
  repeat' (first | rfl | split)

/-- `receiveAck` up to the retransmission and the send: `ackAdvance` and
`reactEcn` one step each, the window and the FIN none. -/
theorem ackDone_grows (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 2 (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) ∧
      (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))).congestion.mss
        ≤ 65535 := by
  have m1 := ackAdvance_mss t c p ack
  have g1 := ackAdvance_grows t c p ack small mss order
  have g2 := reactEcn_tcb_grows t (ackAdvance t c p ack) p small (by rw [m1]; exact mss)
  have g3 := ackWindow_grows t p ack (reactEcn t (ackAdvance t c p ack) p)
  have g4 := ackFin_grows t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))
  refine ⟨(((g1.trans g2).trans g3).trans g4).mono (by norm_num), ?_⟩
  rw [ackFin_congestion, ackWindow_congestion, reactEcn_mss, m1]
  exact mss

/-- RFC 9293 section 3.10.7.4, fifth step, and RFC 5681 section 3.2: an ACK
grows the words by at most four steps: `ackAdvance` and `reactEcn` one each,
the third duplicate's retransmission one, and the send after it one. -/
theorem receiveAck_grows (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (receiveAck t c p ack).1 := by
  obtain ⟨gu, mu⟩ := ackDone_grows t c p ack small mss order
  unfold receiveAck
  dsimp only
  generalize (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) = u at gu mu ⊢
  have gr := gu.trans (retransmitHead_grows u)
  have mr : (retransmitHead u).1.congestion.mss ≤ 65535 := by
    rw [retransmitHead_congestion]
    exact mu
  have dr : ∀ k, t.Grows 4 (dispatch (retransmitHead u).1 c k).1 := fun k =>
    (gr.trans (dispatch_grows _ c k mr)).mono (by norm_num)
  have du : ∀ k, t.Grows 4 (dispatch u c k).1 := fun k =>
    (gu.trans (dispatch_grows u c k mu)).mono (by norm_num)
  have rr : t.Grows 4 (retransmitHead u).1 := gr.mono (by norm_num)
  have uu : t.Grows 4 u := gu.mono (by norm_num)
  split_ifs
  all_goals first | exact dr _ | exact du _ | exact rr | exact uu

/-- The handshake's end keeps the send positions, the queue and the MSS. -/
theorem ackStart_keeps (t : Tcb) (c : Choice) (ack : Int) :
    (ackStart t c ack).sndNext = t.sndNext ∧ (ackStart t c ack).sndUna = t.sndUna ∧
      (ackStart t c ack).outstanding = t.outstanding ∧
      (ackStart t c ack).congestion.mss = t.congestion.mss := by
  unfold ackStart finishHandshake
  dsimp only
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)

/-- RFC 9293 section 3.10.7.4, fifth to eighth steps: an acceptable ACK
grows the words as `receiveAck` does; the handshake's end, the window, the
text and the acknowledgment grow none. -/
theorem completeAck_grows (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (completeAck t c p ack).1 := by
  have g0 := ackStart_grows t c ack mss
  have s0 := ackStart_keeps t c ack
  have started : ∀ u : Tcb, t.Grows 0 u → u.sndNext = t.sndNext → u.sndUna = t.sndUna →
      u.outstanding = t.outstanding → u.congestion.mss = t.congestion.mss →
      t.Grows 4 (acknowledge (receiveData (retainedData t ack (receiveAck u c p ack).1).1 p).1 c
        ((retainedData t ack (receiveAck u c p ack).1).2.2.join
          (receiveData (retainedData t ack (receiveAck u c p ack).1).1 p).2.2)).1 := by
    intro u gu n1 u1 o1 m1
    have ga := receiveAck_grows u c p ack (by rw [n1, u1]; exact small) (by rw [m1]; exact mss)
      (by rw [o1]; exact order)
    have gr := (retainedData_same t ack (receiveAck u c p ack).1).grows
    have gd := (receiveData_same (retainedData t ack (receiveAck u c p ack).1).1 p).grows
    have gw := (acknowledge_same (receiveData (retainedData t ack
      (receiveAck u c p ack).1).1 p).1 c
      ((retainedData t ack (receiveAck u c p ack).1).2.2.join
        (receiveData (retainedData t ack (receiveAck u c p ack).1).1 p).2.2)).grows
    exact (gu.then (((ga.trans gr).trans gd).trans gw)).mono (by norm_num)
  unfold completeAck
  dsimp only
  split
  · refine started _ ?_ s0.1 s0.2.1 s0.2.2.1 s0.2.2.2
    refine g0.then ?_
    exact (Tcb.WordsSame.refl _).grows
  · exact started _ g0 s0.1 s0.2.1 s0.2.2.1 s0.2.2.2

theorem receiveAccepted_grows (t : Tcb) (c : Choice) (p : Segment)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact (Tcb.WordsSame.refl t).up 4
  · split
    · exact (Tcb.WordsSame.refl t).up 4
    · exact (Tcb.WordsSame.refl t).up 4
    · exact completeAck_grows t c p _ small mss order

theorem updateRecent_sends (t : Tcb) (p : Segment) :
    (updateRecent t p).sndNext = t.sndNext ∧ (updateRecent t p).sndUna = t.sndUna := by
  unfold updateRecent
  repeat' (first | exact ⟨rfl, rfl⟩ | split)

theorem receiveSynchronized_grows (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (receiveSynchronized t c p ce).1 := by
  have r := updateRecent_same t p
  have rs := updateRecent_sends t p
  have accepted : ∀ u : Tcb, t.WordsSame u → u.sndNext = t.sndNext → u.sndUna = t.sndUna →
      t.Grows 4 (receiveAccepted u c (trimSyn t p)).1 := by
    intro u su n1 u1
    exact su.grows.then (receiveAccepted_grows u c (trimSyn t p) (by rw [n1, u1]; exact small)
      (by rw [su.1]; exact mss) (by rw [su.2.1]; exact order))
  unfold receiveSynchronized
  split
  · exact (Tcb.WordsSame.refl t).up 4
  split
  · exact (Tcb.WordsSame.refl t).up 4
  split
  · split
    · exact (receiveReset_grows t).mono (Nat.zero_le _)
    split
    · exact (challenge_same t).up 4
    · exact (Tcb.WordsSame.refl t).up 4
  split
  · exact (challenge_same t).up 4
  split
  · exact (Tcb.WordsSame.trans r (enterTimeWait_same _)).up 4
  split
  · exact (Tcb.WordsSame.refl t).up 4
  split
  · exact (returnToListen_grows t).mono (Nat.zero_le _)
  dsimp only
  split
  · refine accepted _ ?_ rs.1 rs.2
    exact r
  · exact accepted _ r rs.1 rs.2


/-- RFC 9293 section 3.10.7.3: the SYN,ACK in SYN-SENT. The sample keeps
the words, the queue is filtered (its head was sent at most as often as the
queue's, `Tcb.SentOrder`), the handshake's end sets cwnd to at most one
MSS, and the text grows nothing. -/
theorem synAck_grows (t u : Tcb) (c : Choice) (p : Segment) (a : Int) (gu : t.Grows 0 u)
    (ou : u.outstanding = t.outstanding) (mu : u.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (receiveData (finishHandshake { takeTimestampSample u p a with
        state := if u.closeQueued then .finWaitOne else .established,
        sndUna := a, sndWl2 := a, retainedSyn := none,
        outstanding := u.outstanding.filter (fun s => decide (a < s.start + s.length)) } c) p).1 := by
  have ts := takeTimestampSample_same u p a
  have gv : t.Grows 0 ({ takeTimestampSample u p a with
      state := if u.closeQueued then .finWaitOne else .established,
      sndUna := a, sndWl2 := a, retainedSyn := none,
      outstanding := u.outstanding.filter (fun s => decide (a < s.start + s.length)) } : Tcb) := by
    intro b hb h
    have h1 := gu b hb h
    rw [Nat.zero_mul, Nat.add_zero] at h1 ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, d, -⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, hh⟩ := h
    unfold Tcb.WordsBelow
    dsimp only
    rw [ts.1, ts.2.2]
    refine ⟨c1, c2, c3, c4, c5, c6, d, fun x hx => ?_⟩
    rw [ou] at hx
    obtain ⟨y, hy, le⟩ := head_filter_le _ _ order x hx
    have := hh y hy
    omega
  have mv : ({ takeTimestampSample u p a with
      state := if u.closeQueued then .finWaitOne else .established,
      sndUna := a, sndWl2 := a, retainedSyn := none,
      outstanding := u.outstanding.filter (fun s => decide (a < s.start + s.length)) } :
        Tcb).congestion.mss ≤ 65535 := by
    show (takeTimestampSample u p a).congestion.mss ≤ 65535
    rw [ts.1]
    exact mu
  exact ((gv.then (finishHandshake_grows _ c mv)).then (receiveData_same _ p).grows).mono
    (Nat.zero_le _)

/-- RFC 9293 sections 3.10.7.1 to 3.10.7.4: one arriving segment grows the
words by at most four steps: a SYN sets them (`negotiate`, `startSyn`), a
SYN,ACK in SYN-SENT ends the handshake, and in a synchronized state the ACK
grows them (`receiveSynchronized_grows`). -/
theorem receiveSegment_grows (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41) (mss : t.congestion.mss ≤ 65535)
    (order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)) :
    t.Grows 4 (receiveSegment t c p iss ce).1 := by
  have keep : t.Grows 4 t := (Tcb.WordsSame.refl t).up 4
  have pmss := effectiveMss_word p.mss t.ipv6 t.pathMtu t.ipOptionBytes
    (if t.timestampsEnabled && p.timestamps.isSome then 12 else 0) (segment_mss_word p)
  have syn : ∀ u : Tcb, t.Grows 0 u → t.Grows 4 (startSyn u iss true).1 := fun u g =>
    (g.then (startSyn_grows u iss true)).mono (Nat.zero_le _)
  unfold receiveSegment
  split
  · split
    · dsimp only
      refine syn _ ?_
      refine (flush_grows t .listen).then ?_
      exact negotiate_grows _ c p
    · exact keep
  split
  · exact keep
  · exact keep
  · split
    · exact keep
    split
    · exact keep
    split
    · refine syn _ ?_
      exact negotiate_grows t c p
    · exact keep
  · dsimp only
    split
    · exact keep
    split
    · split
      · exact (flush_grows t _).mono (Nat.zero_le _)
      · exact keep
    split
    · split
      · refine Tcb.Grows.mono (m := 1) ?_ (by norm_num)
        refine Tcb.Grows.then ?_ (retransmitHead_grows _)
        exact negotiate_grows t c p
      · rename_i a _
        split
        · refine synAck_grows t _ c p a ?_ ?_ ?_ order
          · exact negotiate_grows t c p
          · rfl
          · exact pmss
        · exact keep
    · exact keep
  · exact receiveSynchronized_grows t c p ce small mss order

/-- A function that keeps the congestion words and the delivered count and
keeps the head entry's count, as the timeout's mark on the head entry does,
grows nothing. -/
theorem markHead_grows (u w : Tcb) (cong : w.congestion = u.congestion)
    (delivered : w.delivered = u.delivered)
    (head : ∀ x, w.outstanding.head? = some x →
      ∃ y, u.outstanding.head? = some y ∧ x.transmissions = y.transmissions) :
    u.Grows 0 w := by
  intro b _ h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  unfold Tcb.WordsBelow
  rw [cong, delivered]
  refine ⟨c1, c2, c3, c4, c5, c6, d, fun x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := head x hx
  rw [e]
  exact hh y hy

/-- RFC 5681 section 3.1, equation (4): a threshold from a flight below
`2^41` is below `2^41`. -/
theorem chosenThreshold_small (ch : Choice) (flight mss : Nat) (small : flight < 2 ^ 41)
    (hm : mss ≤ 65535) : chosenThreshold ch flight mss < 2 ^ 41 := by
  have q : lossThreshold flight mss < 2 ^ 41 := by
    unfold lossThreshold
    omega
  exact Nat.lt_of_le_of_lt (pick_le _ _ _) q

theorem retransmitHead_delivered (t : Tcb) : (retransmitHead t).1.delivered = t.delivered := by
  unfold retransmitHead
  dsimp only
  repeat' (first | rfl | split)

/-- RFC 9293 section 3.8.6: a retransmission's head entry was sent at most
once more than the queue's head before it. -/
theorem retransmitHead_headLe (t : Tcb) : t.HeadLe 1 (retransmitHead t).1 := by
  intro x hx
  unfold retransmitHead at hx
  split at hx
  · exact ⟨x, hx, by omega⟩
  · rename_i s rest hs
    dsimp only at hx
    split_ifs at hx <;> first
      | exact ⟨x, hx, by omega⟩
      | (have e := Option.some.inj hx
         subst e
         exact ⟨s, by rw [hs]; rfl, Nat.le_refl _⟩)

theorem retransmitHead_head (t : Tcb) (s : Sent) (rest : List Sent)
    (e : (retransmitHead t).1.outstanding = s :: rest) :
    ∃ y, t.outstanding.head? = some y ∧ s.transmissions ≤ y.transmissions + 1 :=
  retransmitHead_headLe t s (by rw [e]; rfl)

/-- RFC 9293 section 3.8.6.1: a zero-window probe appends one entry, sent
once. -/
theorem zeroWindowProbe_grows (t : Tcb) : t.Grows 0 (zeroWindowProbe t).1 := by
  unfold zeroWindowProbe
  split
  · exact (Tcb.WordsSame.refl t).grows
  · dsimp only
    exact Tcb.Grows.of_append (Congestion.below_same rfl) rfl _ rfl
      (fun s m => by simp only [List.mem_singleton] at m; subst m; rfl)

theorem sendKeepAlive_grows (t : Tcb) (c : Choice) : t.Grows 0 (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact flush_grows t _
  · exact (Tcb.WordsSame.refl t).grows

/-- RFC 9293 sections 3.8.3 and 3.10.8 and RFC 6298 section 5: a poll grows
the words by at most one step: the timeout's retransmission, or the
override's send. -/
theorem poll_grows (t : Tcb) (c : Choice) (small : (t.sndNext - t.sndUna).toNat < 2 ^ 41)
    (mss : t.congestion.mss ≤ 65535) : t.Grows 1 (poll t c).1 := by
  have keep : t.Grows 1 t := (Tcb.WordsSame.refl t).up 1
  have flushed : ∀ s, t.Grows 1 (flush t s) := fun s => (flush_grows t s).mono (Nat.zero_le _)
  rw [poll]
  by_cases h1 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact flushed _
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  by_cases h2 : due t.now t.applicationDeadline
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
    exact flushed _
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
  by_cases h3 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
    exact flushed _
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
  by_cases h4 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
    exact flushed _
  rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
  by_cases h5 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h5)]
    dsimp only
    intro b hb h
    obtain ⟨-, c2, -, -, -, -, d, hh⟩ := h
    have one := pick_le c.oneSegment 1 t.congestion.mss
    have th := chosenThreshold_small c _ t.congestion.mss small mss
    unfold Tcb.WordsBelow
    dsimp only
    rw [retransmitHead_congestion, retransmitHead_delivered]
    dsimp only
    simp only [congestionTimeout]
    refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega, fun x hx => ?_⟩
    · split
      · omega
      · omega
    · split at hx
      · simp at hx
      · rename_i s rest e
        simp only [List.head?_cons, Option.some.injEq] at hx
        obtain ⟨y, hy, le⟩ := retransmitHead_head _ s rest e
        have := hh y hy
        rw [← hx]
        dsimp only
        omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h5)]
  by_cases h6 : due t.now t.ackDue
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]
    exact keep
  rw [ite_eq_right_of_eq_false _ _ (eq_false h6)]
  by_cases h7 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h7)]
    exact (zeroWindowProbe_grows t).mono (Nat.zero_le _)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h7)]
  by_cases h8 : due t.now t.overrideAt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h8)]
    dsimp only
    have rm : (restarted t c).congestion.mss = t.congestion.mss :=
      idleRestart_mss t.congestion c _ _
    exact (restarted_grows t c).then (dispatch_grows (restarted t c) c _ (by rw [rm]; exact mss))
  rw [ite_eq_right_of_eq_false _ _ (eq_false h8)]
  by_cases h9 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h9)]
    exact (sendKeepAlive_grows t c).mono (Nat.zero_le _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h9)]
    exact keep

/-- RFC 9293 section 3.10.3: a delivery adds at most the ready octets to
the delivered count. -/
theorem deliver_grows (t : Tcb) (ready : t.ready.length < 2 ^ 42) : t.Grows 1 (deliver t).1 := by
  unfold deliver
  dsimp only
  split
  · split
    · exact (Tcb.WordsSame.refl t).up 1
    · exact (Tcb.WordsSame.refl t).up 1
  · intro b _ h
    obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
    have take := List.length_take_le (min t.deliveryLimit.toNat t.ready.length) t.ready
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
    any_goals (dsimp only; omega)
    have := hh x hx
    omega

/-- RFC 1191 and RFC 8201: the probe's TCB keeps the path, the MSS and the
smaller cwnd, and marks the probe; no count changes. -/
theorem probeMark_grows (t s v : Tcb) (mtu : Nat)
    (out : v.outstanding = s.outstanding.map (fun e =>
      if t.sndNext = e.start ∧ ¬e.data.isEmpty then { e with probeMtu := some mtu } else e))
    (cong : v.congestion = { s.congestion with
      mss := t.congestion.mss, cwnd := min t.congestion.cwnd s.congestion.cwnd })
    (delivered : v.delivered = s.delivered) : s.Grows 0 v := by
  intro b _ h
  rw [Nat.zero_mul, Nat.add_zero]
  obtain ⟨c1, c2, c3, c4, c5, c6, d, hh⟩ := h
  have := Nat.min_le_right t.congestion.cwnd s.congestion.cwnd
  unfold Tcb.WordsBelow
  rw [cong, out, delivered]
  refine ⟨by dsimp only; omega, c2, c3, c4, c5, c6, d, fun x hx => ?_⟩
  rw [List.head?_map] at hx
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp hx
  have := hh y hy
  rw [← e]
  split <;> exact this

/-! ## One step -/

/-- What `step_grows` reads of the TCB a step starts from: the flight below
`2^41`, the ready text below `2^42`, the MSS word and the queue ordered by
its counts. -/
structure Tcb.StepSized (t : Tcb) : Prop where
  flight : (t.sndNext - t.sndUna).toNat < 2 ^ 41
  ready : t.ready.length < 2 ^ 42
  mss : t.MssWord
  order : t.outstanding.Pairwise (fun a b => b.transmissions ≤ a.transmissions)

/-- A function after one that keeps the words grows what the second grows. -/
theorem Tcb.Grows.edit {t u v : Tcb} {n : Nat} (h : t.WordsSame u) (g : u.Grows n v) :
    t.Grows n v :=
  h.grows.then g

/-- RFC 9293 sections 3.10.1 to 3.10.8: the core of any event grows the
words by at most four steps. -/
theorem stepCore_grows (t : Tcb) (c : Choice) (ev : Event) (h : t.StepSized) :
    t.Grows 4 (stepCore t c ev).1 := by
  have z : ∀ {u : Tcb}, t.Grows 0 u → t.Grows 4 u := fun g => g.mono (Nat.zero_le _)
  cases ev
  case activeOpen iss broadcast =>
    dsimp only [stepCore, quiet]
    split
    · exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
    split
    · exact z (startSyn_grows t iss false)
    · exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
  case accept iss =>
    dsimp only [stepCore]
    split
    · split
      · refine Tcb.Grows.edit ?_ (receiveSegment_grows _ c _ iss false ?_ ?_ ?_)
        · exact Tcb.WordsSame.refl _
        · exact h.flight
        · exact h.mss.1
        · exact h.order
      · exact z (flush_grows t _)
    · exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
  case reject =>
    dsimp only [stepCore, quiet]
    split
    · exact z (reject_grows t)
    · exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
  case deliver => exact (deliver_grows t h.ready).mono (by norm_num)
  case close =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact Tcb.WordsSame.up (by exact Tcb.WordsSame.refl _) 4
      | exact z (reject_grows t)
      | exact z (Tcb.Grows.edit (by exact Tcb.WordsSame.refl _) (sendFin_grows _))
      | split)
  case reset => exact z (abort_grows t)
  case segment a iss =>
    dsimp only [stepCore]
    split
    · have route : ∀ routed : Tcb, t.WordsSame routed → routed.sndNext = t.sndNext →
          routed.sndUna = t.sndUna → routed.peerMss = t.peerMss →
          t.Grows 4 (receiveSegment (updatePath routed routed.pathMtu) c a.segment iss a.ce).1 := by
        intro routed sr n1 u1 p1
        have m2 : (updatePath routed routed.pathMtu).congestion.mss ≤ 65535 := by
          unfold updatePath
          exact effectiveMss_word _ _ _ _ _ (by rw [p1]; exact h.mss.2)
        exact (sr.grows.then (updatePath_grows routed routed.pathMtu)).then
          (receiveSegment_grows (updatePath routed routed.pathMtu) c a.segment iss a.ce
            (by show (routed.sndNext - routed.sndUna).toNat < 2 ^ 41; rw [n1, u1]; exact h.flight)
            m2 (by show routed.outstanding.Pairwise _; rw [sr.2.1]; exact h.order))
      refine Tcb.Grows.trans (n := 0) ?_ (holdAcks_same _ _).grows
      split
      all_goals
        refine route _ ?_ ?_ ?_ ?_
        all_goals first | exact Tcb.WordsSame.refl _ | rfl
    · exact z (holdAcks_same a.more (t, [], false)).grows
  case finishBatch =>
    dsimp only [stepCore]
    exact z (holdAcks_same false (t, [], false)).grows
  case dispatch count => exact (dispatch_grows t c count h.mss.1).mono (by norm_num)
  case poll => exact (poll_grows t c h.flight h.mss.1).mono (by norm_num)
  case icmp e =>
    dsimp only [stepCore, quiet]
    unfold receiveIcmp
    dsimp only
    repeat' (first
      | exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
      | exact z (flush_grows t _)
      | split)
  case pathMtu mtu =>
    dsimp only [stepCore]
    split_ifs
    all_goals first
      | exact z (updatePath_grows t mtu)
      | exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
  case probePath mtu =>
    have m1 : (updatePath t mtu).congestion.mss ≤ 65535 := by
      unfold updatePath
      exact effectiveMss_word _ _ _ _ _ h.mss.2
    dsimp only [stepCore]
    split_ifs
    all_goals first
      | exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
      | (refine (((updatePath_grows t mtu).then
            (dispatch_grows _ c (payloadLimit (updatePath t mtu)) m1)).trans
          (probeMark_grows t _ _ mtu ?_ ?_ ?_)).mono (by norm_num)
         all_goals rfl)
  case illegalOptions =>
    dsimp only [stepCore, quiet]
    split
    · exact z (abort_grows t)
    · exact Tcb.WordsSame.up (Tcb.WordsSame.refl t) 4
  case recover => exact z (Tcb.Grows.of_empty rfl rfl rfl)
  all_goals
    dsimp only [stepCore]
    repeat' (first | exact Tcb.WordsSame.up (by exact Tcb.WordsSame.refl _) 4 | split)


/-- RFC 9293 sections 3.10.1 to 3.10.8: one step grows each counting word
by at most four steps of `2^42` (T0 07:44 ruling 5 (c)). -/
theorem step_grows (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.StepSized) :
    t.Grows 4 (step t c time ev).1 := by
  have ha : t.Grows 0 (advance t time) := (Tcb.WordsSame.refl t).grows
  have hs : (advance t time).StepSized := ⟨h.flight, h.ready, h.mss, h.order⟩
  have core : (advance t time).Grows 4 (if quietBlocked (advance t time) ev then
      (advance t time, [], false) else stepCore (advance t time) c ev).1 := by
    split
    · exact (Tcb.WordsSame.refl _).up 4
    · exact stepCore_grows _ c ev hs
  unfold step
  dsimp only
  exact ha.then ((core.trans (finalize_same _ _ _ _ _).grows).mono (by norm_num))

/-- The events that move no position (`Event.Still`), other than a
delivery, grow no word: each keeps the words or empties the queue. -/
theorem stepCore_still_grows (t : Tcb) (c : Choice) (ev : Event) (still : ev.Still = true)
    (notDeliver : ev ≠ .deliver) : t.Grows 0 (stepCore t c ev).1 := by
  cases ev <;> simp only [Event.Still, Bool.false_eq_true] at still
  case deliver => exact absurd rfl notDeliver
  case reject =>
    dsimp only [stepCore, quiet]
    split
    · exact reject_grows t
    · exact (Tcb.WordsSame.refl t).grows
  case reset => exact abort_grows t
  case finishBatch =>
    dsimp only [stepCore]
    exact (holdAcks_same false (t, [], false)).grows
  case icmp e =>
    dsimp only [stepCore, quiet]
    unfold receiveIcmp
    dsimp only
    repeat' (first | exact (Tcb.WordsSame.refl t).grows | exact flush_grows t _ | split)
  case pathMtu mtu =>
    dsimp only [stepCore]
    split_ifs
    all_goals first | exact updatePath_grows t mtu | exact (Tcb.WordsSame.refl t).grows
  case illegalOptions =>
    dsimp only [stepCore, quiet]
    split
    · exact abort_grows t
    · exact (Tcb.WordsSame.refl t).grows
  case recover => exact Tcb.Grows.of_empty rfl rfl rfl
  all_goals
    dsimp only [stepCore]
    repeat' (first | exact Tcb.WordsSame.grows (by exact Tcb.WordsSame.refl _) | split)

/-- A step of such an event grows no word. -/
theorem step_still_grows (t : Tcb) (c : Choice) (time : Tick) (ev : Event)
    (still : ev.Still = true) (notDeliver : ev ≠ .deliver) : t.Grows 0 (step t c time ev).1 := by
  have core : (advance t time).Grows 0 (if quietBlocked (advance t time) ev then
      (advance t time, [], false) else stepCore (advance t time) c ev).1 := by
    split
    · exact (Tcb.WordsSame.refl _).grows
    · exact stepCore_still_grows _ c ev still notDeliver
  have ha : t.Grows 0 (advance t time) := (Tcb.WordsSame.refl t).grows
  unfold step
  dsimp only
  exact ha.then ((core.trans (finalize_same _ _ _ _ _).grows).mono (by norm_num))

/-- RFC 9293 section 3.10.8: moving the clock grows no word. -/
theorem advance_grows (t : Tcb) (time : Tick) : t.Grows 0 (advance t time) :=
  (Tcb.WordsSame.refl t).grows

/-- RFC 9293 section 3.10.7.4: the end of a batch grows no word. -/
theorem step_finishBatch_same (t : Tcb) (c : Choice) (time : Tick) :
    t.WordsSame (step t c time .finishBatch).1 := by
  have e : step t c time .finishBatch = finalize (advance t time) c
      (holdAcks false (advance t time, [], false)).2.2
      (holdAcks false (advance t time, [], false)).1
      (holdAcks false (advance t time, [], false)).2.1 := rfl
  have a : t.WordsSame (advance t time) := Tcb.WordsSame.refl t
  rw [e]
  exact a.trans ((holdAcks_same false (advance t time, [], false)).trans (finalize_same _ _ _ _ _))

/-! ## The margin between two `Engine.Spent` tests -/

/-- The counting words within `n` events (`2^44` each, four steps of
`2^42`) past the margin a passing `Engine.Spent` test gives. -/
def Tcb.WordsWithin (n : Nat) (t : Tcb) : Prop :=
  t.WordsBelow (2 ^ 62 - 2 ^ 34 - 2 ^ 32 + n * 2 ^ 44)

theorem Tcb.WordsWithin.mono {t : Tcb} {m n : Nat} (h : t.WordsWithin m) (le : m ≤ n) :
    t.WordsWithin n :=
  Tcb.WordsBelow.mono h (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)

/-- Three events past the margin, the words are near their limit. -/
theorem Tcb.WordsWithin.near {t : Tcb} {n : Nat} (h : t.WordsWithin n) (few : n ≤ 3) :
    t.WordsNear := by
  have m : n * 2 ^ 44 ≤ 3 * 2 ^ 44 := Nat.mul_le_mul_right _ few
  exact Tcb.WordsBelow.mono h (by omega)

/-- One event moves the words one event further. -/
theorem Tcb.WordsWithin.grow {t u : Tcb} {n : Nat} (h : t.WordsWithin n) (g : t.Grows 4 u) :
    u.WordsWithin (n + 1) := by
  have k := g _ (by omega) h
  unfold Tcb.WordsWithin
  have e : 2 ^ 62 - 2 ^ 34 - 2 ^ 32 + n * 2 ^ 44 + 4 * 2 ^ 42 =
      2 ^ 62 - 2 ^ 34 - 2 ^ 32 + (n + 1) * 2 ^ 44 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [← e]
  exact k

/-- A function that grows no word keeps the margin. -/
theorem Tcb.WordsWithin.keep {t u : Tcb} {n : Nat} (h : t.WordsWithin n) (g : t.Grows 0 u) :
    u.WordsWithin n := by
  have k := g _ (by omega) h
  rwa [Nat.zero_mul, Nat.add_zero] at k

/-- At a passing `Engine.Spent` test the words are at the margin. -/
theorem Engine.wordsWithin_of_live {e : Engine} (live : ¬ e.Spent) (h : e.tcb.Carried) :
    e.tcb.WordsWithin 0 := by
  unfold Tcb.WordsWithin
  rw [Nat.zero_mul, Nat.add_zero]
  exact Engine.words_of_live live h

#print axioms flush_grows
#print axioms receiveData_same
#print axioms finalize_same
#print axioms startSyn_grows
#print axioms sendFin_grows
#print axioms dispatch_grows
#print axioms receiveAck_grows
#print axioms completeAck_grows
#print axioms receiveSynchronized_grows
#print axioms receiveSegment_grows
#print axioms poll_grows
#print axioms deliver_grows
#print axioms stepCore_grows
#print axioms step_grows
#print axioms Tcb.WordsWithin.grow
#print axioms Engine.wordsWithin_of_live

end TcpSpec
