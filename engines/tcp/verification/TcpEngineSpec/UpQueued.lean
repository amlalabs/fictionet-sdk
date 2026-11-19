import TcpEngineSpec.SendShort

/-!
# A send urgent pointer before ESTABLISHED lies in the queued text

`Tcb.UpQueued` (SendOutDef.lean, T0 07:44 ruling 2): in the five states
before ESTABLISHED a send urgent pointer lies between SND.NXT and the end
of the queued text. Every step keeps it.

Most functions move no part of it: they leave the pointer, SND.NXT and the
queued text as they were and enter none of the five states from outside
them, or they clear the pointer, or they leave the five states. `Keep t u`
says exactly that of a function from `t` to `u`, and it composes. Three
writers move it, each keeping it: the SEND call (stepCore's `.write`) sets
the pointer to SND.NXT plus the queued text, or lengthens the text under
it; `startSyn` moves the pointer and SND.NXT together (RFC 9293 section
3.8.5: the urgent mark belongs to the queued data); and the return to
LISTEN (`returnToListen`, section 3.10.7.4) changes none of the three and
starts in SYN-RECEIVED.
-/

namespace TcpSpec

set_option autoImplicit false

namespace UpQueued

/-- `u` comes from `t` with no new send urgent pointer before ESTABLISHED:
when `u` is before ESTABLISHED with a pointer, so was `t`, with the same
pointer, SND.NXT and queued text. -/
def Keep (t u : Tcb) : Prop :=
  beforeEstablished u.state = true → ∀ x, u.sndUp = some x →
    beforeEstablished t.state = true ∧ t.sndUp = some x ∧ u.sndNext = t.sndNext ∧
      u.unsent = t.unsent

theorem Keep.refl (t : Tcb) : Keep t t := fun h _ hx => ⟨h, hx, rfl, rfl⟩

theorem Keep.trans {t u v : Tcb} (a : Keep t u) (b : Keep u v) : Keep t v := by
  intro hv x hx
  obtain ⟨hu, ux, n1, s1⟩ := b hv x hx
  obtain ⟨ht, tx, n2, s2⟩ := a hu x ux
  exact ⟨ht, tx, n1.trans n2, s1.trans s2⟩

theorem Keep.queued {t u : Tcb} (h : t.UpQueued) (k : Keep t u) : u.UpQueued := by
  intro hu x hx
  obtain ⟨ht, tx, n, s⟩ := k hu x hx
  rw [n, s]
  exact h ht x tx

/-- The three fields kept (or the pointer dropped), and no entry into the
five states. -/
theorem Keep.of {t u : Tcb}
    (st : beforeEstablished u.state = true → beforeEstablished t.state = true)
    (up : ∀ x, u.sndUp = some x → t.sndUp = some x) (next : u.sndNext = t.sndNext)
    (unsent : u.unsent = t.unsent) : Keep t u :=
  fun hu x hx => ⟨st hu, up x hx, next, unsent⟩

/-- A field write that touches none of the four. -/
theorem Keep.same {t u : Tcb} (st : u.state = t.state) (up : u.sndUp = t.sndUp)
    (next : u.sndNext = t.sndNext) (unsent : u.unsent = t.unsent) : Keep t u :=
  Keep.of (fun h => by rw [← st]; exact h) (fun _ hx => by rw [← up]; exact hx) next unsent

/-- A move between two of the five states that keeps the other three. -/
theorem Keep.moved {t u : Tcb} (five : beforeEstablished t.state = true)
    (up : u.sndUp = t.sndUp) (next : u.sndNext = t.sndNext) (unsent : u.unsent = t.unsent) :
    Keep t u :=
  Keep.of (fun _ => five) (fun _ hx => by rw [← up]; exact hx) next unsent

/-- The pointer is gone. -/
theorem Keep.cleared {t u : Tcb} (up : u.sndUp = none) : Keep t u := by
  intro _ x hx
  rw [up] at hx
  cases hx

/-- `u` is past the five states. -/
theorem Keep.past {t u : Tcb} (st : beforeEstablished u.state = false) : Keep t u := by
  intro hu
  rw [st] at hu
  cases hu

/-- `Keep` with the four fields of `u` written by a field update that
reads them back unchanged. -/
macro "keep_same" : tactic => `(tactic| exact Keep.same rfl rfl rfl rfl)

/-- RFC 9293 section 3.10.2: the states that send queued text are past the
five. -/
theorem sending_past (t : Tcb) (h : sending t = true) : beforeEstablished t.state = false := by
  revert h
  unfold sending
  cases t.state <;> simp [beforeEstablished]

theorem filter_some {p : Int → Bool} {o : Option Int} {x : Int} (h : o.filter p = some x) :
    o = some x := by
  cases o with
  | none => simp [Option.filter] at h
  | some y =>
    simp only [Option.filter] at h
    split at h <;> simp_all

end UpQueued

open UpQueued

/-- Past the five states the form asks nothing. -/
theorem Tcb.UpQueued.of_past {t : Tcb} (h : beforeEstablished t.state = false) : t.UpQueued := by
  intro hb
  rw [h] at hb
  cases hb

/-! ## The functions that keep the four fields, clear the pointer or leave -/

theorem flush_upKeep (t : Tcb) (state : State) : Keep t (flush t state) := Keep.cleared rfl

/-- The return to LISTEN keeps the pointer, SND.NXT and the queued text,
so it keeps `Tcb.UpQueued` only from a state before ESTABLISHED (it is
called from SYN-RECEIVED): `returnToListen_upQueued_counterexample`. -/
theorem returnToListen_upKeep (t : Tcb) (five : beforeEstablished t.state = true) :
    Keep t (returnToListen t) :=
  Keep.moved five rfl rfl rfl

theorem enterTimeWait_upKeep (t : Tcb) : Keep t (enterTimeWait t) := Keep.past rfl

theorem negotiate_upKeep (t : Tcb) (c : Choice) (p : Segment) : Keep t (negotiate t c p) := by
  keep_same

theorem updateRecent_upKeep (t : Tcb) (p : Segment) : Keep t (updateRecent t p) := by
  unfold updateRecent
  repeat' (first | exact Keep.refl t | split)

theorem receiveText_upKeep (t : Tcb) (p : Segment) : Keep t (receiveText t p).1 := by
  unfold receiveText
  repeat' (first | exact Keep.refl t | split)

theorem settleFin_upKeep (t : Tcb) : Keep t (settleFin t) := by
  unfold settleFin
  split
  · exact enterTimeWait_upKeep t
  · exact Keep.refl t

theorem takeFin_upKeep (t : Tcb) : Keep t (takeFin t) := by
  unfold takeFin
  refine Keep.trans ?_ (settleFin_upKeep _)
  apply Keep.of
  · dsimp only
    cases t.state <;> simp [beforeEstablished]
  · intro _ hx
    exact hx
  · rfl
  · rfl

theorem receiveFin_upKeep (t : Tcb) (p : Segment) : Keep t (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact Keep.refl t
    | exact takeFin_upKeep t
    | exact enterTimeWait_upKeep t
    | split)

theorem receiveUrgent_upKeep (t : Tcb) (p : Segment) : Keep t (receiveUrgent t p).1 := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  keep_same

theorem receiveData_upKeep (t : Tcb) (p : Segment) : Keep t (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  refine Keep.trans ?_ (receiveFin_upKeep _ p)
  refine Keep.trans ?_ (receiveText_upKeep _ p)
  refine Keep.trans (receiveUrgent_upKeep t p) ?_
  repeat' (first | exact Keep.refl _ | split)

theorem acknowledge_upKeep (t : Tcb) (c : Choice) (need : AckNeed) :
    Keep t (acknowledge t c need).1 := by
  unfold acknowledge
  repeat' (first | exact Keep.refl t | split)

theorem challenge_upKeep (t : Tcb) : Keep t (challenge t).1 := by
  unfold challenge
  dsimp only
  repeat' (first | exact Keep.refl t | split)

theorem takeTimestampSample_upKeep (t : Tcb) (p : Segment) (ack : Int) :
    Keep t (takeTimestampSample t p ack) := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  keep_same

theorem finishHandshake_upKeep (t : Tcb) (c : Choice) : Keep t (finishHandshake t c) := by
  unfold finishHandshake
  split
  · keep_same
  · exact Keep.refl t

theorem retransmitHead_upKeep (t : Tcb) : Keep t (retransmitHead t).1 := by
  unfold retransmitHead
  split
  · exact Keep.refl t
  · dsimp only
    split_ifs <;> exact Keep.refl t

/-- An acknowledgment keeps a pointer it does not cover and drops one it
covers. -/
theorem ackAdvance_upKeep (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keep t (ackAdvance t c p ack) := by
  unfold ackAdvance
  dsimp only
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  split_ifs <;> first
    | keep_same
    | exact Keep.of (fun h => h) (fun _ hx => filter_some hx) rfl rfl

theorem ackWindow_upKeep (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Keep u (ackWindow t p ack u) := by
  unfold ackWindow
  split
  · keep_same
  · exact Keep.refl u

theorem ackFin_upKeep (t : Tcb) (ack : Int) (u : Tcb) : Keep u (ackFin t ack u) := by
  unfold ackFin
  repeat' (first
    | exact Keep.refl u
    | exact Keep.past rfl
    | exact flush_upKeep u .closed
    | split)

theorem reactEcn_upKeep (before after : Tcb) (p : Segment) :
    Keep after (reactEcn before after p) := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact Keep.refl after | split)

/-- The FIN leaves for FIN-WAIT-1, CLOSING or LAST-ACK. -/
theorem sendFin_upKeep (t : Tcb) : Keep t (sendFin t).1 := by
  unfold sendFin
  split
  · apply Keep.past
    dsimp only
    split_ifs <;> rfl
  · exact Keep.refl t

/-- A send of text runs only in a state past the five. -/
theorem dispatch_upKeep (t : Tcb) (c : Choice) (count : Nat) : Keep t (dispatch t c count).1 := by
  unfold dispatch
  dsimp only
  split
  · rename_i h
    refine Keep.trans ?_ (sendFin_upKeep _)
    exact Keep.past (sending_past _ h.1)
  · exact sendFin_upKeep t

theorem receiveAck_upKeep (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keep t (receiveAck t c p ack).1 := by
  have hu := (((ackAdvance_upKeep t c p ack).trans (reactEcn_upKeep t _ p)).trans
    (ackWindow_upKeep t p ack _)).trans (ackFin_upKeep t ack _)
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact hu.trans (retransmitHead_upKeep _) |
    exact hu.trans (dispatch_upKeep _ _ _) |
    exact (hu.trans (retransmitHead_upKeep _)).trans (dispatch_upKeep _ _ _) | split)

/-- A passive SYN-RECEIVED returns to LISTEN; every other reset flushes. -/
theorem receiveReset_upKeep (t : Tcb) : Keep t (receiveReset t).1 := by
  unfold receiveReset
  split
  · rename_i h
    exact returnToListen_upKeep t (by rw [h.1]; rfl)
  · repeat' (first | exact flush_upKeep t .closed | split)

theorem ackStart_upKeep (t : Tcb) (c : Choice) (ack : Int) : Keep t (ackStart t c ack) := by
  unfold ackStart
  dsimp only
  split_ifs <;> first
    | exact Keep.refl t
    | exact finishHandshake_upKeep t c
    | exact Keep.past rfl
    | exact Keep.trans (by exact Keep.past rfl) (finishHandshake_upKeep _ c)

theorem retainedData_upKeep (t : Tcb) (ack : Int) (u : Tcb) : Keep u (retainedData t ack u).1 := by
  unfold retainedData
  repeat' (first
    | exact Keep.refl u
    | exact Keep.trans (by keep_same) (receiveData_upKeep _ _)
    | split)

theorem completeAck_upKeep (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Keep t (completeAck t c p ack).1 := by
  unfold completeAck
  dsimp only
  refine Keep.trans ?_ (acknowledge_upKeep _ c _)
  refine Keep.trans ?_ (receiveData_upKeep _ p)
  refine Keep.trans ?_ (retainedData_upKeep t ack _)
  refine Keep.trans ?_ (receiveAck_upKeep _ c p ack)
  split
  · exact Keep.trans (ackStart_upKeep t c ack) (by keep_same)
  · exact ackStart_upKeep t c ack

theorem receiveAccepted_upKeep (t : Tcb) (c : Choice) (p : Segment) :
    Keep t (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  repeat' (first | exact Keep.refl t | exact completeAck_upKeep t c p _ | split)

/-- The return to LISTEN here needs a SYN in a passive SYN-RECEIVED: any
other SYN draws a challenge ACK first. -/
theorem receiveSynchronized_upKeep (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    Keep t (receiveSynchronized t c p ce).1 := by
  unfold receiveSynchronized
  dsimp only [quiet]
  split
  · exact Keep.refl t
  split
  · exact Keep.refl t
  split
  · repeat' (first
      | exact Keep.refl t
      | exact receiveReset_upKeep t
      | exact challenge_upKeep t
      | split)
  split
  · exact challenge_upKeep t
  rename_i hsyn
  split
  · exact Keep.past rfl
  split
  · exact Keep.refl t
  split
  · rename_i hin
    have hs : t.state = .synReceived := by
      by_contra hne
      exact hsyn ⟨hin.1, fun h => hne h.1⟩
    exact returnToListen_upKeep t (by rw [hs]; rfl)
  · refine Keep.trans ?_ (receiveAccepted_upKeep _ c _)
    split
    · exact Keep.trans (updateRecent_upKeep t p) (by keep_same)
    · exact updateRecent_upKeep t p

theorem reject_upKeep (t : Tcb) : Keep t (reject t).1 := flush_upKeep t .closed

theorem abort_upKeep (t : Tcb) : Keep t (abort t).1 := by
  unfold abort
  repeat' (first | exact Keep.refl t | exact flush_upKeep t .closed | split)

theorem deliver_upKeep (t : Tcb) : Keep t (deliver t).1 := by
  unfold deliver
  dsimp only
  repeat' (first | exact Keep.refl t | split)

/-- A persist probe runs only while text may be sent, past the five
states; on its own, in CLOSED, it can send queued urgent text without the
pointer moving (`zeroWindowProbe_upQueued_counterexample`). -/
theorem zeroWindowProbe_upKeep (t : Tcb) (active : sending t = true) :
    Keep t (zeroWindowProbe t).1 := by
  apply Keep.past
  have h := sending_past t active
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_upKeep (t : Tcb) (c : Choice) : Keep t (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact flush_upKeep t .closed
  · keep_same

theorem persisting_sending (t : Tcb) (h : persisting t = true) : sending t = true := by
  unfold persisting at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem poll_upKeep (t : Tcb) (c : Choice) : Keep t (poll t c).1 := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_upKeep t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_upKeep t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_upKeep t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_upKeep t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    -- The timer's field writes read the four back unchanged around the
    -- retransmission.
    exact fun hb x hx => retransmitHead_upKeep _ hb x hx
  simp only [h4, ↓reduceIte]
  by_cases h5 : due t.now t.ackDue = true
  · simp only [h5, ↓reduceIte]
    exact Keep.refl t
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : persisting t = true ∧ due t.now t.probeAt = true
  · simp only [h6, and_self, ↓reduceIte]
    exact zeroWindowProbe_upKeep t (persisting_sending t h6.1)
  simp only [h6, ↓reduceIte]
  repeat' (first
    | exact Keep.refl t
    | exact sendKeepAlive_upKeep t c
    | exact fun hb x hx => dispatch_upKeep _ c _ hb x hx
    | split)

theorem receiveIcmp_upKeep (t : Tcb) (e : IcmpError) : Keep t (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact Keep.refl t | exact flush_upKeep t .closed | split)

theorem updatePath_upKeep (t : Tcb) (mtu : Nat) : Keep t (updatePath t mtu) := by
  keep_same

theorem holdAcks_upKeep (more : Bool) (r : Tcb × List Effect × Bool) :
    Keep r.1 (holdAcks more r).1 := by
  unfold holdAcks
  split <;> keep_same

theorem finishEffects_upKeep (before t : Tcb) (effects : List Effect) :
    Keep t (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => Keep t acc.1)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact Keep.refl t

theorem finalize_upKeep (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : Keep after (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  exact fun hb x hx => finishEffects_upKeep before _ _ hb x hx

theorem advance_upKeep (t : Tcb) (time : Tick) : Keep t (advance t time) := by
  keep_same

/-! ## The writers that move it -/

/-- RFC 9293 section 3.8.5 and `startSyn`: the SYN takes the position
before the queued text, and the pointer keeps its offset from SND.NXT. -/
theorem startSyn_upQueued (t : Tcb) (iss : Int) (passive : Bool) (h : t.UpQueued)
    (five : beforeEstablished t.state = true) : (startSyn t iss passive).1.UpQueued := by
  intro _ x hx
  simp only [startSyn, Option.map_eq_some_iff] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  have := h five a ha
  omega

/-- A SYN with no send urgent pointer has none. -/
theorem startSyn_upKeep (t : Tcb) (iss : Int) (passive : Bool) (none : t.sndUp = none) :
    Keep t (startSyn t iss passive).1 :=
  Keep.cleared (by simp [startSyn, none])

theorem receiveSegment_upQueued (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.UpQueued) : (receiveSegment t c p iss ce).1.UpQueued := by
  unfold receiveSegment
  dsimp only [quiet]
  split
  · split
    · exact Keep.queued h (Keep.cleared rfl)
    · exact h
  split
  · exact h
  · exact h
  · rename_i hl
    split
    · exact h
    split
    · exact h
    split
    · refine startSyn_upQueued _ iss true (Keep.queued h (by keep_same)) ?_
      show beforeEstablished t.state = true
      rw [hl]; rfl
    · exact h
  · rename_i hs
    split
    · exact h
    split
    · split
      · exact Keep.queued h (flush_upKeep t .closed)
      · exact h
    split
    · split
      · refine Keep.queued h (Keep.trans ?_ (retransmitHead_upKeep _))
        exact Keep.moved (by rw [hs]; rfl) rfl rfl rfl
      · split
        · refine Keep.queued h (Keep.trans ?_ (receiveData_upKeep _ p))
          refine Keep.trans ?_ (finishHandshake_upKeep _ c)
          apply Keep.past
          dsimp only
          split <;> rfl
        · exact h
    · exact h
  · exact Keep.queued h (receiveSynchronized_upKeep t c p ce)

/-- The SEND call: an urgent SEND points at the end of the queued text,
with the new text included; any other SEND lengthens the text under the
pointer. A zero-length urgent SEND is refused. -/
theorem stepCore_upQueued (t : Tcb) (c : Choice) (e : Event) (h : t.UpQueued) :
    (stepCore t c e).1.UpQueued := by
  cases e with
  | activeOpen iss b =>
    dsimp only [stepCore, quiet]
    split
    · exact h
    split
    · rename_i hs
      exact startSyn_upQueued t iss false h (by rcases hs with hs | hs <;> rw [hs] <;> rfl)
    · exact h
  | passiveOpen =>
    dsimp only [stepCore]
    split
    · rename_i hs
      exact Keep.queued h (Keep.moved (by rw [hs]; rfl) rfl rfl rfl)
    · exact h
  | request syn wait =>
    dsimp only [stepCore]
    split
    · rename_i hs
      exact Keep.queued h (Keep.moved (by rw [hs.1]; rfl) rfl rfl rfl)
    · exact h
  | accept iss =>
    dsimp only [stepCore]
    split
    · rename_i hs
      split
      · apply receiveSegment_upQueued
        exact Keep.queued h (Keep.moved (by rw [hs]; rfl) rfl rfl rfl)
      · exact Keep.queued h (flush_upKeep t .closed)
    · exact h
  | write span urgent =>
    dsimp only [stepCore]
    split
    · exact h
    split
    · split
      · exact h
      split
      · intro hb x hx
        dsimp only at hb hx ⊢
        split at hx
        · cases hx
          omega
        · exact h hb x hx
      split
      · intro hb x hx
        dsimp only at hb hx ⊢
        simp only [List.length_append, Nat.cast_add]
        split at hx
        · cases hx
          omega
        · have := h hb x hx
          omega
      · exact h
    · exact h
  | segment a iss =>
    dsimp only [stepCore]
    split
    · refine Keep.queued ?_ (holdAcks_upKeep _ _)
      show ({ (receiveSegment _ c a.segment iss a.ce).1 with
        lastReceived := t.now, keepProbes := 0, keepAt := none }).UpQueued
      refine receiveSegment_upQueued _ c a.segment iss a.ce (Keep.queued h ?_)
      refine Keep.trans ?_ (updatePath_upKeep _ _)
      split
      · keep_same
      · exact Keep.refl t
    · exact Keep.queued h (holdAcks_upKeep _ (t, [], false))
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed, and_self, ↓reduceIte]
      refine Keep.queued h ?_
      exact fun hb x hx => ((updatePath_upKeep t mtu).trans (dispatch_upKeep _ c _)) hb x hx
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact Keep.queued h (Keep.cleared rfl)
      | exact Keep.queued h (abort_upKeep t)
      | exact Keep.queued h (deliver_upKeep t)
      | exact Keep.queued h (dispatch_upKeep t c _)
      | exact Keep.queued h (poll_upKeep t c)
      | exact Keep.queued h (receiveIcmp_upKeep t _)
      | exact Keep.queued h (Keep.trans (by keep_same) (sendFin_upKeep _))
      | exact Keep.queued h (Keep.trans (by exact Keep.past rfl) (sendFin_upKeep _))
      | split)

theorem step_upQueued (t : Tcb) (c : Choice) (time : Tick) (e : Event) (h : t.UpQueued) :
    (step t c time e).1.UpQueued := by
  unfold step
  dsimp only
  refine Keep.queued ?_ (finalize_upKeep _ c _ _ _)
  have h0 := Keep.queued h (advance_upKeep t time)
  split
  · exact h0
  · exact stepCore_upQueued _ c e h0

theorem initial_upQueued (config : Tcb) (recovery : Bool) :
    (initial config recovery).UpQueued := by
  simp [Tcb.UpQueued, initial]

/-! ## The premises, function by function -/

/-- The return to LISTEN from a state past the five carries a pointer the
form does not bound: `returnToListen_upKeep` needs a state before
ESTABLISHED. -/
theorem returnToListen_upQueued_counterexample :
    let t : Tcb := { state := .established, sndUp := some (-1) }
    t.UpQueued ∧ ¬(returnToListen t).UpQueued := by
  dsimp only
  constructor
  · simp [Tcb.UpQueued, beforeEstablished]
  · intro h
    have bad := h rfl (-1) rfl
    change (0 : Int) ≤ -1 ∧ _ at bad
    omega

/-- A persist probe on its own in CLOSED sends queued urgent text:
`zeroWindowProbe_upKeep` needs a state that sends text. -/
theorem zeroWindowProbe_upQueued_counterexample :
    let t : Tcb := { sndUp := some 0, unsent := [0] }
    t.UpQueued ∧ ¬(zeroWindowProbe t).1.UpQueued := by
  dsimp only
  constructor
  · norm_num [Tcb.UpQueued, beforeEstablished]
  · intro h
    have bad := h rfl 0 rfl
    change (1 : Int) ≤ 0 ∧ _ at bad
    omega

#print axioms returnToListen_upKeep
#print axioms receiveSynchronized_upKeep
#print axioms poll_upKeep
#print axioms startSyn_upQueued
#print axioms receiveSegment_upQueued
#print axioms stepCore_upQueued
#print axioms step_upQueued
#print axioms initial_upQueued
#print axioms returnToListen_upQueued_counterexample
#print axioms zeroWindowProbe_upQueued_counterexample

end TcpSpec
