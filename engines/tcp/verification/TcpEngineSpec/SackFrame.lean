import TcpEngineSpec.SackHistory
import TcpEngineSpec.Opened

/-!
RFC 2018 section 4: raw event segments carry no SACK options. Every event
preserves the nonemptiness of each history block and the absence of SACK
options in deferred segments, so output decoration records only nonempty blocks.
-/

namespace TcpSpec

set_option pp.structureInstances false

/-- The history holds nonempty blocks and the held-back segments carry no
SACK option: what each event keeps. -/
def Tcb.SackSafe (t : Tcb) : Prop := t.HistOk ∧ t.DeferredNoSack

theorem Tcb.SackSafe.congr {t u : Tcb} (h : t.SackSafe)
    (history : u.sackHistory = t.sackHistory)
    (deferred : u.deferredSegments = t.deferredSegments) : u.SackSafe := by
  unfold Tcb.SackSafe Tcb.HistOk Tcb.DeferredNoSack at *
  rw [history, deferred]
  exact h

theorem flush_sackSafe (t : Tcb) (state : State) : (flush t state).SackSafe := by
  simp [Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, flush]

theorem returnToListen_sackSafe (t : Tcb) : (returnToListen t).SackSafe := by
  simp [Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, returnToListen]

theorem enterTimeWait_sackSafe (t : Tcb) (h : t.SackSafe) : (enterTimeWait t).SackSafe := h

theorem startSyn_sackSafe (t : Tcb) (iss : Int) (passive : Bool) (h : t.SackSafe) :
    (startSyn t iss passive).1.SackSafe := by
  exact ⟨by simp [Tcb.HistOk, startSyn], h.2⟩

theorem negotiate_sackSafe (t : Tcb) (c : Choice) (p : Segment) (h : t.SackSafe) :
    (negotiate t c p).SackSafe := h

theorem finishHandshake_sackSafe (t : Tcb) (c : Choice) (h : t.SackSafe) :
    (finishHandshake t c).SackSafe := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_sackSafe (t : Tcb) (p : Segment) (h : t.SackSafe) :
    (updateRecent t p).SackSafe := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_sackSafe (t : Tcb) (p : Segment) (h : t.SackSafe) :
    (receiveText t p).1.SackSafe := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_sackSafe (t : Tcb) (h : t.SackSafe) : (settleFin t).SackSafe := by
  unfold settleFin
  split <;> exact h

theorem takeFin_sackSafe (t : Tcb) (h : t.SackSafe) : (takeFin t).SackSafe :=
  settleFin_sackSafe _ h

theorem receiveFin_sackSafe (t : Tcb) (p : Segment) (h : t.SackSafe) :
    (receiveFin t p).1.SackSafe := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_sackSafe t h | split)

theorem receiveUrgent_sackSafe (t : Tcb) (p : Segment) (h : t.SackSafe) :
    (receiveUrgent t p).1.SackSafe := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_sackSafe (t : Tcb) (p : Segment) (h : t.SackSafe) :
    (receiveData t p).1.SackSafe := by
  unfold receiveData
  dsimp only
  apply receiveFin_sackSafe
  apply receiveText_sackSafe
  repeat' (first | exact receiveUrgent_sackSafe t p h | split)

theorem acknowledge_sackSafe (t : Tcb) (c : Choice) (need : AckNeed) (h : t.SackSafe) :
    (acknowledge t c need).1.SackSafe := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_sackSafe (t : Tcb) (h : t.SackSafe) : (challenge t).1.SackSafe := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem updatePath_sackSafe (t : Tcb) (mtu : Nat) (h : t.SackSafe) :
    (updatePath t mtu).SackSafe := h

theorem reactEcn_sackSafe (before after : Tcb) (p : Segment) (h : after.SackSafe) :
    (reactEcn before after p).SackSafe := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact h | split)

theorem ackWindow_sackSafe (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.SackSafe) :
    (ackWindow t p ack u).SackSafe := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_sackSafe (t : Tcb) (ack : Int) (u : Tcb) (h : u.SackSafe) :
    (ackFin t ack u).SackSafe := by
  unfold ackFin
  repeat' (first | exact h | exact flush_sackSafe u .closed | split)

theorem retransmitHead_sackSafe (t : Tcb) (h : t.SackSafe) :
    (retransmitHead t).1.SackSafe := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_sackSafe (t : Tcb) (p : Segment) (ack : Int) (h : t.SackSafe) :
    (takeTimestampSample t p ack).SackSafe := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_sackSafe (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SackSafe) :
    (ackAdvance t c p ack).SackSafe := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_sackSafe t p ack h
  · exact h

theorem sendFin_sackSafe (t : Tcb) (h : t.SackSafe) : (sendFin t).1.SackSafe := by
  unfold sendFin
  split <;> exact h

theorem dispatch_sackSafe (t : Tcb) (c : Choice) (count : Nat) (h : t.SackSafe) :
    (dispatch t c count).1.SackSafe := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_sackSafe _ h

theorem receiveAck_sackSafe (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SackSafe) :
    (receiveAck t c p ack).1.SackSafe := by
  have hu := ackFin_sackSafe t ack _
    (ackWindow_sackSafe t p ack _ (reactEcn_sackSafe t _ p (ackAdvance_sackSafe t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first
    | exact hu
    | exact retransmitHead_sackSafe _ hu
    | exact dispatch_sackSafe _ _ _ hu
    | exact dispatch_sackSafe _ _ _ (retransmitHead_sackSafe _ hu)
    | split)

theorem retainedData_sackSafe (t : Tcb) (ack : Int) (u : Tcb) (h : u.SackSafe) :
    (retainedData t ack u).1.SackSafe := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_sackSafe _ _ h | split)

theorem ackStart_sackSafe (t : Tcb) (c : Choice) (ack : Int) (h : t.SackSafe) :
    (ackStart t c ack).SackSafe := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | with_reducible apply finishHandshake_sackSafe | split)

theorem completeAck_sackSafe (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SackSafe) :
    (completeAck t c p ack).1.SackSafe := by
  unfold completeAck
  dsimp only
  apply acknowledge_sackSafe
  apply receiveData_sackSafe
  apply retainedData_sackSafe
  apply receiveAck_sackSafe
  split <;> exact ackStart_sackSafe t c ack h

theorem receiveAccepted_sackSafe (t : Tcb) (c : Choice) (p : Segment) (h : t.SackSafe) :
    (receiveAccepted t c p).1.SackSafe := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_sackSafe t c p _ h | split)

theorem receiveReset_sackSafe (t : Tcb) : (receiveReset t).1.SackSafe := by
  unfold receiveReset
  repeat' (first | exact returnToListen_sackSafe t | split)

theorem receiveSynchronized_sackSafe (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.SackSafe) : (receiveSynchronized t c p ce).1.SackSafe := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_sackSafe t
    | exact challenge_sackSafe t h
    | exact returnToListen_sackSafe t
    | exact updateRecent_sackSafe t p h
    | with_reducible apply receiveAccepted_sackSafe
    | split)

theorem receiveSegment_sackSafe (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.SackSafe) : (receiveSegment t c p iss ce).1.SackSafe := by
  unfold receiveSegment
  split
  · split
    · apply startSyn_sackSafe
      exact negotiate_sackSafe (flush t .listen) c p (flush_sackSafe t .listen)
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first
      | exact h
      | exact startSyn_sackSafe _ iss true (negotiate_sackSafe t c p h)
      | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_sackSafe t .closed
      · exact h
    split
    · split
      · exact retransmitHead_sackSafe _ (negotiate_sackSafe t c p h)
      · split
        · apply receiveData_sackSafe
          apply finishHandshake_sackSafe
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          exact negotiate_sackSafe t c p h
        · exact h
    · exact h
  · exact receiveSynchronized_sackSafe t c p ce h

theorem reject_sackSafe (t : Tcb) : (reject t).1.SackSafe := flush_sackSafe t .closed

theorem abort_sackSafe (t : Tcb) (h : t.SackSafe) : (abort t).1.SackSafe := by
  unfold abort
  repeat' (first | exact h | exact reject_sackSafe t | split)

theorem consume_sackSafe (t : Tcb) (count : Nat) (h : t.SackSafe) : (consume t count).1.SackSafe := by
  unfold consume
  dsimp only
  repeat' (first | exact h | split)

theorem deliver_sackSafe (t : Tcb) (h : t.SackSafe) : (deliver t).1.SackSafe := by
  unfold deliver
  repeat' (first | exact h | split)

theorem zeroWindowProbe_sackSafe (t : Tcb) (h : t.SackSafe) :
    (zeroWindowProbe t).1.SackSafe := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_sackSafe (t : Tcb) (c : Choice) (h : t.SackSafe) :
    (sendKeepAlive t c).1.SackSafe := by
  unfold sendKeepAlive
  split
  · exact flush_sackSafe t .closed
  · exact h

theorem poll_sackSafe (t : Tcb) (c : Choice) (h : t.SackSafe) : (poll t c).1.SackSafe := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_sackSafe t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_sackSafe t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_sackSafe t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_sackSafe t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply Tcb.SackSafe.congr (t := (retransmitHead _).1) ?_ rfl rfl
    apply retransmitHead_sackSafe
    exact h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_sackSafe t h
    | exact sendKeepAlive_sackSafe t c h
    | (apply Tcb.SackSafe.congr (t := (dispatch _ c _).1) ?_ rfl rfl
       apply dispatch_sackSafe
       exact h)
    | split)

theorem receiveIcmp_sackSafe (t : Tcb) (e : IcmpError) (h : t.SackSafe) :
    (receiveIcmp t e).1.SackSafe := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_sackSafe t .closed | split)

def SackPlain (effects : List Effect) : Prop := ∀ e ∈ effects, e.NoSack

theorem SackPlain.nil : SackPlain [] := by
  intro e he
  cases he

theorem SackPlain.append {xs ys : List Effect} (hx : SackPlain xs) (hy : SackPlain ys) :
    SackPlain (xs ++ ys) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hx e he
  · exact hy e he

theorem sackPlainIte {p : Prop} [Decidable p] {x y : Tcb × List Effect}
    (hx : SackPlain x.2) (hy : SackPlain y.2) : SackPlain (if p then x else y).2 := by
  split
  · exact hx
  · exact hy

theorem sackPlainIte3 {β : Type} {p : Prop} [Decidable p] {x y : Tcb × List Effect × β}
    (hx : SackPlain x.2.1) (hy : SackPlain y.2.1) : SackPlain (if p then x else y).2.1 := by
  split
  · exact hx
  · exact hy

theorem sackPlainList {p : Prop} [Decidable p] {xs ys : List Effect}
    (hx : SackPlain xs) (hy : SackPlain ys) : SackPlain (if p then xs else ys) := by
  split
  · exact hx
  · exact hy

theorem render_noSack (t : Tcb) (s : Sent) : (render t s).NoSack := by
  unfold render Segment.NoSack message
  dsimp only
  intro bs
  split <;> simp

theorem render_options_noSack (t : Tcb) (s : Sent) (bs : List SackBlock) :
    TcpOption.sack bs ∉ (render t s).options := render_noSack t s bs

macro "sack_list" : tactic =>
  `(tactic| simp [SackPlain, Effect.NoSack, Segment.NoSack, acknowledgment, message, quiet,
    render_noSack, render_options_noSack])

macro "sack_base" : tactic =>
  `(tactic| repeat' (first
    | (sack_list; done)
    | with_reducible apply sackPlainIte3
    | with_reducible apply sackPlainIte
    | with_reducible apply sackPlainList
    | with_reducible apply SackPlain.append
    | (dsimp only [quiet])
    | split))

theorem resetReply_noSack (p : Segment) : SackPlain (resetReply p) := by
  unfold resetReply
  sack_base

theorem acknowledge_noSack (t : Tcb) (c : Choice) (need : AckNeed) :
    SackPlain (acknowledge t c need).2 := by
  unfold acknowledge
  sack_base

theorem challenge_noSack (t : Tcb) : SackPlain (challenge t).2 := by
  unfold challenge
  dsimp only
  sack_base

theorem receiveUrgent_noSack (t : Tcb) (p : Segment) : SackPlain (receiveUrgent t p).2 := by
  unfold receiveUrgent
  sack_base

theorem receiveFin_noSack (t : Tcb) (p : Segment) : SackPlain (receiveFin t p).2.1 := by
  unfold receiveFin
  dsimp only
  sack_base

theorem receiveData_noSack (t : Tcb) (p : Segment) : SackPlain (receiveData t p).2.1 := by
  unfold receiveData
  dsimp only
  exact SackPlain.append (receiveUrgent_noSack t p) (receiveFin_noSack _ p)

theorem retainedData_noSack (t : Tcb) (ack : Int) (u : Tcb) :
    SackPlain (retainedData t ack u).2.1 := by
  unfold retainedData
  repeat' (first | exact receiveData_noSack _ _ | (sack_list; done) | split)

theorem sendFin_noSack (t : Tcb) : SackPlain (sendFin t).2 := by
  unfold sendFin
  sack_base

theorem dispatch_noSack (t : Tcb) (c : Choice) (count : Nat) : SackPlain (dispatch t c count).2 := by
  unfold dispatch
  dsimp only
  split
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact render_noSack _ _
    · exact sendFin_noSack _ e he
  · exact sendFin_noSack t

theorem retransmitHead_noSack (t : Tcb) : SackPlain (retransmitHead t).2 := by
  unfold retransmitHead
  sack_base

theorem startSyn_noSack (t : Tcb) (iss : Int) (passive : Bool) :
    SackPlain (startSyn t iss passive).2 := by
  unfold startSyn
  sack_list

theorem receiveReset_noSack (t : Tcb) : SackPlain (receiveReset t).2 := by
  unfold receiveReset
  sack_base

theorem reject_noSack (t : Tcb) : SackPlain (reject t).2 := by
  unfold reject
  cases t.retainedSyn with
  | none => sack_list
  | some p =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact SackPlain.append (resetReply_noSack p) (by sack_list)

theorem abort_noSack (t : Tcb) : SackPlain (abort t).2 := by
  unfold abort
  repeat' (first | exact reject_noSack t | (sack_list; done) | split)

theorem receiveIcmp_noSack (t : Tcb) (e : IcmpError) : SackPlain (receiveIcmp t e).2 := by
  unfold receiveIcmp
  dsimp only
  sack_base

theorem zeroWindowProbe_noSack (t : Tcb) : SackPlain (zeroWindowProbe t).2 := by
  unfold zeroWindowProbe
  sack_base

theorem sendKeepAlive_noSack (t : Tcb) (c : Choice) : SackPlain (sendKeepAlive t c).2 := by
  unfold sendKeepAlive
  sack_base

theorem poll_noSack (t : Tcb) (c : Choice) : SackPlain (poll t c).2 := by
  unfold poll
  refine sackPlainIte (by sack_list) (sackPlainIte (by sack_list) (sackPlainIte (by sack_list)
    (sackPlainIte (by sack_list) (sackPlainIte ?_ (sackPlainIte (by sack_list)
    (sackPlainIte (zeroWindowProbe_noSack t) (sackPlainIte ?_
      (sackPlainIte (sendKeepAlive_noSack t c) (by sack_list)))))))))
  · dsimp only
    exact retransmitHead_noSack _
  · dsimp only
    exact dispatch_noSack _ _ _

theorem consume_noSack (t : Tcb) (count : Nat) : SackPlain (consume t count).2 := by
  unfold consume
  dsimp only
  sack_base

theorem deliver_noSack (t : Tcb) : SackPlain (deliver t).2 := by
  unfold deliver
  sack_base

macro "sack_tree" : tactic =>
  `(tactic| repeat' (first
    | (sack_list; done)
    | with_reducible apply sackPlainIte3
    | with_reducible apply sackPlainIte
    | with_reducible apply sackPlainList
    | with_reducible apply SackPlain.append
    | with_reducible exact startSyn_noSack _ _ _
    | with_reducible exact reject_noSack _
    | with_reducible exact abort_noSack _
    | with_reducible exact sendFin_noSack _
    | with_reducible exact dispatch_noSack _ _ _
    | with_reducible exact poll_noSack _ _
    | with_reducible exact receiveIcmp_noSack _ _
    | with_reducible exact resetReply_noSack _
    | with_reducible exact acknowledge_noSack _ _ _
    | with_reducible exact challenge_noSack _
    | with_reducible exact receiveData_noSack _ _
    | with_reducible exact retainedData_noSack _ _ _
    | with_reducible exact retransmitHead_noSack _
    | with_reducible exact receiveReset_noSack _
    | (dsimp only [quiet])
    | split))

theorem receiveAck_noSack (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    SackPlain (receiveAck t c p ack).2 := by
  unfold receiveAck
  dsimp only
  sack_tree

theorem completeAck_noSack (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    SackPlain (completeAck t c p ack).2.1 := by
  unfold completeAck
  dsimp only
  refine SackPlain.append (SackPlain.append (SackPlain.append (SackPlain.append ?_
    (receiveAck_noSack _ c p ack)) (retainedData_noSack t ack _))
    (receiveData_noSack _ p)) (acknowledge_noSack _ c _)
  sack_base

theorem receiveAccepted_noSack (t : Tcb) (c : Choice) (p : Segment) :
    SackPlain (receiveAccepted t c p).2.1 := by
  unfold receiveAccepted
  repeat' (first
    | (sack_list; done)
    | exact resetReply_noSack p
    | exact completeAck_noSack t c p _
    | split)

theorem receiveSynchronized_noSack (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    SackPlain (receiveSynchronized t c p ce).2.1 := by
  unfold receiveSynchronized
  dsimp only
  repeat' (first
    | with_reducible exact receiveAccepted_noSack _ _ _
    | (sack_list; done)
    | with_reducible apply sackPlainIte3
    | with_reducible exact receiveReset_noSack _
    | with_reducible exact challenge_noSack _
    | (dsimp only [quiet]))

theorem receiveSegment_noSack (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    SackPlain (receiveSegment t c p iss ce).2.1 := by
  unfold receiveSegment
  dsimp only
  repeat' (first
    | with_reducible exact receiveSynchronized_noSack _ _ _ _
    | (sack_list; done)
    | with_reducible apply sackPlainIte3
    | with_reducible apply SackPlain.append
    | with_reducible exact startSyn_noSack _ _ _
    | with_reducible exact resetReply_noSack _
    | with_reducible exact retransmitHead_noSack _
    | with_reducible exact receiveData_noSack _ _
    | (dsimp only [quiet])
    | split)

theorem holdAcks_sack (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.SackSafe) (plain : SackPlain r.2.1) :
    (holdAcks more r).1.SackSafe ∧ SackPlain (holdAcks more r).2.1 := by
  obtain ⟨t, es, b⟩ := r
  cases more with
  | false =>
    simp only [holdAcks, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨h.1, by simp [Tcb.DeferredNoSack]⟩, SackPlain.append ?_ plain⟩
    intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact h.2 s hs
  | true =>
    simp only [holdAcks, ↓reduceIte]
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact h.2 s hs
      · obtain ⟨e, he, hs⟩ := List.mem_filterMap.mp hs
        cases e with
        | segment p =>
          dsimp only at hs
          split at hs
          · cases Option.some.inj hs
            exact plain _ he
          · cases hs
        | _ => cases hs
    · intro e he
      exact plain e (List.mem_filter.mp he).1

private theorem segment_sack (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) (h : t.SackSafe) :
    (stepCore t c (.segment a iss)).1.SackSafe ∧
      SackPlain (stepCore t c (.segment a iss)).2.1 := by
  dsimp only [stepCore]
  split
  · apply holdAcks_sack
    · apply Tcb.SackSafe.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl
      apply receiveSegment_sackSafe
      apply updatePath_sackSafe
      split <;> exact h
    · apply SackPlain.append
      · sack_base
      · exact receiveSegment_noSack _ _ _ _ _
  · exact holdAcks_sack _ _ h SackPlain.nil

theorem stepCore_sackSafe (t : Tcb) (c : Choice) (e : Event) (h : t.SackSafe) :
    (stepCore t c e).1.SackSafe := by
  cases e with
  | segment a iss => exact (segment_sack t c a iss h).1
  | finishBatch => exact (holdAcks_sack _ _ h SackPlain.nil).1
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_sackSafe t .closed
      | exact abort_sackSafe t h
      | exact consume_sackSafe t _ h
      | exact deliver_sackSafe t h
      | exact poll_sackSafe t c h
      | exact receiveIcmp_sackSafe t _ h
      | with_reducible apply sendFin_sackSafe
      | with_reducible apply dispatch_sackSafe
      | with_reducible apply startSyn_sackSafe
      | with_reducible apply receiveSegment_sackSafe
      | (apply Tcb.SackSafe.congr (t := (dispatch _ c _).1) ?_ rfl rfl
         apply dispatch_sackSafe
         exact updatePath_sackSafe t _ h)
      | split)

theorem stepCore_noSack (t : Tcb) (c : Choice) (e : Event) (h : t.SackSafe) :
    SackPlain (stepCore t c e).2.1 := by
  cases e with
  | segment a iss => exact (segment_sack t c a iss h).2
  | finishBatch => exact (holdAcks_sack _ _ h SackPlain.nil).2
  | consumed count => exact consume_noSack t count
  | deliver => exact deliver_noSack t
  | accept iss =>
    dsimp only [stepCore]
    refine sackPlainIte3 ?_ (by sack_list)
    split
    · exact receiveSegment_noSack _ _ _ _ _
    · sack_list
  | poll => exact poll_noSack t c
  | dispatch count => exact dispatch_noSack t c count
  | reset => exact abort_noSack t
  | icmp e => exact receiveIcmp_noSack t e
  | _ =>
    dsimp only [stepCore]
    sack_tree

theorem stepCore_sack (t : Tcb) (c : Choice) (e : Event) (h : t.HistOk)
    (d : t.DeferredNoSack) :
    (stepCore t c e).1.HistOk ∧ (stepCore t c e).1.DeferredNoSack ∧
      ∀ x ∈ (stepCore t c e).2.1, x.NoSack := by
  have safe := stepCore_sackSafe t c e ⟨h, d⟩
  exact ⟨safe.1, safe.2, stepCore_noSack t c e ⟨h, d⟩⟩

/-- RFC 2018 section 4: every block of the SACK history is nonempty after
every step (decision 3). -/
theorem step_sack (t : Tcb) (c : Choice) (time : Tick) (e : Event) (wf : t.Wf)
    (h : t.HistOk) (d : t.DeferredNoSack) :
    (step t c time e).1.HistOk ∧ (step t c time e).1.DeferredNoSack := by
  have w0 : (advance t time).Wf := wf.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h0 : (advance t time).HistOk := h
  have d0 : (advance t time).DeferredNoSack := d
  unfold step
  dsimp only
  split
  · have kept := finalize_hist (advance t time) c false (advance t time) []
      (by intro x hx; cases hx) w0.2.2.1.heldNear h0
    exact ⟨kept.1, by unfold Tcb.DeferredNoSack; rw [kept.2]; exact d0⟩
  · obtain ⟨hh, dd, plain⟩ := stepCore_sack _ c e h0 d0
    have kept := finalize_hist (advance t time) c (stepCore (advance t time) c e).2.2
      (stepCore (advance t time) c e).1 (stepCore (advance t time) c e).2.1 plain
      (stepCore_wf _ c e w0).2.2.1.heldNear hh
    exact ⟨kept.1, by unfold Tcb.DeferredNoSack; rw [kept.2]; exact dd⟩

theorem initial_sack (config : Tcb) (recovery : Bool) :
    (initial config recovery).HistOk ∧ (initial config recovery).DeferredNoSack := by
  simp [Tcb.HistOk, Tcb.DeferredNoSack, initial]

#print axioms stepCore_sack
#print axioms step_sack
#print axioms initial_sack

end TcpSpec
