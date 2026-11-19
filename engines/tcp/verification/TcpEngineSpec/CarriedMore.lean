import TcpEngineSpec.SackFrame

namespace TcpSpec

set_option pp.structureInstances false

/-- An urgent pointer queued before sequence space is assigned lies in the queued text. -/
def Tcb.UpQueued (t : Tcb) : Prop :=
  holdsSequence t.state = false → ∀ u, t.sndUp = some u →
    t.sndNext ≤ u ∧ u ≤ t.sndNext + t.unsent.length

/-- Deferred output carries an acknowledgment and is neither a reset nor a bare ACK. -/
def Tcb.DeferredMore (t : Tcb) : Prop :=
  ∀ s ∈ t.deferredSegments,
    s.ack.isSome = true ∧ s.rst = false ∧ bareAck (.segment s) = false

/-- Path sizes and the path sizes recorded on outstanding probes fit a word. -/
def Tcb.MtuWord (t : Tcb) : Prop :=
  t.pathMtu < 2 ^ 32 ∧ ∀ s ∈ t.outstanding, ∀ n,
    s.probeMtu = some n → n < 2 ^ 32

/-- The output properties that do not depend on sequence positions. -/
def Tcb.More (t : Tcb) : Prop := t.DeferredMore ∧ t.MtuWord

theorem Tcb.More.congr {t u : Tcb} (h : t.More)
    (deferred : u.deferredSegments = t.deferredSegments)
    (path : u.pathMtu = t.pathMtu) (sent : u.outstanding = t.outstanding) : u.More := by
  unfold Tcb.More Tcb.DeferredMore Tcb.MtuWord at *
  rw [deferred, path, sent]
  exact h

theorem flush_more (t : Tcb) (state : State) (h : t.pathMtu < 2 ^ 32) :
    (flush t state).More := by
  simpa [Tcb.More, Tcb.DeferredMore, Tcb.MtuWord, flush] using h

theorem returnToListen_more (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    (returnToListen t).More := by
  simpa [Tcb.More, Tcb.DeferredMore, Tcb.MtuWord, returnToListen] using h

theorem enterTimeWait_more (t : Tcb) (h : t.More) : (enterTimeWait t).More := h

theorem startSyn_more (t : Tcb) (iss : Int) (passive : Bool) (h : t.More) :
    (startSyn t iss passive).1.More := by
  refine ⟨h.1, h.2.1, ?_⟩
  simp [startSyn]

theorem negotiate_more (t : Tcb) (c : Choice) (p : Segment) (h : t.More) :
    (negotiate t c p).More := h

theorem finishHandshake_more (t : Tcb) (c : Choice) (h : t.More) :
    (finishHandshake t c).More := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_more (t : Tcb) (p : Segment) (h : t.More) :
    (updateRecent t p).More := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_more (t : Tcb) (p : Segment) (h : t.More) :
    (receiveText t p).1.More := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_more (t : Tcb) (h : t.More) : (settleFin t).More := by
  unfold settleFin
  split <;> exact h

theorem takeFin_more (t : Tcb) (h : t.More) : (takeFin t).More := settleFin_more _ h

theorem receiveFin_more (t : Tcb) (p : Segment) (h : t.More) :
    (receiveFin t p).1.More := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_more t h | split)

theorem receiveUrgent_more (t : Tcb) (p : Segment) (h : t.More) :
    (receiveUrgent t p).1.More := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_more (t : Tcb) (p : Segment) (h : t.More) :
    (receiveData t p).1.More := by
  unfold receiveData
  dsimp only
  apply receiveFin_more
  apply receiveText_more
  repeat' (first | exact receiveUrgent_more t p h | split)

theorem acknowledge_more (t : Tcb) (c : Choice) (need : AckNeed) (h : t.More) :
    (acknowledge t c need).1.More := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_more (t : Tcb) (h : t.More) : (challenge t).1.More := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem updatePath_more (t : Tcb) (mtu : Nat) (h : t.More) (bound : mtu < 2 ^ 32) :
    (updatePath t mtu).More := ⟨h.1, bound, h.2.2⟩

theorem reactEcn_more (before after : Tcb) (p : Segment) (h : after.More) :
    (reactEcn before after p).More := by
  unfold reactEcn
  dsimp only
  repeat' (first | exact h | split)

theorem ackWindow_more (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.More) :
    (ackWindow t p ack u).More := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_more (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    (ackFin t ack u).More := by
  unfold ackFin
  repeat' (first | exact h | exact flush_more u .closed h.2.1 | split)

theorem retransmitHead_more (t : Tcb) (h : t.More) : (retransmitHead t).1.More := by
  unfold retransmitHead
  cases hs : t.outstanding with
  | nil => exact h
  | cons s rest =>
    dsimp only
    split_ifs
    all_goals first
      | exact h
      | (refine ⟨h.1, h.2.1, ?_⟩
         intro entry mem n probe
         simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at mem
         first
           | (rcases mem with (rfl | rfl) | mem
              · cases probe
              · exact h.2.2 s (by rw [hs]; exact List.mem_cons_self ..) n probe
              · exact h.2.2 entry (by rw [hs]; exact List.mem_cons_of_mem _ mem) n probe)
           | (rcases mem with rfl | mem
              · cases probe
              · exact h.2.2 entry (by rw [hs]; exact List.mem_cons_of_mem _ mem) n probe))

theorem takeTimestampSample_more (t : Tcb) (p : Segment) (ack : Int) (h : t.More) :
    (takeTimestampSample t p ack).More := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_more (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (ackAdvance t c p ack).More := by
  unfold ackAdvance
  dsimp only
  split
  · refine ⟨(takeTimestampSample_more t p ack h).1,
      (takeTimestampSample_more t p ack h).2.1, ?_⟩
    intro s mem n probe
    change s ∈ (t.outstanding.filter (fun s => decide (ack < s.start + s.length))).map
      (fun s => s.after ack) at mem
    obtain ⟨entry, queued, eq⟩ := List.mem_map.mp mem
    subst s
    exact h.2.2 entry (List.mem_filter.mp queued).1 n probe
  · exact h

theorem sendFin_more (t : Tcb) (h : t.More) : (sendFin t).1.More := by
  unfold sendFin
  split
  · refine ⟨h.1, h.2.1, ?_⟩
    intro s mem n probe
    rcases List.mem_append.mp mem with mem | mem
    · exact h.2.2 s mem n probe
    · simp only [List.mem_singleton] at mem
      subst s
      cases probe
  · exact h

theorem dispatch_more (t : Tcb) (c : Choice) (count : Nat) (h : t.More) :
    (dispatch t c count).1.More := by
  unfold dispatch
  dsimp only
  split
  · apply sendFin_more
    refine ⟨h.1, h.2.1, ?_⟩
    intro s mem n probe
    rcases List.mem_append.mp mem with mem | mem
    · exact h.2.2 s mem n probe
    · simp only [List.mem_singleton] at mem
      subst s
      cases probe
  · exact sendFin_more t h

theorem receiveAck_more (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (receiveAck t c p ack).1.More := by
  have hu := ackFin_more t ack _
    (ackWindow_more t p ack _ (reactEcn_more t _ p (ackAdvance_more t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first
    | exact hu
    | exact retransmitHead_more _ hu
    | exact dispatch_more _ _ _ hu
    | exact dispatch_more _ _ _ (retransmitHead_more _ hu)
    | split)

theorem retainedData_more (t : Tcb) (ack : Int) (u : Tcb) (h : u.More) :
    (retainedData t ack u).1.More := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_more _ _ h | split)

theorem ackStart_more (t : Tcb) (c : Choice) (ack : Int) (h : t.More) :
    (ackStart t c ack).More := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | with_reducible apply finishHandshake_more | split)

theorem completeAck_more (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.More) :
    (completeAck t c p ack).1.More := by
  unfold completeAck
  dsimp only
  apply acknowledge_more
  apply receiveData_more
  apply retainedData_more
  apply receiveAck_more
  split <;> exact ackStart_more t c ack h

theorem receiveAccepted_more (t : Tcb) (c : Choice) (p : Segment) (h : t.More) :
    (receiveAccepted t c p).1.More := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_more t c p _ h | split)

theorem receiveReset_more (t : Tcb) (h : t.pathMtu < 2 ^ 32) :
    (receiveReset t).1.More := by
  unfold receiveReset
  repeat' (first | exact returnToListen_more t h | split)

theorem receiveSynchronized_more (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.More) : (receiveSynchronized t c p ce).1.More := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_more t h.2.1
    | exact challenge_more t h
    | exact returnToListen_more t h.2.1
    | exact updateRecent_more t p h
    | with_reducible apply receiveAccepted_more
    | split)

theorem receiveSegment_more (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.More) : (receiveSegment t c p iss ce).1.More := by
  unfold receiveSegment
  split
  · split
    · apply startSyn_more
      exact negotiate_more (flush t .listen) c p (flush_more t .listen h.2.1)
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first
      | exact h
      | exact startSyn_more _ iss true (negotiate_more t c p h)
      | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_more t .closed h.2.1
      · exact h
    split
    · split
      · exact retransmitHead_more _ (negotiate_more t c p h)
      · split
        · apply receiveData_more
          apply finishHandshake_more
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          refine ⟨h.1, h.2.1, ?_⟩
          intro s mem n probe
          exact h.2.2 s (List.mem_filter.mp mem).1 n probe
        · exact h
    · exact h
  · exact receiveSynchronized_more t c p ce h

theorem reject_more (t : Tcb) (h : t.pathMtu < 2 ^ 32) : (reject t).1.More :=
  flush_more t .closed h

theorem abort_more (t : Tcb) (h : t.More) : (abort t).1.More := by
  unfold abort
  repeat' (first | exact h | exact reject_more t h.2.1 | split)

theorem deliver_more (t : Tcb) (h : t.More) : (deliver t).1.More := by
  unfold deliver
  dsimp only
  repeat' (first | exact h | split)

theorem zeroWindowProbe_more (t : Tcb) (h : t.More) : (zeroWindowProbe t).1.More := by
  unfold zeroWindowProbe
  split
  · exact h
  · refine ⟨h.1, h.2.1, ?_⟩
    intro s mem n probe
    rcases List.mem_append.mp mem with mem | mem
    · exact h.2.2 s mem n probe
    · simp only [List.mem_singleton] at mem
      subst s
      cases probe

theorem sendKeepAlive_more (t : Tcb) (c : Choice) (h : t.More) :
    (sendKeepAlive t c).1.More := by
  unfold sendKeepAlive
  split
  · exact flush_more t .closed h.2.1
  · exact h

theorem poll_more (t : Tcb) (c : Choice) (h : t.More) : (poll t c).1.More := by
  have mark : ∀ u : Tcb, u.More →
      ({ u with outstanding := match u.outstanding with
        | [] => []
        | s :: rest => { s with timeoutSent := true } :: rest } : Tcb).More := by
    intro u hu
    refine ⟨hu.1, hu.2.1, ?_⟩
    intro s mem n probe
    cases out : u.outstanding with
    | nil => simp [out] at mem
    | cons entry rest =>
      simp only [out, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact hu.2.2 entry (by rw [out]; exact List.mem_cons_self ..) n probe
      · exact hu.2.2 s (by rw [out]; exact List.mem_cons_of_mem _ mem) n probe
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_more t .closed h.2.1
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_more t .closed h.2.1
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_more t .closed h.2.1
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_more t .closed h.2.1
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply mark
    apply retransmitHead_more
    exact h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_more t h
    | exact sendKeepAlive_more t c h
    | (apply Tcb.More.congr (t := (dispatch _ c _).1) ?_ rfl rfl rfl
       apply dispatch_more
       exact h)
    | split)

theorem receiveIcmp_more (t : Tcb) (e : IcmpError) (h : t.More) :
    (receiveIcmp t e).1.More := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_more t .closed h.2.1 | split)

theorem holdAcks_more (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.More) :
    (holdAcks more r).1.More := by
  cases more with
  | false => exact ⟨by simp [Tcb.DeferredMore, holdAcks], h.2⟩
  | true =>
    refine ⟨?_, h.2⟩
    intro s mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.1 s mem
    · obtain ⟨effect, _, eq⟩ := List.mem_filterMap.mp mem
      cases effect with
      | segment p =>
        dsimp only at eq
        split at eq
        · rename_i selected
          cases Option.some.inj eq
          have guard := selected
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at guard
          exact ⟨guard.1.1, guard.1.2, guard.2⟩
        · cases eq
      | _ => cases eq

theorem finishEffects_more (before t : Tcb) (effects : List Effect) (h : t.More) :
    (finishEffects before t effects).1.More := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.More)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_more (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.More) : (finalize before c refresh after effects).1.More := by
  unfold finalize
  dsimp only
  exact finishEffects_more before _ _ h

theorem stepCore_more (t : Tcb) (c : Choice) (ev : Event) (h : t.More) :
    (stepCore t c ev).1.More := by
  cases ev with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_more
      apply Tcb.More.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl rfl rfl
      apply receiveSegment_more
      apply updatePath_more
      · split <;> exact h
      · split <;> exact h.2.1
    · exact holdAcks_more _ _ h
  | pathMtu mtu =>
    dsimp only [stepCore]
    by_cases valid : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · rw [ite_eq_left valid]
      apply updatePath_more t mtu h
      split_ifs at valid <;> omega
    · rw [ite_eq_right valid]
      exact h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases valid : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · rw [ite_eq_left valid]
      have bound : mtu < 2 ^ 32 := by split_ifs at valid <;> omega
      have kept := dispatch_more (updatePath t mtu) c (payloadLimit (updatePath t mtu))
        (updatePath_more t mtu h bound)
      refine ⟨kept.1, h.2.1, ?_⟩
      intro s mem n probe
      obtain ⟨entry, queued, eq⟩ := List.mem_map.mp mem
      subst s
      split at probe
      · cases Option.some.inj probe
        exact bound
      · exact kept.2.2 entry queued n probe
    · rw [ite_eq_right valid]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_more t .closed h.2.1
      | exact abort_more t h
      | exact deliver_more t h
      | exact poll_more t c h
      | exact receiveIcmp_more t _ h
      | exact holdAcks_more _ _ h
      | with_reducible apply sendFin_more
      | with_reducible apply dispatch_more
      | with_reducible apply startSyn_more
      | with_reducible apply receiveSegment_more
      | split)

theorem advance_more (t : Tcb) (time : Tick) (h : t.More) : (advance t time).More := h

theorem step_more (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.More) :
    (step t c time ev).1.More := by
  unfold step
  dsimp only
  apply finalize_more
  split
  · exact advance_more t time h
  · exact stepCore_more _ c ev (advance_more t time h)

theorem step_mtuWord (t : Tcb) (c : Choice) (time : Tick) (ev : Event)
    (h : t.More) : (step t c time ev).1.MtuWord := (step_more t c time ev h).2

theorem step_pathMtu (t : Tcb) (c : Choice) (time : Tick) (ev : Event)
    (h : t.More) : (step t c time ev).1.pathMtu < 2 ^ 32 := (step_more t c time ev h).2.1

theorem step_probeMtu (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.More) :
    ∀ s ∈ (step t c time ev).1.outstanding, ∀ n,
      s.probeMtu = some n → n < 2 ^ 32 := (step_more t c time ev h).2.2

theorem initial_pathMtu (config : Tcb) (recovery : Bool) (bound : config.pathMtu < 2 ^ 32) :
    (initial config recovery).pathMtu < 2 ^ 32 := bound

theorem initial_probeMtu (config : Tcb) (recovery : Bool) :
    ∀ s ∈ (initial config recovery).outstanding, ∀ n,
      s.probeMtu = some n → n < 2 ^ 32 := by
  simp [initial]

theorem initial_more (config : Tcb) (recovery : Bool) (h : config.pathMtu < 2 ^ 32) :
    (initial config recovery).More := by
  simpa [Tcb.More, Tcb.DeferredMore, Tcb.MtuWord, initial] using h

theorem initial_upQueued (config : Tcb) (recovery : Bool) :
    (initial config recovery).UpQueued := by
  simp [Tcb.UpQueued, initial]

theorem Tcb.DeferredMore.congr {t u : Tcb} (h : t.DeferredMore)
    (deferred : u.deferredSegments = t.deferredSegments) : u.DeferredMore := by
  unfold Tcb.DeferredMore at *
  rw [deferred]
  exact h

theorem flush_deferredMore (t : Tcb) (state : State) : (flush t state).DeferredMore := by
  simp [Tcb.DeferredMore, flush]

theorem returnToListen_deferredMore (t : Tcb) : (returnToListen t).DeferredMore := by
  simp [Tcb.DeferredMore, returnToListen]

theorem enterTimeWait_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (enterTimeWait t).DeferredMore := h

theorem startSyn_deferredMore (t : Tcb) (iss : Int) (passive : Bool) (h : t.DeferredMore) :
    (startSyn t iss passive).1.DeferredMore := h

theorem negotiate_deferredMore (t : Tcb) (c : Choice) (p : Segment) (h : t.DeferredMore) :
    (negotiate t c p).DeferredMore := h

theorem finishHandshake_deferredMore (t : Tcb) (c : Choice) (h : t.DeferredMore) :
    (finishHandshake t c).DeferredMore := by
  unfold finishHandshake
  split <;> exact h

theorem updateRecent_deferredMore (t : Tcb) (p : Segment) (h : t.DeferredMore) :
    (updateRecent t p).DeferredMore := by
  unfold updateRecent
  repeat' (first | exact h | split)

theorem receiveText_deferredMore (t : Tcb) (p : Segment) (h : t.DeferredMore) :
    (receiveText t p).1.DeferredMore := by
  unfold receiveText
  repeat' (first | exact h | split)

theorem settleFin_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (settleFin t).DeferredMore := by
  unfold settleFin
  split <;> exact h

theorem takeFin_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (takeFin t).DeferredMore := settleFin_deferredMore _ h

theorem receiveFin_deferredMore (t : Tcb) (p : Segment) (h : t.DeferredMore) :
    (receiveFin t p).1.DeferredMore := by
  unfold receiveFin
  dsimp only
  repeat' (first | exact h | exact takeFin_deferredMore t h | split)

theorem receiveUrgent_deferredMore (t : Tcb) (p : Segment) (h : t.DeferredMore) :
    (receiveUrgent t p).1.DeferredMore := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact h

theorem receiveData_deferredMore (t : Tcb) (p : Segment) (h : t.DeferredMore) :
    (receiveData t p).1.DeferredMore := by
  unfold receiveData
  dsimp only
  apply receiveFin_deferredMore
  apply receiveText_deferredMore
  repeat' (first | exact receiveUrgent_deferredMore t p h | split)

theorem acknowledge_deferredMore (t : Tcb) (c : Choice) (need : AckNeed)
    (h : t.DeferredMore) : (acknowledge t c need).1.DeferredMore := by
  unfold acknowledge
  repeat' (first | exact h | split)

theorem challenge_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (challenge t).1.DeferredMore := by
  unfold challenge
  dsimp only
  repeat' (first | exact h | split)

theorem updatePath_deferredMore (t : Tcb) (mtu : Nat) (h : t.DeferredMore) :
    (updatePath t mtu).DeferredMore := h

theorem reactEcn_deferredMore (before after : Tcb) (p : Segment) (h : after.DeferredMore) :
    (reactEcn before after p).DeferredMore := by
  unfold reactEcn
  repeat' (first | exact h | split)

theorem ackWindow_deferredMore (t : Tcb) (p : Segment) (ack : Int) (u : Tcb)
    (h : u.DeferredMore) : (ackWindow t p ack u).DeferredMore := by
  unfold ackWindow
  split <;> exact h

theorem ackFin_deferredMore (t : Tcb) (ack : Int) (u : Tcb) (h : u.DeferredMore) :
    (ackFin t ack u).DeferredMore := by
  unfold ackFin
  repeat' (first | exact h | exact flush_deferredMore u .closed | split)

theorem retransmitHead_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (retransmitHead t).1.DeferredMore := by
  rcases retransmitHead_cases t with same | ⟨s, rest, kept, tail, timing, last, _, same, _⟩
  · rw [same]; exact h
  · rw [same]; exact h

theorem takeTimestampSample_deferredMore (t : Tcb) (p : Segment) (ack : Int)
    (h : t.DeferredMore) : (takeTimestampSample t p ack).DeferredMore := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact h

theorem ackAdvance_deferredMore (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.DeferredMore) : (ackAdvance t c p ack).DeferredMore := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_deferredMore t p ack h
  · exact h

theorem sendFin_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (sendFin t).1.DeferredMore := by
  unfold sendFin
  split <;> exact h

theorem dispatch_deferredMore (t : Tcb) (c : Choice) (count : Nat) (h : t.DeferredMore) :
    (dispatch t c count).1.DeferredMore := by
  unfold dispatch
  dsimp only
  split <;> exact sendFin_deferredMore _ h

theorem receiveAck_deferredMore (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.DeferredMore) : (receiveAck t c p ack).1.DeferredMore := by
  have hu := ackFin_deferredMore t ack _
    (ackWindow_deferredMore t p ack _
      (reactEcn_deferredMore t _ p (ackAdvance_deferredMore t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first
    | exact hu
    | exact retransmitHead_deferredMore _ hu
    | exact dispatch_deferredMore _ _ _ hu
    | exact dispatch_deferredMore _ _ _ (retransmitHead_deferredMore _ hu)
    | split)

theorem retainedData_deferredMore (t : Tcb) (ack : Int) (u : Tcb) (h : u.DeferredMore) :
    (retainedData t ack u).1.DeferredMore := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_deferredMore _ _ h | split)

theorem ackStart_deferredMore (t : Tcb) (c : Choice) (ack : Int) (h : t.DeferredMore) :
    (ackStart t c ack).DeferredMore := by
  unfold ackStart
  dsimp only
  repeat' (first | exact h | with_reducible apply finishHandshake_deferredMore | split)

theorem completeAck_deferredMore (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : t.DeferredMore) : (completeAck t c p ack).1.DeferredMore := by
  unfold completeAck
  dsimp only
  apply acknowledge_deferredMore
  apply receiveData_deferredMore
  apply retainedData_deferredMore
  apply receiveAck_deferredMore
  split <;> exact ackStart_deferredMore t c ack h

theorem receiveAccepted_deferredMore (t : Tcb) (c : Choice) (p : Segment)
    (h : t.DeferredMore) : (receiveAccepted t c p).1.DeferredMore := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_deferredMore t c p _ h | split)

theorem receiveReset_deferredMore (t : Tcb) : (receiveReset t).1.DeferredMore := by
  unfold receiveReset
  repeat' (first | exact returnToListen_deferredMore t | split)

theorem receiveSynchronized_deferredMore (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.DeferredMore) : (receiveSynchronized t c p ce).1.DeferredMore := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_deferredMore t
    | exact challenge_deferredMore t h
    | exact returnToListen_deferredMore t
    | exact updateRecent_deferredMore t p h
    | with_reducible apply receiveAccepted_deferredMore
    | split)

theorem receiveSegment_deferredMore (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (ce : Bool) (h : t.DeferredMore) : (receiveSegment t c p iss ce).1.DeferredMore := by
  unfold receiveSegment
  split
  · split
    · apply startSyn_deferredMore
      exact negotiate_deferredMore (flush t .listen) c p (flush_deferredMore t .listen)
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first | exact h | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact flush_deferredMore t .closed
      · exact h
    split
    · split
      · exact retransmitHead_deferredMore _ (negotiate_deferredMore t c p h)
      · split
        · apply receiveData_deferredMore
          apply finishHandshake_deferredMore
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          exact negotiate_deferredMore t c p h
        · exact h
    · exact h
  · exact receiveSynchronized_deferredMore t c p ce h

theorem reject_deferredMore (t : Tcb) : (reject t).1.DeferredMore := flush_deferredMore t .closed

theorem abort_deferredMore (t : Tcb) (h : t.DeferredMore) : (abort t).1.DeferredMore := by
  unfold abort
  repeat' (first
    | exact h
    | exact reject_deferredMore t
    | split)

theorem deliver_deferredMore (t : Tcb) (h : t.DeferredMore) : (deliver t).1.DeferredMore := by
  unfold deliver
  dsimp only
  repeat' (first | exact h | split)

theorem zeroWindowProbe_deferredMore (t : Tcb) (h : t.DeferredMore) :
    (zeroWindowProbe t).1.DeferredMore := by
  unfold zeroWindowProbe
  split <;> exact h

theorem sendKeepAlive_deferredMore (t : Tcb) (c : Choice) (h : t.DeferredMore) :
    (sendKeepAlive t c).1.DeferredMore := by
  unfold sendKeepAlive
  split
  · exact flush_deferredMore t .closed
  · exact h

theorem poll_deferredMore (t : Tcb) (c : Choice) (h : t.DeferredMore) :
    (poll t c).1.DeferredMore := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact flush_deferredMore t .closed
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact flush_deferredMore t .closed
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact flush_deferredMore t .closed
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact flush_deferredMore t .closed
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply Tcb.DeferredMore.congr (t := (retransmitHead _).1) ?_ rfl
    exact retransmitHead_deferredMore _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_deferredMore t h
    | exact sendKeepAlive_deferredMore t c h
    | (apply Tcb.DeferredMore.congr (t := (dispatch _ c _).1) ?_ rfl
       exact dispatch_deferredMore _ _ _ h)
    | split)

theorem receiveIcmp_deferredMore (t : Tcb) (e : IcmpError) (h : t.DeferredMore) :
    (receiveIcmp t e).1.DeferredMore := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact flush_deferredMore t .closed | split)

theorem holdAcks_deferredMore (more : Bool) (r : Tcb × List Effect × Bool)
    (h : r.1.DeferredMore) :
    (holdAcks more r).1.DeferredMore := by
  cases more with
  | false => simp [Tcb.DeferredMore, holdAcks]
  | true =>
    intro s mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h s mem
    · obtain ⟨effect, _, eq⟩ := List.mem_filterMap.mp mem
      cases effect with
      | segment p =>
        dsimp only at eq
        split at eq
        · rename_i selected
          cases Option.some.inj eq
          have guard := selected
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at guard
          exact ⟨guard.1.1, guard.1.2, guard.2⟩
        · cases eq
      | _ => cases eq

theorem finishEffects_deferredMore (before t : Tcb) (effects : List Effect)
    (h : t.DeferredMore) : (finishEffects before t effects).1.DeferredMore := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.DeferredMore)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_deferredMore (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.DeferredMore) :
    (finalize before c refresh after effects).1.DeferredMore := by
  unfold finalize
  dsimp only
  exact finishEffects_deferredMore before _ _ h

theorem stepCore_deferredMore (t : Tcb) (c : Choice) (ev : Event) (h : t.DeferredMore) :
    (stepCore t c ev).1.DeferredMore := by
  cases ev with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_deferredMore
      apply Tcb.DeferredMore.congr (t := (receiveSegment _ c a.segment iss a.ce).1) ?_ rfl
      apply receiveSegment_deferredMore
      apply updatePath_deferredMore
      split <;> exact h
    · exact holdAcks_deferredMore _ _ h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact flush_deferredMore t .closed
      | exact abort_deferredMore t h
      | exact deliver_deferredMore t h
      | exact poll_deferredMore t c h
      | exact receiveIcmp_deferredMore t _ h
      | with_reducible apply sendFin_deferredMore
      | with_reducible apply dispatch_deferredMore
      | with_reducible apply receiveSegment_deferredMore
      | (apply Tcb.DeferredMore.congr (t := (dispatch _ c _).1) ?_ rfl
         apply dispatch_deferredMore
         exact updatePath_deferredMore t _ h)
      | split)

theorem step_deferredMore (t : Tcb) (c : Choice) (time : Tick) (ev : Event)
    (h : t.DeferredMore) : (step t c time ev).1.DeferredMore := by
  unfold step
  dsimp only
  apply finalize_deferredMore
  split
  · exact h
  · exact stepCore_deferredMore _ c ev h

theorem initial_deferredMore (config : Tcb) (recovery : Bool) :
    (initial config recovery).DeferredMore := by
  simp [Tcb.DeferredMore, initial]

/-- Returning to LISTEN needs the bounds on queued urgent data even before the return. -/
theorem returnToListen_upQueued_counterexample :
    let t : Tcb := { state := .synReceived, passive := true, sndUp := some (-1) }
    t.UpQueued ∧ ¬(returnToListen t).UpQueued := by
  dsimp only
  constructor
  · simp [Tcb.UpQueued, holdsSequence]
  · intro h
    have bad := h rfl (-1) rfl
    norm_num [returnToListen] at bad

/-- A reset can expose the same missing premise in the whole segment handler. -/
theorem receiveSegment_upQueued_counterexample :
    let t : Tcb := { state := .synReceived, passive := true, sndUp := some (-1) }
    let p := message (rst := true)
    t.UpQueued ∧ ¬(receiveSegment t {} p (2 ^ 32) false).1.UpQueued := by
  dsimp only
  constructor
  · simp [Tcb.UpQueued, holdsSequence]
  · intro h
    have bad := h rfl (-1) rfl
    change (0 : Int) ≤ -1 ∧ _ at bad
    omega

/-- A standalone persist probe in CLOSED can consume queued urgent text. -/
theorem zeroWindowProbe_upQueued_counterexample :
    let t : Tcb := { sndUp := some 0, unsent := [0] }
    t.UpQueued ∧ ¬(zeroWindowProbe t).1.UpQueued := by
  dsimp only
  constructor
  · norm_num [Tcb.UpQueued, holdsSequence]
  · intro h
    have bad := h rfl 0 rfl
    change (1 : Int) ≤ 0 ∧ _ at bad
    omega

/-- Sending the FIN advances past an urgent endpoint even though text sending stops. -/
theorem sendFin_sending_upQueued_counterexample :
    let t : Tcb := { state := .established, closeQueued := true, sndWindow := 1, sndUp := some 0 }
    let u := (sendFin t).1
    (sending t = false → ∀ p, t.sndUp = some p →
      t.sndNext ≤ p ∧ p ≤ t.sndNext + t.unsent.length) ∧
    ¬(sending u = false → ∀ p, u.sndUp = some p →
      u.sndNext ≤ p ∧ p ≤ u.sndNext + u.unsent.length) := by
  dsimp only
  constructor
  · simp [sending]
  · intro h
    have bad := h rfl 0 rfl
    change (1 : Int) ≤ 0 ∧ _ at bad
    omega

/-- The configuration predicate supplies a lower path bound but no upper bound. -/
theorem initial_pathMtu_counterexample :
    let config : Tcb := { pathMtu := 2 ^ 32 }
    ValidConfig (initial config false) ∧ ¬(initial config false).pathMtu < 2 ^ 32 := by
  dsimp only
  constructor
  · norm_num [ValidConfig, initial, retryDuration, boundRto, Tcb.ipOptionBytes]
  · decide

#print axioms step_more
#print axioms initial_more
#print axioms step_deferredMore
#print axioms initial_deferredMore
#print axioms returnToListen_upQueued_counterexample
#print axioms receiveSegment_upQueued_counterexample
#print axioms zeroWindowProbe_upQueued_counterexample
#print axioms sendFin_sending_upQueued_counterexample
#print axioms initial_pathMtu_counterexample

end TcpSpec
