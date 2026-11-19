import TcpEngineSpec.SendShort

/-!
# The retransmission queue's counts never rise from the head back

`Tcb.SentOrder` (SendOutDef.lean, T0 07:44 ruling 1): every writer of the
retransmission queue keeps it. `startSyn`, `dispatch`, `sendFin` and
`zeroWindowProbe` append an entry sent once; `retransmitHead` adds one to
the head's count, and its split tail keeps the head's old count; an
acknowledgment filters the queue and trims entries (`Sent.after` keeps the
count); the timeout and path probe marks change no count; flush and the
return to LISTEN empty it. Every other function leaves the queue as it
was.
-/

namespace TcpSpec

set_option autoImplicit false

namespace SentOrder

theorem of_out {t u : Tcb} (h : t.SentOrder) (e : u.outstanding = t.outstanding) :
    u.SentOrder := by
  unfold Tcb.SentOrder
  rw [e]
  exact h

theorem of_nil {u : Tcb} (e : u.outstanding = []) : u.SentOrder := by
  unfold Tcb.SentOrder
  rw [e]
  exact ⟨List.Pairwise.nil, fun _ m => absurd m List.not_mem_nil⟩

theorem of_same {t u : Tcb} (h : t.SentOrder) (s : SendShort.Same t u) : u.SentOrder :=
  s.sent.elim (of_out h) of_nil

/-- An entry sent once goes at the end. -/
theorem append {t u : Tcb} (h : t.SentOrder) (s : Sent) (one : s.transmissions = 1)
    (e : u.outstanding = t.outstanding ++ [s]) : u.SentOrder := by
  unfold Tcb.SentOrder
  rw [e]
  refine ⟨List.pairwise_append.mpr ⟨h.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    rw [one]
    exact h.2 a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.2 x hx
    · rw [List.mem_singleton] at hx
      subst hx
      omega

/-- A map that keeps every count. -/
theorem map {t u : Tcb} (h : t.SentOrder) (f : Sent → Sent)
    (keep : ∀ s, (f s).transmissions = s.transmissions)
    (e : u.outstanding = t.outstanding.map f) : u.SentOrder := by
  unfold Tcb.SentOrder
  rw [e]
  refine ⟨List.pairwise_map.mpr (h.1.imp fun r => by rw [keep, keep]; exact r), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [keep]
  exact h.2 y hy

/-- An acknowledgment: the entries it does not cover, trimmed. -/
theorem filter_after {t u : Tcb} (h : t.SentOrder) (q : Sent → Bool) (ack : Int)
    (e : u.outstanding = (t.outstanding.filter q).map (fun s => s.after ack)) : u.SentOrder := by
  unfold Tcb.SentOrder
  rw [e]
  refine ⟨List.pairwise_map.mpr ((h.1.filter q).imp fun r => r), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h.2 y (List.mem_of_mem_filter hy)

/-- A mark on the head entry that keeps its count. -/
theorem head_mark {t u : Tcb} (h : t.SentOrder) (f : Sent → Sent)
    (keep : ∀ s, (f s).transmissions = s.transmissions)
    (e : u.outstanding = match t.outstanding with
      | [] => []
      | s :: rest => f s :: rest) : u.SentOrder := by
  unfold Tcb.SentOrder at *
  rw [e]
  revert h
  cases t.outstanding with
  | nil => intro _; exact ⟨List.Pairwise.nil, fun _ m => absurd m List.not_mem_nil⟩
  | cons s rest =>
    intro h
    obtain ⟨hp, hpos⟩ := h
    rw [List.pairwise_cons] at hp
    refine ⟨List.pairwise_cons.mpr ⟨fun b hb => by rw [keep]; exact hp.1 b hb, hp.2⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e, keep]; exact hpos s (List.mem_cons_self ..)
    · exact hpos x (List.mem_cons_of_mem _ e)

/-- The retransmitted head, sent once more, before a tail that keeps its
old count and the rest. -/
theorem retransmitted {s k : Sent} {rest tail : List Sent}
    (hp : (s :: rest).Pairwise (fun a b => b.transmissions ≤ a.transmissions))
    (hpos : ∀ x ∈ s :: rest, 1 ≤ x.transmissions)
    (hk : k.transmissions = s.transmissions + 1)
    (tl : tail = [] ∨ ∃ x, tail = [x] ∧ x.transmissions = s.transmissions) :
    (k :: (tail ++ rest)).Pairwise (fun a b => b.transmissions ≤ a.transmissions) ∧
      ∀ x ∈ k :: (tail ++ rest), 1 ≤ x.transmissions := by
  rw [List.pairwise_cons] at hp
  have hs := hpos s (List.mem_cons_self ..)
  refine ⟨List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    rw [hk]
    rcases List.mem_append.mp hb with hb | hb
    · rcases tl with e | ⟨x, e, ex⟩
      · rw [e] at hb; exact absurd hb List.not_mem_nil
      · rw [e, List.mem_singleton] at hb; rw [hb, ex]; omega
    · have := hp.1 b hb; omega
  · rcases tl with e | ⟨x, e, ex⟩
    · rw [e, List.nil_append]; exact hp.2
    · rw [e, List.singleton_append, List.pairwise_cons]
      exact ⟨fun b hb => by rw [ex]; exact hp.1 b hb, hp.2⟩
  · intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e, hk]; omega
    · rcases List.mem_append.mp e with e | e
      · rcases tl with t0 | ⟨y, t0, ey⟩
        · rw [t0] at e; exact absurd e List.not_mem_nil
        · rw [t0, List.mem_singleton] at e; rw [e, ey]; exact hs
      · exact hpos x (List.mem_cons_of_mem _ e)

end SentOrder

open SentOrder

theorem startSyn_sentOrder (t : Tcb) (iss : Int) (passive : Bool) :
    (startSyn t iss passive).1.SentOrder := by
  unfold Tcb.SentOrder
  refine ⟨List.pairwise_singleton _ _, fun x hx => ?_⟩
  simp only [startSyn, List.mem_singleton] at hx
  rw [hx]

theorem retransmitHead_sentOrder (t : Tcb) (h : t.SentOrder) : (retransmitHead t).1.SentOrder := by
  unfold retransmitHead
  split
  · exact h
  · rename_i s rest hs
    have h' : (s :: rest).Pairwise (fun a b => b.transmissions ≤ a.transmissions) ∧
        ∀ x ∈ s :: rest, 1 ≤ x.transmissions := by
      rw [← hs]; exact h
    dsimp only
    split_ifs <;> first
      | exact h
      | exact retransmitted h'.1 h'.2 rfl (Or.inl rfl)
      | exact retransmitted h'.1 h'.2 rfl (Or.inr ⟨_, rfl, rfl⟩)

theorem ackAdvance_sentOrder (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SentOrder) :
    (ackAdvance t c p ack).SentOrder := by
  unfold ackAdvance
  dsimp only
  split_ifs <;> first
    | exact h
    | exact filter_after h _ ack rfl

theorem sendFin_sentOrder (t : Tcb) (h : t.SentOrder) : (sendFin t).1.SentOrder := by
  unfold sendFin
  split
  · exact append h _ rfl rfl
  · exact h

theorem dispatch_sentOrder (t : Tcb) (c : Choice) (count : Nat) (h : t.SentOrder) :
    (dispatch t c count).1.SentOrder := by
  unfold dispatch
  dsimp only
  split
  · exact sendFin_sentOrder _ (append h _ rfl rfl)
  · exact sendFin_sentOrder t h

theorem ackWindow_sentOrder (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) (h : u.SentOrder) :
    (ackWindow t p ack u).SentOrder := of_same h (SendShort.ackWindow_same t p ack u)

theorem ackFin_sentOrder (t : Tcb) (ack : Int) (u : Tcb) (h : u.SentOrder) :
    (ackFin t ack u).SentOrder := by
  unfold ackFin
  repeat' (first | exact h | exact of_nil rfl | split)

theorem reactEcn_sentOrder (before after : Tcb) (p : Segment) (h : after.SentOrder) :
    (reactEcn before after p).SentOrder := of_same h (SendShort.reactEcn_same before after p)

theorem receiveAck_sentOrder (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SentOrder) :
    (receiveAck t c p ack).1.SentOrder := by
  have hu := ackFin_sentOrder t ack _
    (ackWindow_sentOrder t p ack _ (reactEcn_sentOrder t _ p (ackAdvance_sentOrder t c p ack h)))
  unfold receiveAck
  dsimp only
  repeat' (first | exact hu | exact retransmitHead_sentOrder _ hu |
    exact dispatch_sentOrder _ _ _ hu |
    exact dispatch_sentOrder _ _ _ (retransmitHead_sentOrder _ hu) | split)

theorem receiveReset_sentOrder (t : Tcb) : (receiveReset t).1.SentOrder := by
  unfold receiveReset
  repeat' (first | exact of_nil rfl | split)

theorem receiveData_sentOrder (t : Tcb) (p : Segment) (h : t.SentOrder) :
    (receiveData t p).1.SentOrder := of_same h (SendShort.receiveData_same t p)

theorem retainedData_sentOrder (t : Tcb) (ack : Int) (u : Tcb) (h : u.SentOrder) :
    (retainedData t ack u).1.SentOrder := by
  unfold retainedData
  repeat' (first | exact h | exact receiveData_sentOrder _ _ h | split)

theorem ackStart_sentOrder (t : Tcb) (c : Choice) (ack : Int) (h : t.SentOrder) :
    (ackStart t c ack).SentOrder := of_same h (SendShort.ackStart_same t c ack)

theorem completeAck_sentOrder (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SentOrder) :
    (completeAck t c p ack).1.SentOrder := by
  unfold completeAck
  dsimp only
  apply of_same _ (SendShort.acknowledge_same _ c _)
  apply receiveData_sentOrder
  apply retainedData_sentOrder
  apply receiveAck_sentOrder
  split <;> exact ackStart_sentOrder t c ack h

theorem receiveAccepted_sentOrder (t : Tcb) (c : Choice) (p : Segment) (h : t.SentOrder) :
    (receiveAccepted t c p).1.SentOrder := by
  unfold receiveAccepted
  repeat' (first | exact h | exact completeAck_sentOrder t c p _ h | split)

theorem updateRecent_sentOrder (t : Tcb) (p : Segment) (h : t.SentOrder) :
    (updateRecent t p).SentOrder := of_same h (SendShort.updateRecent_same t p)

theorem receiveSynchronized_sentOrder (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.SentOrder) : (receiveSynchronized t c p ce).1.SentOrder := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact h
    | exact receiveReset_sentOrder t
    | exact of_same h (SendShort.challenge_same t)
    | exact of_nil rfl
    | exact updateRecent_sentOrder t p h
    | exact receiveAccepted_sentOrder _ c _ (updateRecent_sentOrder t p h)
    | split)

theorem receiveSegment_sentOrder (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (h : t.SentOrder) : (receiveSegment t c p iss ce).1.SentOrder := by
  unfold receiveSegment
  split
  · split
    · exact startSyn_sentOrder _ iss true
    · exact h
  split
  · exact h
  · exact h
  · dsimp only
    repeat' (first
      | exact h
      | exact startSyn_sentOrder _ iss true
      | split)
  · dsimp only
    split
    · exact h
    split
    · split
      · exact of_nil rfl
      · exact h
    split
    · split
      · exact retransmitHead_sentOrder _ h
      · split
        · apply receiveData_sentOrder
          apply of_same _ (SendShort.finishHandshake_same _ c)
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          unfold Tcb.SentOrder
          exact ⟨h.1.filter _, fun x hx => h.2 x (List.mem_of_mem_filter hx)⟩
        · exact h
    · exact h
  · exact receiveSynchronized_sentOrder t c p ce h

theorem deliver_sentOrder (t : Tcb) (h : t.SentOrder) : (deliver t).1.SentOrder := by
  unfold deliver
  dsimp only
  repeat' (first | exact h | split)

theorem zeroWindowProbe_sentOrder (t : Tcb) (h : t.SentOrder) :
    (zeroWindowProbe t).1.SentOrder := by
  unfold zeroWindowProbe
  split
  · exact h
  · exact append h _ rfl rfl

theorem sendKeepAlive_sentOrder (t : Tcb) (c : Choice) (h : t.SentOrder) :
    (sendKeepAlive t c).1.SentOrder := by
  unfold sendKeepAlive
  split
  · exact of_nil rfl
  · exact h

theorem poll_sentOrder (t : Tcb) (c : Choice) (h : t.SentOrder) : (poll t c).1.SentOrder := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact of_nil rfl
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact of_nil rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact of_nil rfl
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact of_nil rfl
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    refine head_mark ?_ (fun s => { s with timeoutSent := true }) (fun _ => rfl) rfl
    exact retransmitHead_sentOrder _ h
  simp only [h4, ↓reduceIte]
  repeat' (first
    | exact h
    | exact zeroWindowProbe_sentOrder t h
    | exact sendKeepAlive_sentOrder t c h
    | exact dispatch_sentOrder _ c _ h
    | split)

theorem receiveIcmp_sentOrder (t : Tcb) (e : IcmpError) (h : t.SentOrder) :
    (receiveIcmp t e).1.SentOrder := by
  unfold receiveIcmp
  dsimp only
  repeat' (first | exact h | exact of_nil rfl | split)

theorem holdAcks_sentOrder (more : Bool) (r : Tcb × List Effect × Bool) (h : r.1.SentOrder) :
    (holdAcks more r).1.SentOrder := by
  unfold holdAcks
  split <;> exact h

theorem abort_sentOrder (t : Tcb) (h : t.SentOrder) : (abort t).1.SentOrder := by
  unfold abort
  repeat' (first | exact h | exact of_nil rfl | split)

theorem finishEffects_sentOrder (before t : Tcb) (effects : List Effect) (h : t.SentOrder) :
    (finishEffects before t effects).1.SentOrder := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.SentOrder)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_sentOrder (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.SentOrder) :
    (finalize before c refresh after effects).1.SentOrder := by
  unfold finalize
  dsimp only
  exact finishEffects_sentOrder before _ _ h

theorem stepCore_sentOrder (t : Tcb) (c : Choice) (e : Event) (h : t.SentOrder) :
    (stepCore t c e).1.SentOrder := by
  cases e with
  | segment a iss =>
    dsimp only [stepCore]
    split
    · apply holdAcks_sentOrder
      show ({ (receiveSegment _ c a.segment iss a.ce).1 with
        lastReceived := t.now, keepProbes := 0, keepAt := none }).SentOrder
      exact receiveSegment_sentOrder _ c a.segment iss a.ce (by split <;> exact h)
    · exact holdAcks_sentOrder _ _ h
  | probePath mtu =>
    dsimp only [stepCore]
    by_cases allowed : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
        mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [allowed, and_self, ↓reduceIte]
      refine map ?_ (fun s => if t.sndNext = s.start ∧ ¬s.data.isEmpty then
        { s with probeMtu := some mtu } else s) (fun s => by split <;> rfl) rfl
      exact dispatch_sentOrder _ c _ h
    · simp only [allowed, ↓reduceIte]
      exact h
  | _ =>
    dsimp only [stepCore, quiet]
    repeat' (first
      | exact h
      | exact of_nil rfl
      | exact startSyn_sentOrder _ _ _
      | exact receiveSegment_sentOrder _ c _ _ _ h
      | exact sendFin_sentOrder _ h
      | exact abort_sentOrder t h
      | exact deliver_sentOrder t h
      | exact dispatch_sentOrder t c _ h
      | exact poll_sentOrder t c h
      | exact receiveIcmp_sentOrder t _ h
      | split)

theorem step_sentOrder (t : Tcb) (c : Choice) (time : Tick) (e : Event) (h : t.SentOrder) :
    (step t c time e).1.SentOrder := by
  unfold step
  dsimp only
  apply finalize_sentOrder
  split
  · exact h
  · exact stepCore_sentOrder _ c e h

theorem initial_sentOrder (config : Tcb) (recovery : Bool) :
    (initial config recovery).SentOrder :=
  of_nil rfl

#print axioms retransmitHead_sentOrder
#print axioms receiveSegment_sentOrder
#print axioms poll_sentOrder
#print axioms stepCore_sentOrder
#print axioms step_sentOrder
#print axioms initial_sentOrder

end TcpSpec
