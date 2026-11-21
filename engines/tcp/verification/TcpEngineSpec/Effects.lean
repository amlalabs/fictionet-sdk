import TcpEngineSpec.Shell

/-!
The reserve for one input (Fable's completion plan, decision 3,
`effects_bound`): every event but `finishBatch` queues at most
`engineReserve.ip` requests for IP, counting the segments it defers and
releases together, and at most `engineReserve.user` results for the
application. Counted from the branches of `stepCore`, `finalize` and
`finishEffects`.

Two families of lemmas, one per spec function:
- `*_calm`: no function but `holdAcks` adds a deferred segment or starts a
  batch (`Tcb.Calm`);
- `*_fx`: how many requests and results each function queues (`Fx`).
-/

namespace TcpSpec

/-! ## Calm: only arrivals defer segments -/

theorem Tcb.Calm.refl (t : Tcb) : Tcb.Calm t t := Tcb.Calm.same rfl rfl

theorem Tcb.Calm.trans {t u v : Tcb} (h₁ : Tcb.Calm t u) (h₂ : Tcb.Calm u v) : Tcb.Calm t v :=
  ⟨h₂.1.trans h₁.1, fun b => h₁.2.1 (h₂.2.1 b), h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem returnToListen_calm (t : Tcb) : Tcb.Calm t (returnToListen t) :=
  ⟨by simp [returnToListen], fun b => b, rfl, rfl⟩

theorem enterTimeWait_calm (t : Tcb) : Tcb.Calm t (enterTimeWait t) := Tcb.Calm.refl t

theorem calm_ite' {t : Tcb} {p : Prop} [Decidable p] {a b : Tcb}
    (ha : Tcb.Calm t a) (hb : Tcb.Calm t b) : Tcb.Calm t (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem negotiate_calm (t : Tcb) (c : Choice) (p : Segment) : Tcb.Calm t (negotiate t c p) :=
  Tcb.Calm.refl t

theorem updateRecent_calm (t : Tcb) (p : Segment) : Tcb.Calm t (updateRecent t p) := by
  unfold updateRecent
  split
  · exact calm_ite' (Tcb.Calm.refl t) (calm_ite' (Tcb.Calm.refl t) (Tcb.Calm.refl t))
  · exact Tcb.Calm.refl t

theorem takeSample_calm (t : Tcb) (ack : Int) : Tcb.Calm t (takeSample t ack) := by
  unfold takeSample
  dsimp only
  split
  · exact calm_ite' (Tcb.Calm.refl t) (Tcb.Calm.refl t)
  · exact Tcb.Calm.refl t

theorem takeTimestampSample_calm (t : Tcb) (p : Segment) (ack : Int) :
    Tcb.Calm t (takeTimestampSample t p ack) := by
  unfold takeTimestampSample
  refine calm_ite' (Tcb.Calm.refl t) (calm_ite' (takeSample_calm t ack) ?_)
  split
  · exact takeSample_calm t ack
  · split
    · exact takeSample_calm t ack
    · exact Tcb.Calm.refl t

theorem finishHandshake_calm (t : Tcb) (c : Choice) : Tcb.Calm t (finishHandshake t c) :=
  calm_ite' (Tcb.Calm.refl t) (Tcb.Calm.refl t)

theorem ackAdvance_calm (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Tcb.Calm t (ackAdvance t c p ack) := by
  unfold ackAdvance
  dsimp only
  split
  · exact takeTimestampSample_calm t p ack
  · exact Tcb.Calm.refl t

theorem ackWindow_calm (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Tcb.Calm u (ackWindow t p ack u) :=
  calm_ite' (Tcb.Calm.refl u) (Tcb.Calm.refl u)

theorem ackFin_calm (t : Tcb) (ack : Int) (u : Tcb) : Tcb.Calm u (ackFin t ack u) := by
  unfold ackFin
  split
  · split
    · exact Tcb.Calm.refl u
    · exact enterTimeWait_calm u
    · exact flush_calm u _
    · exact Tcb.Calm.refl u
  · exact Tcb.Calm.refl u

theorem reactEcn_calm (before after : Tcb) (p : Segment) :
    Tcb.Calm after (reactEcn before after p) := by
  unfold reactEcn
  dsimp only
  exact calm_ite' (Tcb.Calm.refl after) (calm_ite' (Tcb.Calm.refl after) (Tcb.Calm.refl after))

theorem ackStart_calm (t : Tcb) (c : Choice) (ack : Int) : Tcb.Calm t (ackStart t c ack) := by
  unfold ackStart
  dsimp only
  have initial : Tcb.Calm t (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) :=
    calm_ite' (Tcb.Calm.refl t) (Tcb.Calm.refl t)
  exact calm_ite' (initial.trans (finishHandshake_calm _ c)) initial

theorem takeFin_calm (t : Tcb) : Tcb.Calm t (takeFin t) := by
  unfold takeFin settleFin
  exact calm_ite' (Tcb.Calm.refl t) (Tcb.Calm.refl t)

theorem receiveText_calm (t : Tcb) (p : Segment) : Tcb.Calm t (receiveText t p).1 := by
  unfold receiveText
  dsimp only
  split
  · exact Tcb.Calm.refl t
  · split
    · exact Tcb.Calm.refl t
    · exact Tcb.Calm.refl t

theorem receiveUrgent_calm (t : Tcb) (p : Segment) : Tcb.Calm t (receiveUrgent t p).1 := by
  unfold receiveUrgent
  split
  · exact Tcb.Calm.refl t
  · dsimp only
    split
    · exact Tcb.Calm.refl t
    · split
      · exact Tcb.Calm.refl t
      · exact Tcb.Calm.refl t

theorem calmIte {β : Type} {t : Tcb} {p : Prop} [Decidable p] {a b : Tcb × β}
    (ha : Tcb.Calm t a.1) (hb : Tcb.Calm t b.1) : Tcb.Calm t (if p then a else b).1 := by
  split
  · exact ha
  · exact hb

theorem receiveFin_calm (t : Tcb) (p : Segment) : Tcb.Calm t (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  exact calmIte (calmIte (takeFin_calm t) (takeFin_calm t))
    (calmIte (Tcb.Calm.refl t) (calmIte (enterTimeWait_calm t)
      (calmIte (Tcb.Calm.refl t) (Tcb.Calm.refl t))))

theorem receiveData_calm (t : Tcb) (p : Segment) : Tcb.Calm t (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  refine Tcb.Calm.trans ?_ ((receiveText_calm _ p).trans (receiveFin_calm _ p))
  exact calm_ite' (receiveUrgent_calm t p) (receiveUrgent_calm t p)

theorem acknowledge_calm (t : Tcb) (c : Choice) (need : AckNeed) :
    Tcb.Calm t (acknowledge t c need).1 := by
  unfold acknowledge
  split
  · exact Tcb.Calm.refl t
  · exact Tcb.Calm.refl t
  · split
    · exact Tcb.Calm.refl t
    · exact Tcb.Calm.refl t

theorem challenge_calm (t : Tcb) : Tcb.Calm t (challenge t).1 := by
  unfold challenge
  dsimp only
  exact calmIte (Tcb.Calm.refl t) (Tcb.Calm.refl t)

theorem receiveAck_calm (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Tcb.Calm t (receiveAck t c p ack).1 := by
  have u : Tcb.Calm t (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))) :=
    (((ackAdvance_calm t c p ack).trans (reactEcn_calm t _ p)).trans
      (ackWindow_calm t p ack _)).trans (ackFin_calm t ack _)
  unfold receiveAck
  dsimp only
  refine calmIte ?_ ?_
  · refine Tcb.Calm.trans ?_ (dispatch_calm _ c _)
    exact calmIte (u.trans (retransmitHead_calm _)) u
  · exact calmIte (u.trans (retransmitHead_calm _)) u

theorem retainedData_calm (t : Tcb) (ack : Int) (u : Tcb) :
    Tcb.Calm u (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact Tcb.Calm.refl u
    · exact (Tcb.Calm.same (t := u) (u := { u with retainedSyn := none }) rfl rfl).trans
        (receiveData_calm _ _)
  · exact Tcb.Calm.refl u

theorem completeAck_calm (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Tcb.Calm t (completeAck t c p ack).1 := by
  unfold completeAck
  dsimp only
  refine Tcb.Calm.trans ?_ (acknowledge_calm _ c _)
  refine Tcb.Calm.trans ?_ (receiveData_calm _ p)
  refine Tcb.Calm.trans ?_ (retainedData_calm t ack _)
  refine Tcb.Calm.trans ?_ (receiveAck_calm _ c p ack)
  exact calm_ite' (ackStart_calm t c ack) (ackStart_calm t c ack)

theorem receiveAccepted_calm (t : Tcb) (c : Choice) (p : Segment) :
    Tcb.Calm t (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact Tcb.Calm.refl t
  · split
    · exact Tcb.Calm.refl t
    · exact Tcb.Calm.refl t
    · exact completeAck_calm t c p _

theorem receiveReset_calm (t : Tcb) : Tcb.Calm t (receiveReset t).1 := by
  unfold receiveReset
  exact calmIte (returnToListen_calm t) (calmIte (flush_calm t _) (calmIte (flush_calm t _)
    (calmIte (flush_calm t _) (flush_calm t _))))

theorem receiveSynchronized_calm (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    Tcb.Calm t (receiveSynchronized t c p ce).1 := by
  have accepted : ∀ u : Tcb, Tcb.Calm t u → Tcb.Calm t (receiveAccepted u c (trimSyn t p)).1 :=
    fun u h => h.trans (receiveAccepted_calm u c _)
  unfold receiveSynchronized
  dsimp only
  refine calmIte (Tcb.Calm.refl t) (calmIte (Tcb.Calm.refl t) (calmIte ?_ (calmIte
    (challenge_calm t) (calmIte ((updateRecent_calm t p).trans (enterTimeWait_calm _))
    (calmIte (Tcb.Calm.refl t) (calmIte (returnToListen_calm t) ?_))))))
  · exact calmIte (receiveReset_calm t) (calmIte (challenge_calm t) (Tcb.Calm.refl t))
  · apply accepted
    exact calm_ite' (updateRecent_calm t p) (updateRecent_calm t p)

theorem startSyn_calm (t : Tcb) (iss : Int) (passive : Bool) : Tcb.Calm t (startSyn t iss passive).1 :=
  Tcb.Calm.refl t

theorem receiveSegment_calm (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    Tcb.Calm t (receiveSegment t c p iss ce).1 := by
  unfold receiveSegment
  dsimp only
  refine calmIte (calmIte ?_ (Tcb.Calm.refl t)) ?_
  · exact ((flush_calm t .listen).trans (negotiate_calm _ c p)).trans (startSyn_calm _ iss true)
  · split
    · exact Tcb.Calm.refl t
    · exact Tcb.Calm.refl t
    · refine calmIte (Tcb.Calm.refl t) (calmIte (Tcb.Calm.refl t) (calmIte ?_ (Tcb.Calm.refl t)))
      exact (negotiate_calm t c p).trans (startSyn_calm _ iss true)
    · refine calmIte (Tcb.Calm.refl t) (calmIte (calmIte (flush_calm t _) (Tcb.Calm.refl t))
        (calmIte ?_ (Tcb.Calm.refl t)))
      split
      · exact (negotiate_calm t c p).trans (retransmitHead_calm _)
      · refine calmIte ?_ (Tcb.Calm.refl t)
        refine Tcb.Calm.trans ?_ (receiveData_calm _ p)
        refine Tcb.Calm.trans ?_ (finishHandshake_calm _ c)
        exact (negotiate_calm t c p).trans (takeTimestampSample_calm _ p _)
    all_goals exact receiveSynchronized_calm t c p ce

theorem reject_calm (t : Tcb) : Tcb.Calm t (reject t).1 := flush_calm t _

theorem abort_calm (t : Tcb) : Tcb.Calm t (abort t).1 := by
  unfold abort
  split
  · exact Tcb.Calm.refl t
  · exact reject_calm t
  all_goals exact flush_calm t _

theorem receiveIcmp_calm (t : Tcb) (e : IcmpError) : Tcb.Calm t (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  exact calmIte (Tcb.Calm.refl t) (calmIte (Tcb.Calm.refl t) (calmIte (Tcb.Calm.refl t)
    (calmIte (flush_calm t _) (Tcb.Calm.refl t))))

theorem updatePath_calm (t : Tcb) (mtu : Nat) : Tcb.Calm t (updatePath t mtu) := Tcb.Calm.refl t


/-! ## Counts -/

/-- At most `ip` requests for IP and `user` results for the application. -/
def Fx (ip user : Nat) (es : List Effect) : Prop := ipCount es ≤ ip ∧ userCount es ≤ user

theorem Fx.mono {a b c d : Nat} {es : List Effect} (h : Fx a b es) (ac : a ≤ c) (bd : b ≤ d) :
    Fx c d es :=
  ⟨h.1.trans ac, h.2.trans bd⟩

theorem Fx.append {a b c d : Nat} {xs ys : List Effect} (hx : Fx a b xs) (hy : Fx c d ys) :
    Fx (a + c) (b + d) (xs ++ ys) := by
  unfold Fx at *
  rw [ipCount_append, userCount_append]
  omega

theorem Fx.cons_seg {a b : Nat} {xs : List Effect} (p : Segment) (h : Fx a b xs) :
    Fx (a + 1) b (.segment p :: xs) := by
  have := Fx.append (a := 1) (b := 0) (xs := [.segment p]) (by simp [Fx, ipCount, userCount, Effect.toIp]) h
  simpa [Nat.add_comm] using this

theorem Fx.ofLength {n : Nat} {es : List Effect} (h : es.length ≤ n) : Fx n n es :=
  ⟨(ipCount_le_length es).trans h, (userCount_le_length es).trans h⟩

theorem fxIte {a b : Nat} {p : Prop} [Decidable p] {x y : Tcb × List Effect}
    (hx : Fx a b x.2) (hy : Fx a b y.2) : Fx a b (if p then x else y).2 := by
  split
  · exact hx
  · exact hy

theorem fxIte3 {β : Type} {a b : Nat} {p : Prop} [Decidable p] {x y : Tcb × List Effect × β}
    (hx : Fx a b x.2.1) (hy : Fx a b y.2.1) : Fx a b (if p then x else y).2.1 := by
  split
  · exact hx
  · exact hy

theorem fxList {a b : Nat} {p : Prop} [Decidable p] {x y : List Effect}
    (hx : Fx a b x) (hy : Fx a b y) : Fx a b (if p then x else y) := by
  split
  · exact hx
  · exact hy

/-- A concrete list of effects. -/
macro "fx_list" : tactic =>
  `(tactic| simp [Fx, ipCount, userCount, Effect.toIp, acknowledgment, quiet])

theorem fx_ack (t : Tcb) : Fx 1 0 [acknowledgment t] := by fx_list

theorem resetReply_fx (p : Segment) : Fx 1 0 (resetReply p) := by
  unfold resetReply
  split
  · fx_list
  · split <;> fx_list

theorem acknowledge_fx (t : Tcb) (c : Choice) (need : AckNeed) : Fx 1 0 (acknowledge t c need).2 := by
  unfold acknowledge
  split
  · fx_list
  · fx_list
  · split <;> fx_list

theorem challenge_fx (t : Tcb) : Fx 1 0 (challenge t).2 := by
  unfold challenge
  dsimp only
  exact fxIte (by fx_list) (by fx_list)

theorem receiveUrgent_fx (t : Tcb) (p : Segment) : Fx 0 1 (receiveUrgent t p).2 := by
  unfold receiveUrgent
  split
  · fx_list
  · dsimp only
    refine fxIte (by fx_list) (fxIte (fxList (by fx_list) (by fx_list)) (by fx_list))

theorem receiveFin_fx (t : Tcb) (p : Segment) : Fx 0 1 (receiveFin t p).2.1 := by
  unfold receiveFin
  dsimp only
  exact fxIte3 (fxIte3 (by fx_list) (by fx_list))
    (fxIte3 (by fx_list) (fxIte3 (by fx_list) (fxIte3 (by fx_list) (by fx_list))))

theorem receiveData_fx (t : Tcb) (p : Segment) : Fx 0 2 (receiveData t p).2.1 := by
  unfold receiveData
  dsimp only
  exact Fx.append (receiveUrgent_fx t p) (receiveFin_fx _ p)

theorem retainedData_fx (t : Tcb) (ack : Int) (u : Tcb) : Fx 0 2 (retainedData t ack u).2.1 := by
  unfold retainedData
  split
  · split
    · fx_list
    · exact receiveData_fx _ _
  · fx_list

theorem sendFin_fx (t : Tcb) : Fx 1 0 (sendFin t).2 := by
  unfold sendFin
  split <;> fx_list

theorem dispatch_fx (t : Tcb) (c : Choice) (n : Nat) : Fx 2 0 (dispatch t c n).2 := by
  unfold dispatch
  dsimp only
  split
  · exact Fx.cons_seg _ (sendFin_fx _)
  · exact (sendFin_fx t).mono (by decide) (le_refl _)

theorem retransmitHead_fx (t : Tcb) : Fx 1 0 (retransmitHead t).2 := by
  unfold retransmitHead
  split
  · fx_list
  · dsimp only
    exact fxIte (by fx_list) (by fx_list)

theorem receiveAck_fx (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Fx 4 1 (receiveAck t c p ack).2 := by
  unfold receiveAck
  dsimp only
  have effects : ∀ u : Tcb, Fx 1 1 ([Effect.pathAck (wireSeq ack)] ++
      (if u.state = .closed then [Effect.closed] else [])) := by
    intro u
    exact Fx.append (show Fx 1 0 [Effect.pathAck (wireSeq ack)] by fx_list)
      (fxList (show Fx 0 1 [Effect.closed] by fx_list) (show Fx 0 1 [] by fx_list))
  have result : ∀ u : Tcb, Fx 2 1 (if isDuplicateAck t p ack = true ∧
      (reactEcn t (ackAdvance t c p ack) p).congestion.duplicateAcks = 3 ∧
      ¬t.congestion.fastRecovery = true then
      ((retransmitHead u).1, ([Effect.pathAck (wireSeq ack)] ++
        (if u.state = .closed then [Effect.closed] else [])) ++ (retransmitHead u).2)
    else (u, [Effect.pathAck (wireSeq ack)] ++
        (if u.state = .closed then [Effect.closed] else []))).2 := by
    intro u
    exact fxIte (Fx.append (effects u) (retransmitHead_fx u)) ((effects u).mono (by decide) le_rfl)
  refine fxIte ?_ ?_
  · exact (Fx.append (result _) (dispatch_fx _ c _)).mono (by decide) le_rfl
  · exact (result _).mono (by decide) le_rfl

theorem completeAck_fx (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    Fx 5 6 (completeAck t c p ack).2.1 := by
  unfold completeAck
  dsimp only
  show Fx (0 + 4 + 0 + 0 + 1) (1 + 1 + 2 + 2 + 0) _
  exact Fx.append (Fx.append (Fx.append (Fx.append
    (fxList (show Fx 0 1 [Effect.established] by fx_list) (show Fx 0 1 [] by fx_list))
    (receiveAck_fx _ c p ack)) (retainedData_fx t ack _)) (receiveData_fx _ p))
    (acknowledge_fx _ c _)

theorem receiveAccepted_fx (t : Tcb) (c : Choice) (p : Segment) :
    Fx 5 6 (receiveAccepted t c p).2.1 := by
  unfold receiveAccepted
  split
  · fx_list
  · split
    · fx_list
    · exact (resetReply_fx p).mono (by decide) (by decide)
    · exact completeAck_fx t c p _

theorem receiveReset_fx (t : Tcb) : Fx 0 2 (receiveReset t).2 := by
  unfold receiveReset
  exact fxIte (by fx_list) (fxIte (by fx_list) (fxIte (by fx_list) (fxIte (by fx_list) (by fx_list))))

theorem receiveSynchronized_fx (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) :
    Fx 5 6 (receiveSynchronized t c p ce).2.1 := by
  unfold receiveSynchronized
  dsimp only
  refine fxIte3 (by fx_list) (fxIte3 (by fx_list) (fxIte3 ?_ (fxIte3 ?_ (fxIte3 (by fx_list)
    (fxIte3 (by fx_list) (fxIte3 (by fx_list) (receiveAccepted_fx _ c _)))))))
  · exact fxIte3 ((receiveReset_fx t).mono (by decide) (by decide))
      (fxIte3 ((challenge_fx t).mono (by decide) (by decide)) (by fx_list))
  · exact (challenge_fx t).mono (by decide) (by decide)

theorem startSyn_fx (t : Tcb) (iss : Int) (passive : Bool) : Fx 2 0 (startSyn t iss passive).2 := by
  unfold startSyn
  fx_list

theorem receiveSegment_fx (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool) :
    Fx 5 6 (receiveSegment t c p iss ce).2.1 := by
  unfold receiveSegment
  dsimp only
  refine fxIte3 (fxIte3 ((startSyn_fx _ iss true).mono (by decide) (by decide)) (by fx_list)) ?_
  split
  · exact (resetReply_fx p).mono (by decide) (by decide)
  · fx_list
  · refine fxIte3 (by fx_list) (fxIte3 ((resetReply_fx p).mono (by decide) (by decide))
      (fxIte3 ((startSyn_fx _ iss true).mono (by decide) (by decide)) (by fx_list)))
  · refine fxIte3 ((resetReply_fx p).mono (by decide) (by decide))
      (fxIte3 (fxIte3 (by fx_list) (by fx_list)) (fxIte3 ?_ (by fx_list)))
    split
    · exact (retransmitHead_fx _).mono (by decide) (by decide)
    · refine fxIte3 ?_ (by fx_list)
      refine Fx.mono (a := 0 + 0 + 1) (b := 1 + 2 + 0) ?_ (by decide) (by decide)
      exact Fx.append (Fx.append (show Fx 0 1 [Effect.established] by fx_list)
        (receiveData_fx _ p)) (fx_ack _)
  all_goals exact receiveSynchronized_fx t c p ce


theorem reject_fx (t : Tcb) : Fx 1 2 (reject t).2 := by
  unfold reject
  cases t.retainedSyn with
  | none => fx_list
  | some p =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Fx.append (resetReply_fx p) (show Fx 0 2 [Effect.error .refused, .reset] by fx_list)

theorem abort_fx (t : Tcb) : Fx 1 2 (abort t).2 := by
  unfold abort
  split
  · fx_list
  · exact reject_fx t
  all_goals fx_list

theorem receiveIcmp_fx (t : Tcb) (e : IcmpError) : Fx 1 3 (receiveIcmp t e).2 := by
  unfold receiveIcmp
  dsimp only
  have report : Fx 0 1 (if t.reportErrors = true then [Effect.icmpReport e] else []) :=
    fxList (by fx_list) (by fx_list)
  refine fxIte (by fx_list) (fxIte ?_ (fxIte (report.mono (by decide) (by decide))
    (fxIte ?_ (by fx_list))))
  · exact (Fx.append report (show Fx 1 0 [Effect.pathDiscovery] by fx_list)).mono
      (by decide) (by decide)
  · exact (Fx.append report (show Fx 0 2 [Effect.error .refused, .reset] by fx_list)).mono
      (by decide) (by decide)

theorem consume_fx (t : Tcb) (count : Nat) : Fx 1 1 (consume t count).2 := consume_counts t count

theorem consume_fx7 (t : Tcb) (count : Nat) : Fx 7 7 (consume t count).2 :=
  (consume_fx t count).mono (by decide) (by decide)

theorem deliver_fx (t : Tcb) : Fx 0 1 (deliver t).2 := ⟨(deliver_counts t).1.le, (deliver_counts t).2⟩

theorem poll_fx (t : Tcb) (c : Choice) : Fx 2 2 (poll t c).2 := Fx.ofLength (poll_effects t c)

theorem startSyn_fx7 (t : Tcb) (iss : Int) (p : Bool) : Fx 7 7 (startSyn t iss p).2 :=
  (startSyn_fx t iss p).mono (by decide) (by decide)
theorem reject_fx7 (t : Tcb) : Fx 7 7 (reject t).2 := (reject_fx t).mono (by decide) (by decide)
theorem abort_fx7 (t : Tcb) : Fx 7 7 (abort t).2 := (abort_fx t).mono (by decide) (by decide)
theorem deliver_fx7 (t : Tcb) : Fx 7 7 (deliver t).2 := (deliver_fx t).mono (by decide) (by decide)
theorem sendFin_fx7 (t : Tcb) : Fx 7 7 (sendFin t).2 := (sendFin_fx t).mono (by decide) (by decide)
theorem dispatch_fx7 (t : Tcb) (c : Choice) (n : Nat) : Fx 7 7 (dispatch t c n).2 :=
  (dispatch_fx t c n).mono (by decide) (by decide)
theorem poll_fx7 (t : Tcb) (c : Choice) : Fx 7 7 (poll t c).2 := (poll_fx t c).mono (by decide) (by decide)
theorem receiveIcmp_fx7 (t : Tcb) (e : IcmpError) : Fx 7 7 (receiveIcmp t e).2 :=
  (receiveIcmp_fx t e).mono (by decide) (by decide)

/-- A concrete list, a branch, or one of the functions counted above, within
`7` and `7`. Lemmas are matched at reducible transparency, so a wrong one
fails at once instead of unfolding the spec. -/
macro "fx_tree" : tactic =>
  `(tactic| repeat' (first
    | (fx_list; done)
    | apply fxIte3
    | with_reducible exact startSyn_fx7 _ _ _
    | with_reducible exact reject_fx7 _
    | with_reducible exact abort_fx7 _
    | with_reducible exact consume_fx7 _ _
    | with_reducible exact deliver_fx7 _
    | with_reducible exact sendFin_fx7 _
    | with_reducible exact dispatch_fx7 _ _ _
    | with_reducible exact poll_fx7 _ _
    | with_reducible exact receiveIcmp_fx7 _ _
    | (dsimp only [quiet])
    | split))

/-- The same for `Tcb.Calm`. -/
macro "calm_tree" : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact Tcb.Calm.same rfl rfl
    | apply calmIte
    | with_reducible exact flush_calm _ _
    | with_reducible exact startSyn_calm _ _ _
    | with_reducible exact reject_calm _
    | with_reducible exact abort_calm _
    | with_reducible exact consume_calm _ _
    | with_reducible exact deliver_calm _
    | with_reducible exact sendFin_calm _
    | with_reducible exact dispatch_calm _ _ _
    | with_reducible exact poll_calm _ _
    | with_reducible exact receiveIcmp_calm _ _
    | with_reducible exact updatePath_calm _ _
    | (dsimp only [quiet])
    | split))

/-- Every event but an arrival and `finishBatch` queues at most seven
requests and seven results, and defers nothing. -/
theorem stepCore_other (t : Tcb) (c : Choice) (e : Event) (batch : e ≠ .finishBatch)
    (arrival : ∀ a iss, e ≠ .segment a iss) :
    Fx 7 7 (stepCore t c e).2.1 ∧ Tcb.Calm t (stepCore t c e).1 := by
  cases e with
  | finishBatch => exact absurd rfl batch
  | segment a iss => exact absurd rfl (arrival a iss)
  | accept iss =>
    simp only [stepCore]
    refine ⟨fxIte3 ?_ (by fx_list), calmIte ?_ (Tcb.Calm.same rfl rfl)⟩
    · split
      · exact (receiveSegment_fx _ _ _ _ _).mono (by decide) (by decide)
      · fx_list
    · split
      · have entry : Tcb.Calm t { t with state := .listen, passive := true, pendingUntil := none } := Tcb.Calm.same rfl rfl
        exact entry.trans (receiveSegment_calm _ _ _ _ _)
      · exact flush_calm t _
  | close =>
    simp only [stepCore]
    constructor
    · split <;> fx_tree
    · split
      all_goals first
        | exact Tcb.Calm.same rfl rfl
        | exact reject_calm t
        | exact sendFin_calm _
        | (apply calmIte <;> first | exact Tcb.Calm.same rfl rfl | exact sendFin_calm _)
  | holdWindow on =>
    simp only [stepCore]
    exact ⟨Fx.mono (Fx.append (show Fx 0 1 [Effect.ok] by fx_list)
      (fxList (fx_ack _) (show Fx 1 0 [] by fx_list))) (by decide) (by decide),
      Tcb.Calm.same rfl rfl⟩
  | probePath mtu =>
    simp only [stepCore]
    refine ⟨fxIte3 (dispatch_fx7 _ _ _) (by fx_list), calmIte ?_ (Tcb.Calm.same rfl rfl)⟩
    exact dispatch_calm _ _ _
  | recover =>
    simp only [stepCore]
    exact ⟨by fx_list, flush_calm t .closed⟩
  | poll => exact ⟨poll_fx7 t c, poll_calm t c⟩
  | dispatch n => exact ⟨dispatch_fx7 t c n, dispatch_calm t c n⟩
  | consumed count => exact ⟨consume_fx7 t count, consume_calm t count⟩
  | deliver => exact ⟨deliver_fx7 t, deliver_calm t⟩
  | reset => exact ⟨abort_fx7 t, abort_calm t⟩
  | icmp e => exact ⟨receiveIcmp_fx7 t e, receiveIcmp_calm t e⟩
  | _ =>
    simp only [stepCore]
    exact ⟨by fx_tree, by calm_tree⟩

theorem ipCount_cons (e : Effect) (l : List Effect) :
    ipCount (e :: l) = (if e.toIp then 1 else 0) + ipCount l := by
  simp [ipCount]

theorem userCount_cons (e : Effect) (l : List Effect) :
    userCount (e :: l) = (if e.toIp then 0 else 1) + userCount l := by
  simp [userCount]

theorem ipCount_map_ip {α : Type} (l : List α) (g : α → Effect) (ip : ∀ x, (g x).toIp = true) :
    ipCount (l.map g) = l.length ∧ userCount (l.map g) = 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    simp only [List.map_cons, ipCount_cons, userCount_cons, ip x, ↓reduceIte, List.length_cons]
    omega

/-- Keeping the effects `P` admits and deferring the segments `Q` picks,
when every application result is kept, `Q` picks only requests for IP,
and nothing is both kept and picked. -/
theorem filter_split (es : List Effect) (P : Effect → Bool) (Q : Effect → Option Segment)
    (n : Nat) (kept : ∀ e, e.toIp = false → P e = true)
    (apart : ∀ e, P e = true → Q e = none) :
    ipCount (es.filter P) + (n + (es.filterMap Q).length) ≤ ipCount es + n ∧
      userCount (es.filter P) = userCount es := by
  induction es with
  | nil => simp [ipCount, userCount]
  | cons e rest ih =>
    obtain ⟨i, u⟩ := ih
    cases hp : P e with
    | false =>
      have tip : e.toIp = true := by
        cases h : e.toIp
        · have := kept e h
          rw [hp] at this
          cases this
        · rfl
      cases hq : Q e with
      | none =>
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hq,
          ipCount_cons, userCount_cons, tip]
        omega
      | some s =>
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hq,
          ipCount_cons, userCount_cons, tip, List.length_cons]
        omega
    | true =>
      have hq := apart e hp
      simp only [List.filter_cons, hp, ↓reduceIte, List.filterMap_cons, hq, ipCount_cons,
        userCount_cons]
      omega

/-- `holdAcks` moves segments between the effects and the deferred list
and drops coalesced bare ACKs: their sum never grows. Results for the
application pass through. -/
theorem holdAcks_counts (more : Bool) (r : Tcb × List Effect × Bool) :
    ipCount (holdAcks more r).2.1 + (holdAcks more r).1.deferredSegments.length ≤
        ipCount r.2.1 + r.1.deferredSegments.length ∧
      userCount (holdAcks more r).2.1 = userCount r.2.1 := by
  obtain ⟨t, es, b⟩ := r
  cases more with
  | false =>
    simp only [holdAcks, Bool.false_eq_true, ↓reduceIte, ipCount_append, userCount_append,
      List.length_nil, Nat.add_zero]
    rw [(ipCount_map_ip _ _ ?ip).1, (ipCount_map_ip _ _ ?user).2]
    · omega
    · intro x
      rfl
    · intro x
      rfl
  | true =>
    simp only [holdAcks, ↓reduceIte, List.length_append]
    refine filter_split es _ _ t.deferredSegments.length ?_ ?_
    · intro e h
      cases e <;> simp_all [Effect.toIp]
    · intro e h
      cases e <;> simp_all
      all_goals
        intro a r
        rcases h with h | h <;> simp_all


theorem hold_bound {d : Nat} (more : Bool) (r : Tcb × List Effect × Bool)
    (ip : ipCount r.2.1 + r.1.deferredSegments.length ≤ d + 7) (user : userCount r.2.1 ≤ 7) :
    ipCount (holdAcks more r).2.1 + (holdAcks more r).1.deferredSegments.length ≤ d + 7 ∧
      userCount (holdAcks more r).2.1 ≤ 7 := by
  have h := holdAcks_counts more r
  omega

theorem arrival_core (t routed : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (log : List Effect) (calm : Tcb.Calm t routed) (logged : Fx 0 1 log) :
    ipCount (log ++ (receiveSegment routed c p iss ce).2.1) +
        (receiveSegment routed c p iss ce).1.deferredSegments.length ≤
        t.deferredSegments.length + 7 ∧
      userCount (log ++ (receiveSegment routed c p iss ce).2.1) ≤ 7 := by
  have fx := Fx.append logged (receiveSegment_fx routed c p iss ce)
  have d := (calm.trans (receiveSegment_calm routed c p iss ce)).1
  unfold Fx at fx
  omega

/-- An arrival queues at most seven requests, counting its deferred
segments with those it releases, and seven results. -/
theorem arrival_bound (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) :
    ipCount (stepCore t c (.segment a iss)).2.1 + (stepCore t c (.segment a iss)).1.deferredSegments.length ≤
        t.deferredSegments.length + 7 ∧
      userCount (stepCore t c (.segment a iss)).2.1 ≤ 7 := by
  simp only [stepCore]
  split
  · have routed : ∀ u : Tcb, Tcb.Calm t u → ∀ mtu, Tcb.Calm t (updatePath u mtu) :=
      fun u h mtu => h.trans (updatePath_calm u mtu)
    have logged : Fx 0 1 (if Option.any (fun n => decide (14 < n)) a.segment.windowScale = true then
        [Effect.scaleClamped (a.segment.windowScale.getD 0)] else []) :=
      fxList (by fx_list) (by fx_list)
    refine hold_bound _ _ ?_ ?_ <;> dsimp only
    · refine (arrival_core t _ c _ _ _ _ ?_ logged).1
      apply routed
      exact calm_ite' (Tcb.Calm.same rfl rfl) (Tcb.Calm.refl t)
    · refine (arrival_core t _ c _ _ _ _ ?_ logged).2
      apply routed
      exact calm_ite' (Tcb.Calm.same rfl rfl) (Tcb.Calm.refl t)
  · refine hold_bound _ _ ?_ ?_ <;> simp [ipCount, userCount]


/-- Every event, `finishBatch` included, queues at most seven requests,
counting deferred segments with released ones, and seven results, before
`finalize`. -/
theorem core_bound (t : Tcb) (c : Choice) (e : Event) :
    ipCount (stepCore t c e).2.1 + (stepCore t c e).1.deferredSegments.length ≤
        t.deferredSegments.length + 7 ∧
      userCount (stepCore t c e).2.1 ≤ 7 := by
  by_cases arrival : ∃ a iss, e = .segment a iss
  · obtain ⟨a, iss, rfl⟩ := arrival
    exact arrival_bound t c a iss
  · by_cases batch : e = .finishBatch
    · subst batch
      refine hold_bound _ _ ?_ ?_ <;> simp [ipCount, userCount]
    · obtain ⟨fx, calm⟩ := stepCore_other t c e batch (fun a iss h => arrival ⟨a, iss, h⟩)
      unfold Fx at fx
      have := calm.1
      omega

/-- The reserve for one input (decision 3): any event queues at most
`engineReserve.ip` requests for IP, counting the segments it defers
together with those it releases, and `engineReserve.user` results for the
application. Counted from every branch of `stepCore`, `finalize` and
`finishEffects`; the proof gives 8 and 8, so the Rust `IP_RESERVE` and
`USER_RESERVE` are the least these counts allow. -/
theorem effects_bound (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    ipCount (step t c time e).2 + (step t c time e).1.deferredSegments.length ≤
        t.deferredSegments.length + engineReserve.ip ∧
      userCount (step t c time e).2 ≤ engineReserve.user := by
  have counts := step_counts t c time e
  have core : ipCount (if quietBlocked (advance t time) e then (advance t time, [], false)
        else stepCore (advance t time) c e).2.1 +
      (if quietBlocked (advance t time) e then (advance t time, [], false)
        else stepCore (advance t time) c e).1.deferredSegments.length ≤
        t.deferredSegments.length + 7 ∧
      userCount (if quietBlocked (advance t time) e then (advance t time, [], false)
        else stepCore (advance t time) c e).2.1 ≤ 7 := by
    split
    · simp only [ipCount, userCount, List.map_nil, List.sum_nil]
      exact ⟨by simp [advance], by decide⟩
    · exact core_bound (advance t time) c e
  have batch := (finalize_batch (advance t time) (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1 c
    (if quietBlocked (advance t time) e then (advance t time, [], false)
      else stepCore (advance t time) c e).2.2
    (if quietBlocked (advance t time) e then (advance t time, [], false)
      else stepCore (advance t time) c e).2.1).1
  have deferred : (step t c time e).1.deferredSegments = (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1.deferredSegments :=
    batch
  simp only [engineReserve]
  rw [deferred]
  omega

/-- Sound: an input taken with room for one input's result fits, whatever
the queues held. The saved TIME-WAIT TCB is none, as the machine's
invariant keeps it (`enqueue_noReopen`). -/
theorem room_fits (e : Engine) (c : Choice) (ev : Event) (clear : e.previousTimeWait = none)
    (room : e.Free engineReserve.ip engineReserve.user) :
    (enqueue e (step e.tcb c e.tcb.now ev)).Fits := by
  have bound := effects_bound e.tcb c e.tcb.now ev
  have lengths := enqueue_lengths e (step e.tcb c e.tcb.now ev)
  have ipLe := enqueue_ip_le e (step e.tcb c e.tcb.now ev)
  have caps := enqueue_capacity e (step e.tcb c e.tcb.now ev)
  have tcb := enqueue_tcb_clear e (step e.tcb c e.tcb.now ev) clear
  unfold Engine.Free at room
  simp only [engineReserve] at bound room
  unfold Engine.Fits
  rw [tcb, lengths.2, caps.1, caps.2.1, caps.2.2]
  constructor
  · split <;> omega
  · omega



/-- Ending a batch releases exactly what was deferred and adds nothing:
no retransmission happens, so `finalize` adds no advice and no report. So
`finishBatch` before a non-segment input (`TakeBelow`, the Rust
`below_event`) leaves `Free` as it was, and the input's own reserve still
holds (review TCP-D1). -/
theorem finishBatch_bound (t : Tcb) (c : Choice) (time : Tick) :
    ipCount (step t c time .finishBatch).2 + (step t c time .finishBatch).1.deferredSegments.length ≤
        t.deferredSegments.length ∧
      userCount (step t c time .finishBatch).2 = 0 := by
  have core : stepCore (advance t time) c .finishBatch =
      holdAcks false (advance t time, [], false) := rfl
  have blocked : quietBlocked (advance t time) .finishBatch = false := rfl
  have unsent : resent (advance t time) (holdAcks false (advance t time, [], false)).1 = false := by
    simp only [resent, holdAcks, Bool.false_eq_true, ↓reduceIte, advance]
    split
    · rename_i s s' h h'
      simp only [h, Option.some.injEq] at h'
      subst h'
      simp
    · rfl
  have pending := ipCount_map_ip (advance t time).deferredSegments
    (fun s => Effect.segment { s with header := { s.header with
      ack := wireSeq (advance t time).rcvNext,
      window := UInt16.ofNat (if s.syn then min 65535 (advance t time).rcvWindow
        else advertised (advance t time)) } }) (fun _ => rfl)
  simp only [step, blocked, Bool.false_eq_true, ↓reduceIte, core]
  unfold finalize
  simp only [unsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  simp only [holdAcks, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  have key : ∀ (b x : Tcb) (L : List Effect), x.deferredSegments = [] →
      ipCount L = t.deferredSegments.length → userCount L = 0 →
      ipCount (finishEffects b x L).2 + (finishEffects b x L).1.deferredSegments.length ≤
          t.deferredSegments.length ∧ userCount (finishEffects b x L).2 = 0 := by
    intro b x L hx hi hu
    have d := (finishEffects_deferred b x L).1
    have u := finishEffects_userCount b x L
    have len := finishEffects_length b x L
    have c1 := effect_counts (finishEffects b x L).2
    have c2 := effect_counts L
    rw [d, hx, List.length_nil]
    omega
  exact key _ _ _ rfl pending.1 pending.2

/-- Ending a batch keeps every reserve that held before it. -/
theorem finishBatch_free {n m : Nat} (e : Engine) (c : Choice) (clear : e.previousTimeWait = none)
    (free : e.Free n m) : (enqueue e (step e.tcb c e.tcb.now .finishBatch)).Free n m := by
  have bound := finishBatch_bound e.tcb c e.tcb.now
  have lengths := enqueue_lengths e (step e.tcb c e.tcb.now .finishBatch)
  have ipLe := enqueue_ip_le e (step e.tcb c e.tcb.now .finishBatch)
  have caps := enqueue_capacity e (step e.tcb c e.tcb.now .finishBatch)
  have tcb := enqueue_tcb_clear e (step e.tcb c e.tcb.now .finishBatch) clear
  unfold Engine.Free at free ⊢
  rw [tcb, lengths.2, caps.1, caps.2.1, caps.2.2]
  omega

/-- Sound for an input from IP as the machine takes it (`TakeBelow`, the
Rust `below_event`): with room for one input's result, the batch ended
first if the input is not a segment, and then the input, fit (TCP-D1). -/
theorem takeBelow_fits (src : IssSource) (c : Choice) (a a' : Engine) (x : Below)
    (clear : a.previousTimeWait = none) (off : c.reopenTimeWait = false)
    (room : a.Free engineReserve.ip engineReserve.user) (take : TakeBelow src c a x a') :
    a'.Fits := by
  obtain ⟨iss, -, -, rfl⟩ := take
  split
  · exact room_fits _ c _ (enqueue_noReopen a c a.tcb.now .finishBatch clear off)
      (finishBatch_free a c clear room)
  · exact room_fits a c _ clear room

/-! ## The frame of a step: the clock and the settings -/

/-- The fields every step keeps but the clock, which it sets to the step's
time. -/
def Tcb.Framed (t u : Tcb) : Prop :=
  u.now = t.now ∧ u.timerSlack = t.timerSlack

theorem Tcb.Calm.framed {t u : Tcb} (h : Tcb.Calm t u) : Tcb.Framed t u := h.2.2

theorem Tcb.Framed.trans {t u v : Tcb} (h₁ : Tcb.Framed t u) (h₂ : Tcb.Framed u v) :
    Tcb.Framed t v :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem holdAcks_framed (more : Bool) (r : Tcb × List Effect × Bool) :
    Tcb.Framed r.1 (holdAcks more r).1 := by
  unfold holdAcks
  split <;> exact ⟨rfl, rfl⟩

theorem finishEffects_framed (before t : Tcb) (effects : List Effect) :
    Tcb.Framed t (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => Tcb.Framed t acc.1)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact ⟨rfl, rfl⟩

theorem finalize_framed (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : Tcb.Framed after (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  exact finishEffects_framed before _ _

/-- Every event's core keeps the clock and the settings. -/
theorem stepCore_framed (t : Tcb) (c : Choice) (e : Event) : Tcb.Framed t (stepCore t c e).1 := by
  by_cases arrival : ∃ a iss, e = .segment a iss
  · obtain ⟨a, iss, rfl⟩ := arrival
    simp only [stepCore]
    split
    · refine Tcb.Framed.trans ?_ (holdAcks_framed _ _)
      dsimp only
      refine Tcb.Framed.trans (u := (receiveSegment _ c a.segment iss a.ce).1) ?_ ⟨rfl, rfl⟩
      refine Tcb.Calm.framed (Tcb.Calm.trans ?_ (receiveSegment_calm _ c _ iss a.ce))
      refine Tcb.Calm.trans ?_ (updatePath_calm _ _)
      exact calm_ite' (Tcb.Calm.same rfl rfl) (Tcb.Calm.refl t)
    · exact holdAcks_framed _ _
  · by_cases batch : e = .finishBatch
    · subst batch
      exact holdAcks_framed _ _
    · exact (stepCore_other t c e batch (fun a iss h => arrival ⟨a, iss, h⟩)).2.framed

/-- A step sets the clock to its time (never back) and keeps the timer
slack (RFC 9293 section 3.10.8). -/
theorem step_framed (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    (step t c time e).1.now = max t.now time ∧
      (step t c time e).1.timerSlack = t.timerSlack := by
  have core : Tcb.Framed (advance t time) (if quietBlocked (advance t time) e
      then (advance t time, [], false) else stepCore (advance t time) c e).1 := by
    split
    · exact ⟨rfl, rfl⟩
    · exact stepCore_framed _ c e
  exact core.trans (finalize_framed (advance t time) c _ _ _)

#print axioms effects_bound
#print axioms room_fits
#print axioms step_framed
#print axioms finishBatch_bound
#print axioms takeBelow_fits

end TcpSpec
