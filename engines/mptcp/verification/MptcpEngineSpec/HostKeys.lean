import MptcpEngineSpec.CurrentKeys

namespace MptcpEngine.Interface

open MptcpSpec MptcpEngine

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def reservedKey (s : State) : Option UInt64 :=
  if s.keyReserved then some s.localKey else none

private def RetainsKey (before after : State) : Prop :=
  ∀ k, reservedKey after = some k → reservedKey before = some k

private theorem retains_refl (s : State) : RetainsKey s s := fun _ h => h

private theorem RetainsKey.trans {a b c : State}
    (ab : RetainsKey a b) (bc : RetainsKey b c) : RetainsKey a c :=
  fun k h => ab k (bc k h)

private theorem retains_of_eq {s t : State} (h : reservedKey t = reservedKey s) :
    RetainsKey s t := fun _ hk => h ▸ hk

private theorem retains_of_none {s t : State} (h : reservedKey t = none) :
    RetainsKey s t := by intro k hk; rw [h] at hk; cases hk

private theorem retains_fold {α : Type} (f : State → α → State) (xs : List α)
    (step : ∀ s x, RetainsKey s (f s x)) (s : State) :
    RetainsKey s (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact retains_refl s
  | cons x xs ih => exact (step s x).trans (ih (f s x))

private theorem key_fold {α β : Type} (f : State → α → State) (xs : List α)
    (project : State → β) (step : ∀ s x, project (f s x) = project s) (s : State) :
    project (xs.foldl f s) = project s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (f s x)).trans (step s x)

@[simp] private theorem emit_reserved (s : State) (r : Segment) :
    reservedKey (emit s r) = reservedKey s := by
  unfold emit
  dsimp only
  split_ifs <;> rfl

@[simp] private theorem failure_reserved (s : State) (e : Endpoint) :
    reservedKey (failEndpoint s e) = reservedKey s := by
  unfold failEndpoint
  split <;> rfl

@[simp] private theorem reset_reserved (s : State) (p : Path) (r : TcpRstReason)
    (extra : List MptcpOption) : reservedKey (reset s p r extra) = reservedKey s := by
  unfold reset
  rw [emit_reserved]
  change reservedKey (if _ then _ else _) = _
  split
  · exact failure_reserved _ _
  · rfl

@[simp] private theorem opening_reset_reserved (s : State) :
    reservedKey (resetOpening s) = none := by
  unfold resetOpening
  split <;> rfl

@[simp] private theorem acknowledge_reserved (s : State) (p : Path) :
    reservedKey (acknowledge s p) = reservedKey s := by
  unfold acknowledge
  dsimp only
  simp only [emit_reserved]
  try rfl

@[simp] private theorem closePaths_reserved (s : State) :
    reservedKey (closePaths s) = reservedKey s := by
  unfold closePaths
  apply key_fold
  intro st p
  dsimp only
  split
  · rfl
  · split
    · exact reset_reserved _ _ _ _
    · exact emit_reserved _ _

@[simp] private theorem checksumFailure_reserved (s : State) (d : Declared) :
    reservedKey (checksumFailure s d) = reservedKey s := by
  unfold checksumFailure
  dsimp only
  repeat' first
    | rfl
    | exact emit_reserved _ _
    | exact reset_reserved _ _ _ _
    | split

@[simp] private theorem commitMapping_reserved (s : State) (d : Declared) :
    reservedKey (commitMapping s d) = reservedKey s := by
  unfold commitMapping
  dsimp only
  split_ifs <;> first | rfl | exact checksumFailure_reserved _ _

@[simp] private theorem receiveInfinite_reserved (s : State) (r : Segment) (m : Mapping) :
    reservedKey (receiveInfinite s r m) = reservedKey s := by
  unfold receiveInfinite
  dsimp only
  by_cases valid : (onePath s r.path &&
      (m.checksum == (if s.checksums then some 0 else none))) = true
  · rw [ite_eq_left valid]
    split
    · rfl
    · split
      · rfl
      · change reservedKey (emit _ _) = _
        rw [emit_reserved]
        rfl
  · rw [ite_eq_right valid]
    split
    · exact reset_reserved _ _ _ _
    · rfl

@[simp] private theorem receiveMapping_reserved (s : State) (r : Segment) (m : Mapping)
    (fin : Bool) : reservedKey (receiveMapping s r m fin) = reservedKey s := by
  unfold receiveMapping
  dsimp only
  split
  · exact receiveInfinite_reserved _ _ _
  · split
    · rfl
    · split
      · split <;> first | rfl | exact reset_reserved _ _ _ _
      · split
        · rw [commitMapping_reserved]
          unfold recordMapping
          split <;> rfl
        · rfl

@[simp] private theorem receiveAck_reserved (s : State) (r : Segment) (a : SeqField) :
    reservedKey (receiveAck s r a) = reservedKey s := by
  unfold receiveAck
  dsimp only
  split
  · rfl
  · split
    · rfl
    · unfold release
      split <;> rfl

@[simp] private theorem receiveFail_reserved (s : State) (r : Segment) (seq : UInt64) :
    reservedKey (receiveFail s r seq) = reservedKey s := by
  unfold receiveFail
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · rfl
        · change reservedKey (emit _ _) = _
          rw [emit_reserved]
          split <;> first | rfl | exact emit_reserved _ _
      · split
        · split <;> rfl
        · rw [reset_reserved]
          split <;> rfl

private theorem receiveFastClose_retains (s : State) (r : Segment) (k : UInt64) :
    RetainsKey s (receiveFastClose s r k) := by
  unfold receiveFastClose
  dsimp only
  split
  · exact retains_refl _
  · exact retains_of_none rfl

@[simp] private theorem receiveAddress_reserved (s : State) (r : Segment) (a : AddAddr)
    (keep : Bool) : reservedKey (receiveAddress s r a keep) = reservedKey s := by
  unfold receiveAddress
  dsimp only
  split_ifs <;> first | rfl | exact emit_reserved _ _

@[simp] private theorem receiveRemove_reserved (s : State) (ids : List UInt8) :
    reservedKey (receiveRemove s ids) = reservedKey s := by
  unfold receiveRemove
  dsimp only
  refine (key_fold _ _ reservedKey ?_ _).trans rfl
  intro st p
  split <;> rfl

private theorem receiveOption_retains (keep : Bool) (r : Segment) (s : State)
    (o : MptcpOption) : RetainsKey s (receiveOption keep r s o) := by
  cases o with
  | dss d =>
    simp only [receiveOption]
    have ack : reservedKey ((d.dataAck.map (receiveAck { s with dssSeen := true } r)).getD
        { s with dssSeen := true }) = reservedKey s := by
      cases d.dataAck <;> first | rfl | exact receiveAck_reserved ..
    apply retains_of_eq
    split
    · exact ack
    · rw [receiveMapping_reserved]
      exact ack
  | fastClose k => exact receiveFastClose_retains s r k
  | addAddr =>
    simp only [receiveOption]
    apply retains_of_eq
    split
    · rfl
    · exact receiveAddress_reserved ..
  | removeAddr =>
    simp only [receiveOption]
    apply retains_of_eq
    split
    · rfl
    · exact receiveRemove_reserved ..
  | fail => exact retains_of_eq (receiveFail_reserved ..)
  | prio =>
    simp only [receiveOption]
    apply retains_of_eq
    split
    · rfl
    · split <;> rfl
  | tcpRst =>
    simp only [receiveOption]
    apply retains_of_eq
    split
    · rfl
    · split <;> rfl
  | _ => exact retains_refl _

@[simp] private theorem receiveJoinSyn_reserved (random : RandomSource) (s : State) (r : Segment)
    (backup : Bool) (id : UInt8) (token nonce : UInt32) :
    reservedKey (receiveJoinSyn random s r backup id token nonce) = reservedKey s := by
  unfold receiveJoinSyn
  dsimp only
  split_ifs <;> first | rfl | exact emit_reserved _ _

@[simp] private theorem receiveJoin_reserved (s : State) (p : Path) (r : Segment) :
    reservedKey (receiveJoin s p r) = reservedKey s := by
  unfold receiveJoin
  dsimp only
  repeat' first
    | rfl
    | simp only [emit_reserved, reset_reserved]
    | split

private theorem plainEstablished_reserved (s : State) (p : Path) (r : Segment) :
    reservedKey (plainEstablished s p r) = none := by
  unfold plainEstablished
  dsimp only
  split <;> first | rfl | exact emit_reserved _ _

private theorem plainEstablished_retains (s : State) (p : Path) (r : Segment) :
    RetainsKey s (plainEstablished s p r) :=
  retains_of_none (plainEstablished_reserved s p r)

@[simp] private theorem capableMapping_reserved (s : State) (r : Segment)
    (len : UInt16) (check : Option UInt16) :
    reservedKey (capableMapping s r len check) = reservedKey s :=
  receiveMapping_reserved _ _ _ _

private theorem receiveCapable_retains (s : State) (p : Path) (r : Segment) :
    RetainsKey s (receiveCapable s p r) := by
  unfold receiveCapable
  dsimp only
  repeat' first
    | exact plainEstablished_retains _ _ _
    | exact retains_of_none rfl
    | exact retains_refl _
    | exact retains_of_eq (emit_reserved _ _)
    | apply retains_of_eq
      first
      | exact capableMapping_reserved ..
      | simp only [acknowledge_reserved, capableMapping_reserved]
        rfl
    | apply retains_of_none
      first
      | rw [acknowledge_reserved, capableMapping_reserved, plainEstablished_reserved]
      | rw [capableMapping_reserved, plainEstablished_reserved]
    | split

private theorem receiveSingle_retains (s : State) (p : Path) (r : Segment) :
    RetainsKey s (receiveSingle s p r) := by
  unfold receiveSingle
  dsimp only
  split
  · exact retains_of_none rfl
  · apply retains_of_eq
    split <;> first | rfl | exact acknowledge_reserved _ _

private theorem completeReceive_retains (s : State) (p : Path) (r : Segment) (ack : Nat) :
    RetainsKey s (completeReceive s p r ack) := by
  have mapped (st : State) (d : Declared) : RetainsKey st (commitMapping st d) :=
    retains_of_eq (commitMapping_reserved st d)
  have reported (st : State) : RetainsKey st (if congestionEligible r then
      { st with output := st.output ++ [.congestionAck r.path r.subAck] } else st) := by
    split <;> exact retains_of_eq rfl
  have checked (st : State) : RetainsKey st (completeReceive.resetPath st p r) := by
    unfold completeReceive.resetPath
    split
    · split
      · exact retains_of_none rfl
      · exact retains_of_eq rfl
    · exact retains_refl _
  have fallback (st : State) : RetainsKey st (completeReceive.fallback st p r) := by
    apply retains_of_eq
    unfold completeReceive.fallback
    split
    · split
      · exact emit_reserved _ _
      · exact reset_reserved _ _ _ _
    · rfl
  have urgent (st : State) : RetainsKey st (completeReceive.reportUrgent st r) := by
    unfold completeReceive.reportUrgent
    split
    · exact retains_refl _
    · split <;> exact retains_of_eq rfl
  have closing (st : State) : RetainsKey st (if st.finAcknowledged then closePaths st else st) := by
    split
    · exact retains_of_eq (closePaths_reserved st)
    · exact retains_refl _
  have response (st : State) : RetainsKey st (completeReceive.respond st p r ack) := by
    apply retains_of_eq
    unfold completeReceive.respond
    dsimp only
    split
    · exact reset_reserved _ _ _ _
    · split
      · rfl
      · split
        · exact emit_reserved _ _
        · exact acknowledge_reserved _ _
  unfold completeReceive
  split
  · exact receiveSingle_retains s p r
  · exact (retains_fold commitMapping s.mappings mapped s).trans
      ((reported _).trans ((checked _).trans ((fallback _).trans
        ((urgent _).trans ((closing _).trans (response _))))))

private def AvoidsKeys (keys : List UInt64) (s : State) : Prop :=
  ∀ k, reservedKey s = some k → k ∉ keys ∧ token k ∉ keys.map token

private theorem AvoidsKeys.retain {keys : List UInt64} {s t : State}
    (h : AvoidsKeys keys s) (retains : RetainsKey s t) : AvoidsKeys keys t :=
  fun k hk => h k (retains k hk)

private theorem fresh_reservation {keys : List UInt64} {s : State} {k : UInt64}
    (selected : reservedKey s = some k)
    (fresh : (keys.contains k || (keys.map token).contains (token k)) = false) :
    AvoidsKeys keys s := by
  intro other ho
  rw [selected, Option.some.injEq] at ho
  subst other
  simpa using fresh

private theorem startOpen_avoids (random : RandomSource) (s : State) (tuple : Tuple)
    (keys : List UInt64) (old : AvoidsKeys keys s)
    (live : s.liveKeys = keys) (tokens : s.liveTokens = keys.map token) :
    AvoidsKeys keys (startOpen random s tuple) := by
  unfold startOpen
  dsimp only
  split
  · exact old.retain (retains_of_none (opening_reset_reserved _))
  · split
    · exact old.retain (retains_refl _)
    · next fresh =>
      apply fresh_reservation (k := random.keys s.keyDraw)
      · rw [emit_reserved]; rfl
      · simpa [live, tokens] using fresh

private theorem receiveSyn_avoids (random : RandomSource) (s : State) (r : Segment)
    (keys : List UInt64) (old : AvoidsKeys keys s)
    (live : s.liveKeys = keys) (tokens : s.liveTokens = keys.map token) :
    AvoidsKeys keys (receiveSyn random s r) := by
  unfold receiveSyn
  dsimp only
  split
  · exact old.retain (retains_of_none (by rw [emit_reserved, opening_reset_reserved]))
  · split
    · split
      · exact old.retain (retains_of_none (by rw [emit_reserved]; rfl))
      · split
        · exact old.retain (retains_refl _)
        · next fresh =>
          apply fresh_reservation (k := random.keys s.keyDraw)
          · rw [emit_reserved]; rfl
          · change ¬ (s.liveKeys.contains (random.keys s.keyDraw) ||
                s.liveTokens.contains (token (random.keys s.keyDraw))) = true at fresh
            simpa [live, tokens] using fresh
    · exact old.retain (retains_of_none (by rw [emit_reserved]; rfl))

private theorem receivePath_avoids (s : State) (p : Path) (r : Segment) (keep : Bool)
    (keys : List UInt64) (old : AvoidsKeys keys s) :
    AvoidsKeys keys (receivePath s p r keep) := by
  unfold receivePath
  by_cases rejected : (!tcpAcceptable s p r) = true
  · rwa [ite_eq_left rejected]
  rw [ite_eq_right rejected]
  by_cases waiting : (s.phase == .timeWait) = true
  · rw [ite_eq_left waiting]
    split
    · exact old.retain (retains_of_eq (acknowledge_reserved _ _))
    · exact old
  rw [ite_eq_right waiting]
  by_cases close : (s.phase != .tcp && !s.sentInfinite && !s.receivedInfinite &&
      (fastCloseKey? r) == some s.localKey) = true
  · rw [ite_eq_left close]
    exact old.retain (receiveFastClose_retains s r s.localKey)
  rw [ite_eq_right close]
  by_cases closing : (s.phase == .fastCloseWait) = true
  · rw [ite_eq_left closing]
    split
    · exact old.retain (retains_of_none rfl)
    · exact old
  rw [ite_eq_right closing]
  by_cases joining : (p.phase == .joinSent || p.phase == .joinReceived ||
      p.phase == .preEstablished) = true
  · rw [ite_eq_left joining]
    by_cases reset : r.rst = true
    · rw [ite_eq_left reset]
      dsimp only
      split
      · exact old
      · exact old.retain (retains_of_eq (failure_reserved _ _))
    · rw [ite_eq_right reset]
      exact old.retain (retains_of_eq (receiveJoin_reserved s p r))
  rw [ite_eq_right joining]
  by_cases openingReset : (r.rst && p.phase == .initial) = true
  · rw [ite_eq_left openingReset]
    exact old.retain (retains_of_none (opening_reset_reserved _))
  rw [ite_eq_right openingReset]
  generalize bufferedEq : bufferSubflow s p r = buffered
  have bufferedSafe : AvoidsKeys keys buffered := bufferedEq ▸ old
  dsimp only
  by_cases negotiating : (buffered.phase == .synSent || buffered.phase == .synReceived) = true
  · rw [ite_eq_left negotiating]
    exact bufferedSafe.retain (receiveCapable_retains buffered p r)
  rw [ite_eq_right negotiating]
  by_cases plain : (buffered.phase == .tcp) = true
  · rw [ite_eq_left plain]
    apply AvoidsKeys.retain _ (receiveSingle_retains _ p r)
    split
    · exact bufferedSafe.retain (plainEstablished_retains buffered p r)
    · exact bufferedSafe
  rw [ite_eq_right plain]
  by_cases join : (joinOption? r).isSome = true
  · rw [ite_eq_left join]
    split
    · split
      · exact bufferedSafe.retain (retains_of_eq (acknowledge_reserved _ _))
      · exact bufferedSafe.retain (retains_of_eq (reset_reserved _ _ _ _))
    · exact bufferedSafe
  rw [ite_eq_right join]
  exact ((bufferedSafe.retain (receiveCapable_retains buffered p r)).retain
    (retains_fold _ _ (fun st o => receiveOption_retains keep r st o) _)).retain
    (completeReceive_retains _ p r s.rcvNxt)

private theorem receive_avoids (random : RandomSource) (s : State) (r : Segment)
    (keep : Bool) (keys : List UInt64) (old : AvoidsKeys keys s)
    (fresh : drawsKey s (.packet r keep) = true →
      s.liveKeys = keys ∧ s.liveTokens = keys.map token) :
    AvoidsKeys keys (receive random s r keep) := by
  unfold receive
  split
  · exact old
  · split
    · next listening =>
      split
      · next opening =>
        have context := fresh (by simp only [drawsKey, listening, Bool.true_and, opening])
        split
        · exact old.retain (retains_of_eq (receiveJoinSyn_reserved ..))
        · exact receiveSyn_avoids random s r keys old context.1 context.2
      · exact old
    · split
      · split
        · split
          · exact old.retain (retains_of_eq (receiveJoinSyn_reserved ..))
          · exact old
        · exact old
      · exact receivePath_avoids s _ r keep keys old

private theorem fastClose_retains (s : State) (mode : FastMode) :
    RetainsKey s (fastClose s mode) := by
  cases mode with
  | rst => exact retains_of_none rfl
  | ack id =>
    unfold fastClose
    change RetainsKey s (s.paths.foldl _ s)
    apply retains_fold
    intro st p
    dsimp only
    split
    · exact retains_of_eq (emit_reserved ..)
    · exact retains_of_eq (reset_reserved ..)

private def drawContext (s : State) : List UInt64 × List UInt32 × Option Tuple × Option Segment :=
  (s.liveKeys, s.liveTokens, s.pendingOpen, s.pendingSyn)

private def timerContext (s : State) := (reservedKey s, drawContext s)

@[simp] private theorem emit_timerContext (s : State) (r : Segment) :
    timerContext (emit s r) = timerContext s := by
  unfold emit
  dsimp only
  split_ifs <;> rfl

@[simp] private theorem reset_timerContext (s : State) (p : Path) (reason : TcpRstReason)
    (extra : List MptcpOption := []) :
    timerContext (reset s p reason extra) = timerContext s := by
  unfold reset
  rw [emit_timerContext]
  change timerContext (if _ then _ else _) = _
  split
  · unfold failEndpoint
    split <;> rfl
  · rfl

@[simp] private theorem dataFinTimeout_timerContext (s : State) :
    timerContext (dataFinTimeout s) = timerContext s := by
  unfold dataFinTimeout
  dsimp only
  repeat' first
    | rfl
    | change timerContext (emit _ _) = _; exact emit_timerContext ..
    | split

@[simp] private theorem joinTimeout_timerContext (s : State) (p : Path) :
    timerContext (joinTimeout s p) = timerContext s := by
  unfold joinTimeout
  dsimp only
  repeat' first
    | rfl
    | rw [emit_timerContext]
    | rw [reset_timerContext]
    | split

private theorem timerContext_paths (s : State) :
    timerContext (s.paths.foldl (fun st p =>
      if expired s.now p.removeDue then
        reset st { p with removeDue := none, functioning := false } .unspecified
      else joinTimeout st p) s) = timerContext s := by
  apply key_fold
  intro st p
  split
  · exact reset_timerContext ..
  · exact joinTimeout_timerContext ..

private theorem timerContext_addresses (s : State) :
    timerContext (s.addressPending.foldl (fun st (a, due) =>
      if s.now < due then st else
        match st.paths.find? (·.phase == .established) with
        | none => st
        | some p => emit st
            { path := p.id, tuple := p.tuple, seq := p.sndNxt, options := [.addAddr a] }) s) =
      timerContext s := by
  apply key_fold
  intro st x
  rcases x with ⟨address, due⟩
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact emit_timerContext ..

private theorem forceClose_context (s : State) : drawContext (fastClose s .rst) = drawContext s := by
  unfold fastClose
  change drawContext (s.paths.foldl _ s) = _
  apply key_fold
  intro st p
  exact congrArg Prod.snd (reset_timerContext st p .unspecified [.fastClose s.peerKey])

private theorem tickTimers_keys (s : State) :
    RetainsKey s (tick.tickTimers s) ∧ drawContext (tick.tickTimers s) = drawContext s := by
  unfold tick.tickTimers
  dsimp only
  generalize hd : dataFinTimeout s = f
  generalize hp : f.paths.foldl _ f = g
  generalize ha : g.addressPending.foldl _ g = h
  have framed : timerContext h = timerContext s := by
    calc
      timerContext h = timerContext g := by rw [← ha]; exact timerContext_addresses g
      _ = timerContext f := by rw [← hp]; exact timerContext_paths f
      _ = timerContext s := by rw [← hd]; exact dataFinTimeout_timerContext s
  have key := congrArg Prod.fst framed
  have context := congrArg Prod.snd framed
  constructor
  · repeat' first
      | exact retains_of_none rfl
      | exact retains_of_eq key
      | apply retains_of_eq; change reservedKey (emit _ _) = _; rw [emit_reserved]; exact key
      | split
  · repeat' first
      | exact context
      | rw [forceClose_context]; exact context
      | change drawContext (emit _ _) = _
        exact (congrArg Prod.snd (emit_timerContext ..)).trans context
      | split

@[simp] private theorem startJoin_reserved (random : RandomSource) (s : State) (j : Join) :
    reservedKey (startJoin random s j) = reservedKey s := by
  unfold startJoin
  dsimp only
  repeat' first
    | rfl
    | rw [emit_reserved]
    | split

private theorem tick_avoids (random : RandomSource) (s : State) (keys : List UInt64)
    (old : AvoidsKeys keys s)
    (fresh : drawsKey s .tick = true → s.liveKeys = keys ∧ s.liveTokens = keys.map token) :
    AvoidsKeys keys (tick random s) := by
  have ⟨retained, frame⟩ := tickTimers_keys s
  unfold tick
  dsimp only
  generalize tick.tickTimers s = timed at retained frame ⊢
  have timedSafe := old.retain retained
  split
  · exact timedSafe
  · have replay := key_fold emit timed.pendingSignals timerContext emit_timerContext
        { timed with pendingSignals := [] }
    generalize timed.pendingSignals.foldl emit { timed with pendingSignals := [] } = ready at replay ⊢
    have readySafe := timedSafe.retain (retains_of_eq (congrArg Prod.fst replay))
    have same := (congrArg Prod.snd replay).trans frame
    simp only [timerContext, drawContext, Prod.mk.injEq] at same
    have context (draw : ready.pendingOpen.isSome || ready.pendingSyn.isSome) :=
      fresh (by simpa only [drawsKey, same.2.2.1, same.2.2.2] using draw)
    split
    · next tuple present =>
      obtain ⟨live, tokens⟩ := context (by simp [present])
      exact startOpen_avoids _ _ _ _ readySafe (same.1.trans live) (same.2.1.trans tokens)
    · split
      · next _ _ _ _ _ present =>
        obtain ⟨live, tokens⟩ := context (by simp [present])
        exact receiveSyn_avoids _ _ _ _ readySafe (same.1.trans live) (same.2.1.trans tokens)
      · split
        · exact readySafe.retain (retains_of_eq (receiveJoinSyn_reserved ..))
        · exact readySafe
      · exact readySafe.retain (retains_of_eq (startJoin_reserved ..))
      · exact readySafe

@[simp] private theorem removeLocal_reserved (s : State) (id : Nat) (ids : List UInt8) :
    reservedKey (removeLocal s id ids) = reservedKey s := by
  unfold removeLocal
  split
  · rfl
  · refine (key_fold _ _ reservedKey ?_ _).trans ?_
    · intro st p
      split
      · rfl
      · split
        · exact emit_reserved ..
        · exact reset_reserved ..
    · exact emit_reserved ..

private theorem act_avoids (random : RandomSource) (s : State) (x : Input)
    (keys : List UInt64) (old : AvoidsKeys keys s) (admitted : Allowed random s x)
    (fresh : drawsKey s x = true → s.liveKeys = keys ∧ s.liveTokens = keys.map token) :
    AvoidsKeys keys (act random s x) := by
  cases x <;> simp only [act] at ⊢
  case liveKeys => exact old
  case listen => exact old.retain (retains_of_none rfl)
  case «open» tuple =>
    obtain ⟨phase, original, pending⟩ := admitted
    have ctx := fresh (by simp [drawsKey, phase, original, pending])
    exact startOpen_avoids _ _ _ _ old ctx.1 ctx.2
  case packet => exact receive_avoids _ _ _ _ _ old fresh
  case send => exact old
  case dispatch d =>
    unfold dispatch
    split
    · exact old
    · exact old.retain (retains_of_eq (emit_reserved ..))
  case join => exact old.retain (retains_of_eq (startJoin_reserved ..))
  case receive => exact old
  case close =>
    repeat' first
      | exact old
      | exact old.retain (retains_of_eq (emit_reserved ..))
      | split
  case fastClose mode => exact old.retain (fastClose_retains s mode)
  case advertise =>
    split
    · exact old
    · exact old.retain (retains_of_eq (emit_reserved ..))
  case remove => exact old.retain (retains_of_eq (removeLocal_reserved ..))
  case addressInvalid => exact old.retain (retains_of_eq (removeLocal_reserved ..))
  case priority =>
    split
    · exact old
    · exact old.retain (retains_of_eq (emit_reserved ..))
  case handshakeAckError => exact old.retain (retains_of_none rfl)
  case tcpRto => repeat' first | exact old | split
  case tcpProgress => split <;> exact old
  case recoverSingle =>
    split
    · unfold recoverSingle
      exact old.retain (retains_of_eq (emit_reserved ..))
    · exact old
  case failed =>
    split
    · exact old
    · split
      · exact old.retain (retains_of_none (opening_reset_reserved _))
      · split
        · exact (old.retain (retains_of_eq (reset_reserved ..))).retain
            (retains_of_eq (failure_reserved ..))
        · exact old.retain (retains_of_eq (reset_reserved ..))
  case pathClosed => repeat' first | exact old | exact old.retain (retains_of_none rfl) | split
  case tick => exact tick_avoids _ _ _ old fresh
  case drain => exact old

private theorem finish_reserved (s : State) : reservedKey (finish s) = reservedKey s := by
  unfold finish
  have retireKey : reservedKey (retire s) = reservedKey s := by
    unfold retire
    dsimp only
    split <;> rfl
  trans reservedKey (retire s)
  · unfold closeConnection
    split <;> rfl
  · exact retireKey

private theorem projected_focus {α β : Type} (project : α → Option β)
    {xs : List α} {i : Nat} {old : α} {k : β}
    (present : xs[i]? = some old) (selected : project old = some k)
    (distinct : (xs.filterMap project).Nodup) :
    k ∉ (xs.eraseIdx i).filterMap project := by
  have bound := (List.getElem?_eq_some_iff.mp present).1
  have focus := (List.getElem?_eq_some_iff.mp present).2
  have same : xs = xs.take i ++ old :: xs.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons bound, focus]
  have move : List.Perm xs (old :: xs.eraseIdx i) := by
    rw [List.eraseIdx_eq_take_drop_succ]
    exact (List.Perm.of_eq same).trans List.perm_middle
  have dedup := distinct.perm (move.filterMap project)
  exact (List.nodup_cons.mp (by simpa only [List.filterMap_cons, selected] using dedup)).1

private theorem projected_set {α β : Type} (project : α → Option β)
    {xs : List α} {i : Nat} {new : α} (bound : i < xs.length)
    (distinct : (xs.filterMap project).Nodup)
    (fresh : ∀ k, project new = some k → k ∉ (xs.eraseIdx i).filterMap project) :
    ((xs.set i new).filterMap project).Nodup := by
  have others := distinct.sublist ((List.eraseIdx_sublist xs i).filterMap project)
  have move : List.Perm (xs.set i new) (new :: xs.eraseIdx i) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left bound, List.eraseIdx_eq_take_drop_succ]
    exact List.perm_middle
  apply List.Nodup.perm _ (move.filterMap project).symm
  cases selected : project new with
  | none => simpa only [List.filterMap_cons, selected] using others
  | some k => simpa only [List.filterMap_cons, selected, List.nodup_cons] using
      And.intro (fresh k selected) others

private theorem liveKeys_projection {α : Type} (view : α → State) (xs : List α) :
    liveKeysOf (xs.map view) = xs.filterMap (fun x => reservedKey (view x)) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases selected : (view a).keyReserved
    · simpa [liveKeysOf, keyed, isKeyed, reservedKey, selected] using ih
    · simpa [liveKeysOf, keyed, isKeyed, reservedKey, selected] using
        congrArg (List.cons (view a).localKey) ih

private theorem token_projection {α : Type} (view : α → State) (xs : List α) :
    (liveKeysOf (xs.map view)).map token =
      xs.filterMap (fun x => (reservedKey (view x)).map token) := by
  rw [liveKeys_projection]
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases h : reservedKey (view a) <;> simp [h, ih]

/-- RFC 8684 section 3.1. Each reserved host key and its truncated token
identify a single incarnation, including handshakes and TIME-WAIT. -/
def HostKeysUnique (states : List State) : Prop :=
  (liveKeysOf states).Nodup ∧ ((liveKeysOf states).map token).Nodup

private theorem key_update {α : Type} (view : α → State) (xs : List α)
    (old new : α) (i : Nat) (distinct : HostKeysUnique (xs.map view))
    (present : xs[i]? = some old)
    (fresh : AvoidsKeys (liveKeysOf ((xs.eraseIdx i).map view)) (view new)) :
    HostKeysUnique ((xs.set i new).map view) := by
  have bound := (List.getElem?_eq_some_iff.mp present).1
  constructor
  · rw [liveKeys_projection]
    apply projected_set (fun x => reservedKey (view x)) bound
    · simpa only [liveKeys_projection] using distinct.1
    · intro k hk
      simpa only [← liveKeys_projection] using (fresh k hk).1
  · rw [token_projection]
    apply projected_set (fun x => (reservedKey (view x)).map token) bound
    · simpa only [token_projection] using distinct.2
    · intro tok ht
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp ht
      simpa only [← token_projection] using (fresh k hk).2

private theorem old_key_fresh {α : Type} (view : α → State) (xs : List α)
    (old : α) (i : Nat) (distinct : HostKeysUnique (xs.map view))
    (present : xs[i]? = some old) :
    AvoidsKeys (liveKeysOf ((xs.eraseIdx i).map view)) (view old) := by
  intro k hk
  constructor
  · rw [liveKeys_projection]
    exact projected_focus (fun x => reservedKey (view x)) present hk
      (by simpa only [liveKeys_projection] using distinct.1)
  · rw [token_projection]
    exact projected_focus (fun x => (reservedKey (view x)).map token) present
      (by simp [hk]) (by simpa only [token_projection] using distinct.2)

section Host

variable {σ τ ε η Seed : Type} {c : Config} {draws : Nat} {impl : Impl σ τ ε η Seed}

private def hostKeys (h : Host σ τ Seed) : Prop :=
  HostKeysUnique (h.conns.map fun entry => impl.view entry.2)

private theorem feed_preserves_keys (contract : Obligations c draws impl) (valid : ValidConfig c)
    (h : Host σ τ Seed) (inv : impl.HostInv c h) (unique : hostKeys (impl := impl) h)
    (time i : Nat) (x : Input)
    (current : ∀ entry, h.conns[i]? = some entry →
      needsKeys (impl.view entry.2) time x = true →
      let keys := liveKeysOf ((h.conns.eraseIdx i).map (fun e => impl.view e.2))
      (impl.view entry.2).liveKeys = keys ∧ (impl.view entry.2).liveTokens = keys.map token) :
    hostKeys (impl := impl) (impl.feed h time i x) := by
  unfold Parts.feed
  split
  · exact unique
  · next old present =>
    split
    · next admitted =>
      obtain ⟨_, keys, reached⟩ := inv old (List.mem_of_getElem? present)
      obtain ⟨clock, atClock, allowed⟩ := admitted
      unfold hostKeys
      rw [(impl.deliver_conns i _ _).1]
      apply key_update (fun e : Seed × σ => impl.view e.2) h.conns old _ i unique present
      rw [contract.step valid keys _ _ _ _ reached clock atClock allowed]
      apply AvoidsKeys.retain _ (retains_of_eq (finish_reserved _))
      have safe := old_key_fresh (fun e : Seed × σ => impl.view e.2) h.conns old i unique present
      have timed : Allowed (impl.entropy old.1) { impl.view old.2 with now := time } x := by
        by_cases tick : x = .tick
        · subst x
          exact True.intro
        · rw [atClock tick]
          exact allowed
      apply act_avoids _ { impl.view old.2 with now := time } _ _ safe timed
      intro draw
      have drawsNow : drawsKey (impl.view old.2) x = true := by
        cases x <;> exact draw
      exact current old present (by simp [needsKeys, clock, drawsNow])
    · split <;> exact unique

private theorem giveOne_preserves_keys (contract : Obligations c draws impl) (valid : ValidConfig c)
    (h : Host σ τ Seed) (inv : impl.HostInv c h) (unique : hostKeys (impl := impl) h)
    (time i : Nat) (x : Input) : hostKeys (impl := impl) (impl.giveOne h time i x) := by
  unfold Parts.giveOne
  cases present : h.conns[i]? with
  | none =>
    rw [show impl.refreshKeys h time i x = h by simp [Parts.refreshKeys, present]]
    exact feed_preserves_keys contract valid h inv unique time i x (by simp [present])
  | some entry =>
    by_cases needed : needsKeys (impl.view entry.2) time x = true
    · obtain ⟨after, keys, tokens⟩ := CurrentKeys.refresh_current contract valid h time i x inv entry present needed
      let input := Input.liveKeys (impl.liveKeys ((h.conns.eraseIdx i).map (·.2)))
      let next := impl.step (impl.entropy entry.1) entry.2 (impl.view entry.2).now input
      let ready := impl.refreshKeys h time i x
      have refresh : ready = impl.feed h (impl.view entry.2).now i input := by
        simp only [ready, Parts.refreshKeys, present, needed, ↓reduceIte, input]
      have readyInv : impl.HostInv c ready := impl.refreshKeys_inv inv time i x
      have readyKeys : hostKeys (impl := impl) ready := by
        rw [refresh]
        exact feed_preserves_keys contract valid h inv unique _ i input
          (by simp [input, needsKeys, drawsKey])
      apply feed_preserves_keys contract valid ready readyInv readyKeys time i x
      intro new hn _
      have bound := (List.getElem?_eq_some_iff.mp present).1
      change ready = { h with conns := h.conns.set i (entry.1, next) } at after
      rw [after] at hn ⊢
      simp only [List.getElem?_set_self bound, Option.some.injEq] at hn
      subst new
      simp only [List.eraseIdx_set_eq]
      simpa only [List.map_map, Function.comp_def] using And.intro keys tokens
    · rw [show impl.refreshKeys h time i x = h by simp [Parts.refreshKeys, present, needed]]
      exact feed_preserves_keys contract valid h inv unique time i x (by simp [present, needed])

private theorem give_preserves_keys (contract : Obligations c draws impl) (valid : ValidConfig c)
    (h : Host σ τ Seed) (inv : impl.HostInv c h) (unique : hostKeys (impl := impl) h)
    (time i : Nat) (x : Input) : hostKeys (impl := impl) (impl.give h time i x) := by
  unfold Parts.give
  split
  · exact unique
  · split
    · exact giveOne_preserves_keys contract valid _
        (impl.feed_inv (impl.refreshKeys_inv inv time i .tick) time i .tick)
        (giveOne_preserves_keys contract valid h inv unique time i .tick) time i x
    · exact giveOne_preserves_keys contract valid h inv unique time i x

private def hostSafe (h : Host σ τ Seed) : Prop := impl.HostInv c h ∧ hostKeys (impl := impl) h

private theorem tcp_preserves_keys (contract : Obligations c draws impl) (valid : ValidConfig c)
    (h : Host σ τ Seed) (safe : hostSafe (impl := impl) (c := c) h)
    (time k : Nat) (ch : TcpSpec.Choice) (e : TcpSpec.Event) (keep : Bool) :
    hostKeys (impl := impl) (impl.tcpEvent h time k ch e keep) := by
  have give {g : Host σ τ Seed} (hg : hostSafe (impl := impl) (c := c) g) (i : Nat) (x : Input) :
      hostSafe (impl := impl) (c := c) (impl.give g time i x) :=
    ⟨impl.give_inv hg.1 _ _ _, give_preserves_keys contract valid g hg.1 hg.2 _ _ _⟩
  have tell {g : Host σ τ Seed} (hg : hostSafe (impl := impl) (c := c) g) t f :
      hostSafe (impl := impl) (c := c) (impl.tell g time t f) := by
    unfold Parts.tell
    split
    · exact hg
    · split
      · exact hg
      · exact give hg _ _
  have endPath {g : Host σ τ Seed} (hg : hostSafe (impl := impl) (c := c) g) t ending :
      hostSafe (impl := impl) (c := c) (impl.endPath g time t ending) := by
    cases ending
    · exact hg
    · exact tell hg _ _
  have before : ∀ sock result irs reopens ack,
      hostSafe (impl := impl) (c := c) (impl.beforeArrival h time k sock result irs reopens ack) := by
    intro sock result irs reopens ack
    have base : hostSafe (impl := impl) (c := c)
        (h.afterTcp k sock result (keptIrs (impl.tcpView result.1) irs)) := safe
    cases reopens <;> cases ack <;> simp only [Parts.beforeArrival, Bool.false_eq_true, ↓reduceIte]
    · exact base
    · exact tell base _ _
    · exact endPath base _ _
    · exact tell (endPath base _ _) _ _
  have after {g : Host σ τ Seed} (hg : hostSafe (impl := impl) (c := c) g) :
      ∀ sock result irs reopens,
      hostSafe (impl := impl) (c := c) (impl.afterArrival g time sock result irs reopens) := by
    intro sock result irs reopens
    have report : ∀ t tcp irs, hostSafe (impl := impl) (c := c) (impl.report g time t tcp irs) := by
      intro t tcp irs
      unfold Parts.report
      split
      · exact hg
      · exact give hg _ _
    cases irs <;> cases reopens <;> simp only [Parts.afterArrival, Bool.false_eq_true, ↓reduceIte]
    · exact endPath (tell hg _ _) _ _
    · exact tell hg _ _
    · exact endPath (tell (report _ _ _) _ _) _ _
    · exact tell (report _ _ _) _ _
  unfold Parts.tcpEvent
  split
  · exact safe.2
  · split
    · exact safe.2
    · dsimp only
      split
      · unfold Parts.refuse
        exact safe.2
      · refine (after ?_ _ _ _ _).2
        split
        · exact before _ _ _ _ _
        · unfold Parts.arrive
          split
          · exact before _ _ _ _ _
          · exact give (before _ _ _ _ _) _ _

theorem Obligations.host_keys_unique (contract : Obligations c draws impl) (valid : ValidConfig c)
    {h : η} (reachable : impl.HostReachable c h) :
    HostKeysUnique ((impl.hostView h).conns.map fun entry => impl.view entry.2) := by
  change hostKeys (impl := impl) (impl.hostView h)
  induction reachable with
  | empty => rw [contract.empty]; exact ⟨.nil, .nil⟩
  | @start hs time seed _ _ ih =>
    obtain ⟨entries, view⟩ := contract.host_start hs time seed
    unfold hostKeys at *
    rw [entries, List.map_append, List.map_singleton, view]
    simpa [HostKeysUnique, liveKeysOf, keyed, isKeyed, List.filter_append, Initial] using ih
  | @step hs time x reached notStart ih =>
    have inv := contract.hostReachable reached
    rw [contract.host]
    cases x with
    | start c seed => exact absurd rfl (notStart c seed)
    | socket => simp only [Parts.hostOf]; split <;> exact ih
    | tcp => exact tcp_preserves_keys contract valid _ ⟨inv, ih⟩ _ _ _ _ _
    | input i y =>
      simp only [Parts.hostOf]
      split
      · split
        · exact ih
        · exact give_preserves_keys contract valid _ inv ih _ _ _
      · exact ih
    | drain =>
      suffices same :
          ((impl.hostView hs).conns.map fun entry =>
            impl.view (impl.step (impl.entropy entry.1) entry.2 (impl.view entry.2).now .drain)) =
          (impl.hostView hs).conns.map (fun entry => { impl.view entry.2 with output := [] }) by
        unfold hostKeys HostKeysUnique
        simp only [Parts.hostOf, List.map_map, Function.comp_def, same, liveKeys_projection]
        change HostKeysUnique ((impl.hostView hs).conns.map fun entry => impl.view entry.2) at ih
        unfold HostKeysUnique at ih
        rw [liveKeys_projection] at ih
        exact ih
      apply List.map_congr_left
      intro entry belongs
      obtain ⟨_, _, reach⟩ := inv entry belongs
      exact contract.drain_step valid reach

end Host

#print axioms Obligations.host_keys_unique

end MptcpEngine.Interface
