import SshMemory.Basic

/-! # Random draws: where they are read and why no index repeats

RFC 4253 sections 7.1 and 8 and RFC 4254 section 6.3.1 ask for fresh random
values: the KEXINIT cookie, the server's DH exponent and a locally sent fake
X11 cookie. The spec reads each from `Config.crypto` at the index
`(c.connection, s.randomIndex)`. This file shows:

* the three spec functions read their draw at the state's current counter
  (`freshOffer_cookie`, `receiveDh_draw`, `localRequestValue_x11`);
* each of them either reads no draw (its result is the same under any other
  draw source), or moves the counter by one, or (only `receiveDh`, on an f
  outside 1 < f < p-1) closes the connection (`receiveDh_draw`,
  `localRequest_noX11`); so a step that read a draw satisfies `MayDraw`;
* every engine step leaves the counter or moves it up by exactly one
  (`step_randomIndex`, `transition_randomIndex`), and a closed connection
  stays closed and reads no draw (`closed_no_draw`, `run_closed_stays`);
* so within one run every `MayDraw` step reads a different index
  (`run_draws_increase`), and draws of two runs differ unless both are the
  same connection at the same counter (`draws_distinct`). The connection numbers of the composed
  server are the composition's hypothesis: two live connections are given
  different `Config.connection`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SshSpec.Draws

open Ssh SshSpec

@[simp] theorem stop_randomIndex (s : State) (r : UInt32) : (stop s r).randomIndex = s.randomIndex :=
  rfl
@[simp] theorem emit_randomIndex (s : State) (m : Message) : (emit s m).randomIndex = s.randomIndex :=
  rfl
@[simp] theorem disconnect_randomIndex (s : State) (r : UInt32) :
    (disconnect s r).randomIndex = s.randomIndex := by
  unfold disconnect; split <;> rfl
@[simp] theorem putChannel_randomIndex (s : State) (ch : Channel) :
    (putChannel s ch).randomIndex = s.randomIndex := rfl
@[simp] theorem finishExchange_randomIndex (s : State) :
    (finishExchange s).randomIndex = s.randomIndex := by
  unfold finishExchange; repeat' split
  all_goals rfl

/-! ## The three draws read the current counter -/

/-- RFC 4253 section 7.1: the cookie of the offer is the draw at the current counter. -/
theorem freshOffer_cookie (c : Config) (s : State) :
    (freshOffer c s).cookie = c.crypto.cookie c.connection s.randomIndex := rfl

/-- RFC 4253 section 7.1: starting an exchange queues an offer whose cookie is
the draw at the old counter, and moves the counter by one. -/
theorem beginExchange_draw (c : Config) (s : State) :
    (beginExchange c s).randomIndex = s.randomIndex + 1 ∧
    (beginExchange c s).transportReady = s.transportReady ++ [.kexinit (freshOffer c s)] ∧
    (freshOffer c s).cookie = c.crypto.cookie c.connection s.randomIndex := ⟨rfl, rfl, rfl⟩

/-- RFC 4254 section 6.3.1: a locally sent X11 request carries the fake cookie
drawn at the current counter. -/
theorem localRequestValue_x11 (c : Config) (s : State) (single : Bool) (protocol real : Bytes)
    (screen : UInt32) :
    localRequestValue c s (.x11Req single protocol real screen) =
      .x11Req single protocol (c.crypto.fakeX11Cookie c.connection s.randomIndex) screen := rfl

/-- RFC 4254 section 6.3.1: an X11 request moves the counter by one; any other
request leaves it. -/
theorem localRequest_randomIndex (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (r : ChanReq) :
    (localRequest c s ch reply r).randomIndex =
      s.randomIndex + (match r with | .x11Req .. => 1 | _ => 0) := by
  unfold localRequest
  cases r <;> rfl

@[simp] theorem stop_closed (s : State) (r : UInt32) : (stop s r).closed = true := rfl
@[simp] theorem disconnect_closed (s : State) (r : UInt32) : (disconnect s r).closed = true := by
  unfold disconnect; split <;> rfl

/-- The configuration `c` with its exponent draws replaced by `ex`. -/
def withExponent (c : Config) (ex : Nat → Nat → Nat → Nat) : Config :=
  { c with crypto := { c.crypto with exponent := ex } }

/-- The configuration `c` with its fake X11 cookie draws replaced by `fx`. -/
def withX11Cookie (c : Config) (fx : Nat → Nat → Bytes) : Config :=
  { c with crypto := { c.crypto with fakeX11Cookie := fx } }

/-- RFC 4253 section 8: `receiveDh` either reads no exponent (its result is the
same under every exponent source, and the counter stays), or reads the exponent
at the current counter and then fails on an f outside 1 < f < p-1 (RFC 8268
section 4), which ends the connection, or reads it and moves the counter by one,
queueing the reply whose f is `g^y mod p` for the exponent y drawn at the old
counter (g = 2, q = (p - 1) / 2). -/
theorem receiveDh_draw (c : Config) (s : State) (e : Int) :
    ((receiveDh c s e).randomIndex = s.randomIndex ∧
      ∀ ex, receiveDh (withExponent c ex) s e = receiveDh c s e) ∨
    ((receiveDh c s e).randomIndex = s.randomIndex ∧ (receiveDh c s e).closed = true) ∨
    ((receiveDh c s e).randomIndex = s.randomIndex + 1 ∧
      ∃ x n host signature, s.exchange = some x ∧ x.negotiated = some n ∧
        (receiveDh c s e).transportReady = s.transportReady ++
          [.kexdhReply host
            (c.crypto.modPow 2 (c.crypto.exponent c.connection s.randomIndex
              ((groupPrime n.kex - 1) / 2)) (groupPrime n.kex)) signature, .newkeys]) := by
  rcases hx : s.exchange with _ | x
  · left
    simp only [receiveDh, hx]
    exact ⟨disconnect_randomIndex _ _, fun _ => by trivial⟩
  · rcases hn : x.negotiated with _ | n
    · left
      simp only [receiveDh, hx, hn]
      exact ⟨disconnect_randomIndex _ _, fun _ => by trivial⟩
    · by_cases h1 : (x.material.isSome || x.peer.isNone || x.pendingDh.isSome) = true
      · left
        simp only [receiveDh, hx, hn, h1, ↓reduceIte]
        exact ⟨disconnect_randomIndex _ _, fun _ => by trivial⟩
      · by_cases h2 : (!x.ownSent) = true
        · left
          simp only [receiveDh, hx, hn, h1, h2, ↓reduceIte]
          exact ⟨rfl, fun _ => by trivial⟩
        · by_cases h3 : s.peerIdentification.isNone = true
          · left
            simp only [receiveDh, hx, hn, h1, h2, h3, ↓reduceIte]
            exact ⟨disconnect_randomIndex _ _, fun _ => by trivial⟩
          · by_cases h4 : (e ≤ 1 || ((groupPrime n.kex : Nat) : Int) - 1 ≤ e) = true
            · left
              simp only [receiveDh, hx, hn, h1, h2, h3, h4, ↓reduceIte]
              exact ⟨disconnect_randomIndex _ _, fun _ => by trivial⟩
            · by_cases h5 : (c.crypto.modPow 2 (c.crypto.exponent c.connection s.randomIndex
                  ((groupPrime n.kex - 1) / 2)) (groupPrime n.kex) ≤ 1 ||
                  groupPrime n.kex - 1 ≤ c.crypto.modPow 2 (c.crypto.exponent c.connection
                    s.randomIndex ((groupPrime n.kex - 1) / 2)) (groupPrime n.kex)) = true
              · right; left
                simp only [receiveDh, hx, hn, h1, h2, h3, h4, h5, ↓reduceIte]
                exact ⟨disconnect_randomIndex _ _, disconnect_closed _ _⟩
              · right; right
                simp only [receiveDh, hx, hn, h1, h2, h3, h4, h5, ↓reduceIte]
                exact ⟨rfl, x, n, _, _, rfl, hn, rfl⟩

/-- RFC 4254 section 6.3.1: a channel request other than X11 reads no fake
cookie: its result is the same under every cookie source. -/
theorem localRequest_noX11 (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (r : ChanReq) (other : ∀ single protocol real screen, r ≠ .x11Req single protocol real screen)
    (fx : Nat → Nat → Bytes) :
    localRequest (withX11Cookie c fx) s ch reply r = localRequest c s ch reply r := by
  cases r
  case x11Req single protocol real screen => exact absurd rfl (other single protocol real screen)
  all_goals rfl

/-! ## Functions that read no draw -/

/-- Proves `(f s ..).randomIndex = s.randomIndex` for a helper built from the
ones above. -/
macro "ri_same" : tactic => `(tactic| (repeat' first
  | rfl
  | (simp only [stop_randomIndex, emit_randomIndex, disconnect_randomIndex,
      putChannel_randomIndex, finishExchange_randomIndex]; done)
  | split_ifs
  | split
  | dsimp only))

theorem receiveNewkeys_randomIndex (s : State) :
    (receiveNewkeys s).randomIndex = s.randomIndex := by
  unfold receiveNewkeys; ri_same

theorem authResult_randomIndex (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResult c s method ok).randomIndex = s.randomIndex := by
  unfold authResult; ri_same

theorem authenticate_randomIndex (c : Config) (s : State) (user service : Bytes)
    (m : AuthMethod) : (authenticate c s user service m).randomIndex = s.randomIndex := by
  unfold authenticate
  dsimp only
  repeat' first
    | (rw [authResult_randomIndex] <;> rfl)
    | rfl
    | split

theorem applyRequest_randomIndex (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    (applyRequest c s ch r).randomIndex = s.randomIndex := by
  cases r <;> rfl

theorem closeChannel_randomIndex (s : State) (ch : Channel) :
    (closeChannel s ch).randomIndex = s.randomIndex := rfl

theorem receiveClose_randomIndex (s : State) (ch : Channel) :
    (receiveClose s ch).randomIndex = s.randomIndex := by
  unfold receiveClose; ri_same

theorem receiveData_randomIndex (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) :
    (receiveData s ch kind data).randomIndex = s.randomIndex := by
  unfold receiveData; ri_same

theorem queueChannelRequest_randomIndex (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : (queueChannelRequest c s ch reply request).randomIndex = s.randomIndex := by
  unfold queueChannelRequest; ri_same

theorem receiveRequestReply_randomIndex (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    (receiveRequestReply c s ch accepted).randomIndex = s.randomIndex := by
  unfold receiveRequestReply
  repeat' first
    | (rw [applyRequest_randomIndex] <;> rfl)
    | (simp only [disconnect_randomIndex, putChannel_randomIndex]; done)
    | rfl
    | split
    | dsimp only

theorem receiveChannel_randomIndex (c : Config) (s : State) (ch : Channel) (m : Message) :
    (receiveChannel c s ch m).randomIndex = s.randomIndex := by
  unfold receiveChannel
  repeat' first
    | (rw [receiveData_randomIndex]; done)
    | (rw [receiveClose_randomIndex]; done)
    | (rw [queueChannelRequest_randomIndex]; done)
    | (rw [receiveRequestReply_randomIndex]; done)
    | (rw [applyRequest_randomIndex] <;> rfl)
    | (simp only [disconnect_randomIndex, putChannel_randomIndex]; done)
    | rfl
    | split
    | dsimp only

theorem queueGlobal_randomIndex (c : Config) (s : State) (reply : Bool) (request : GlobalReq) :
    (queueGlobal c s reply request).randomIndex = s.randomIndex := by
  unfold queueGlobal; ri_same

theorem receiveGlobalReply_randomIndex (c : Config) (s : State) (success : Bool) (data : Bytes) :
    (receiveGlobalReply c s success data).randomIndex = s.randomIndex := by
  unfold receiveGlobalReply; ri_same

theorem receiveOpen_randomIndex (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : (receiveOpen c s peer window maxPacket kind).randomIndex = s.randomIndex := by
  unfold receiveOpen; ri_same

theorem receiveConfirmation_randomIndex (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) :
    (receiveConfirmation c s localId peer window maxPacket data).randomIndex = s.randomIndex := by
  unfold receiveConfirmation; ri_same

theorem receiveOpenFailure_randomIndex (s : State) (localId reason : UInt32) :
    (receiveOpenFailure s localId reason).randomIndex = s.randomIndex := by
  unfold receiveOpenFailure; ri_same

theorem connectionMessage_randomIndex (c : Config) (s : State) (m : Message) :
    (connectionMessage c s m).randomIndex = s.randomIndex := by
  unfold connectionMessage
  repeat' split
  all_goals first
    | (rw [queueGlobal_randomIndex]; done)
    | (rw [receiveGlobalReply_randomIndex]; done)
    | (rw [receiveOpen_randomIndex]; done)
    | (rw [receiveConfirmation_randomIndex]; done)
    | (rw [receiveOpenFailure_randomIndex]; done)
    | (rw [receiveChannel_randomIndex]; done)
    | (rw [disconnect_randomIndex]; done)
    | rfl

/-- RFC 4252, RFC 4254: processing a packet reads no draw. -/
theorem process_randomIndex (c : Config) (s : State) :
    (process c s).randomIndex = s.randomIndex := by
  unfold process
  split
  · rfl
  · dsimp only
    repeat' split
    all_goals first
      | (rw [disconnect_randomIndex]; done)
      | (rw [authenticate_randomIndex]; done)
      | (rw [connectionMessage_randomIndex]; done)
      | rfl

theorem forwardResult_randomIndex (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : (forwardResult c s q accepted allocated).1.randomIndex = s.randomIndex := by
  unfold forwardResult; ri_same

theorem answerGlobal_randomIndex (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    (answerGlobal c s accepted allocated).randomIndex = s.randomIndex := by
  unfold answerGlobal
  split
  · rfl
  · rename_i q tail _
    dsimp only
    have same := forwardResult_randomIndex c { s with globalIn := tail } q accepted allocated
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = result at same ⊢
    obtain ⟨u, ok, data⟩ := result
    exact same

theorem answerRequest_randomIndex (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    (answerRequest c s ch accepted).randomIndex = s.randomIndex := by
  unfold answerRequest
  split
  · rfl
  · dsimp only
    split
    · rw [applyRequest_randomIndex]
    · rfl

theorem answerOpen_randomIndex (c : Config) (s : State) (o : Opening) (accepted : Bool)
    (reason : UInt32) : (answerOpen c s o accepted reason).randomIndex = s.randomIndex := by
  unfold answerOpen; ri_same

theorem openLocal_randomIndex (c : Config) (s : State) (id : UInt32) (kind : ChanType) :
    (openLocal c s id kind).randomIndex = s.randomIndex := by
  unfold openLocal; ri_same

/-! ## Functions that may read one draw -/

/-- A state change that reads at most one draw: the counter stays or moves by one. -/
def AtMostOne (s t : State) : Prop :=
  t.randomIndex = s.randomIndex ∨ t.randomIndex = s.randomIndex + 1

theorem AtMostOne.same {s t : State} (h : t.randomIndex = s.randomIndex) : AtMostOne s t :=
  Or.inl h

theorem AtMostOne.after {s u t : State} (first : u.randomIndex = s.randomIndex)
    (then_ : AtMostOne u t) : AtMostOne s t := by
  unfold AtMostOne at *; rw [first] at then_; exact then_

theorem AtMostOne.before {s u t : State} (first : AtMostOne s u)
    (then_ : t.randomIndex = u.randomIndex) : AtMostOne s t := by
  unfold AtMostOne at *; rw [then_]; exact first

theorem receiveDh_atMostOne (c : Config) (s : State) (e : Int) : AtMostOne s (receiveDh c s e) := by
  rcases receiveDh_draw c s e with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

theorem receiveKexinit_atMostOne (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    AtMostOne s (receiveKexinit c s k payload) := by
  have first : AtMostOne s (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at first ⊢
  repeat' first
    | (exact first.before (disconnect_randomIndex _ _))
    | exact first
    | (exact first.before rfl)
    | split

theorem receive_atMostOne (c : Config) (s : State) (p : Received) :
    AtMostOne s (SshSpec.receive c s p) := by
  rcases p with ⟨m, payload⟩
  unfold SshSpec.receive
  dsimp only
  have bump : ∀ u : State, u.randomIndex = s.randomIndex → AtMostOne s u := fun _ h => Or.inl h
  split
  · split
    · exact bump _ rfl
    · cases m <;> dsimp only
      all_goals first
        | exact bump _ rfl
        | exact bump _ (by simp)
        | (split <;> exact bump _ rfl)
        | exact AtMostOne.after rfl (receiveKexinit_atMostOne _ _ _ _)
        | exact AtMostOne.after rfl (receiveDh_atMostOne _ _ _)
        | exact bump _ (receiveNewkeys_randomIndex _)
  · cases m <;> dsimp only
    all_goals first
      | exact bump _ rfl
      | exact bump _ (by simp)
      | (split <;> exact bump _ rfl)
      | exact AtMostOne.after rfl (receiveKexinit_atMostOne _ _ _ _)
      | exact AtMostOne.after rfl (receiveDh_atMostOne _ _ _)
      | exact bump _ (receiveNewkeys_randomIndex _)

theorem sentEffects_atMostOne (c : Config) (s : State) (m : Message) :
    AtMostOne s (sentEffects c s m) := by
  cases m
  case kexinit k =>
    simp only [sentEffects]
    split
    · exact Or.inl rfl
    · exact AtMostOne.after rfl (receiveDh_atMostOne _ _ _)
  all_goals left
  all_goals simp only [sentEffects]
  all_goals (repeat' split) <;> simp

theorem flushTransport_atMostOne (c : Config) (s : State) :
    AtMostOne s (flushTransport c s) := by
  unfold flushTransport
  split
  · exact Or.inl rfl
  · exact AtMostOne.after rfl (sentEffects_atMostOne _ _ _)

theorem flushService_atMostOne (c : Config) (s : State) :
    AtMostOne s (flushService c s) := by
  unfold flushService
  split
  · exact Or.inl rfl
  · exact AtMostOne.after rfl (sentEffects_atMostOne _ _ _)

theorem tick_atMostOne (c : Config) (s : State) (elapsed : Nat) :
    AtMostOne s (tick c s elapsed) := by
  unfold tick
  dsimp only
  split
  · exact Or.inl (disconnect_randomIndex _ _)
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem transmitted_atMostOne (c : Config) (s : State) (epoch bytes : Nat) :
    AtMostOne s (transmitted c s epoch bytes) := by
  unfold transmitted
  dsimp only
  repeat' first
    | exact Or.inr rfl
    | exact Or.inl rfl
    | split

/-! ## Every step -/

/-- RFC 4253 sections 7.1, 8, RFC 4254 section 6.3.1: every engine step leaves
the draw counter or moves it up by exactly one. -/
theorem step_randomIndex {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t) :
    AtMostOne s t := by
  cases step
  case receive => exact receive_atMostOne _ _ _
  case process => exact Or.inl (process_randomIndex _ _)
  case rekey => exact Or.inr rfl
  case flushTransport => exact flushTransport_atMostOne _ _
  case flushService => exact flushService_atMostOne _ _
  case transmitted => exact transmitted_atMostOne _ _ _ _
  case tick => exact tick_atMostOne _ _ _
  case answerOpen => exact Or.inl (answerOpen_randomIndex _ _ _ _ _)
  case answerGlobal => exact Or.inl (answerGlobal_randomIndex _ _ _ _)
  case answerRequest => exact Or.inl (answerRequest_randomIndex _ _ _ _)
  case openLocal => exact Or.inl (openLocal_randomIndex _ _ _ _)
  case channelRequest ch reply request _ _ _ _ _ _ _ _ _ _ =>
    unfold AtMostOne
    rw [localRequest_randomIndex]
    cases request <;> simp
  case closeChannel => exact Or.inl (closeChannel_randomIndex _ _)
  case closeAfterExit => exact Or.inl (closeChannel_randomIndex _ _)
  case read =>
    unfold AtMostOne readData
    left
    split <;> rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inl (disconnect_randomIndex _ _)
    | exact Or.inl (by simp; done)
    | exact Or.inl (by simp [sendData, reportExit]; done)

/-- The same for every transition, refusals, empty drains and silent
failures included. -/
theorem transition_randomIndex {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) : AtMostOne s t := by
  cases tr with
  | step _ _ _ h => exact step_randomIndex h
  | refused | emptyTransport | emptyNotice => exact Or.inl rfl
  | silentFailure _ _ _ _ _ _ _ h =>
    have := step_randomIndex h
    exact this

/-- The counter never goes back along a run. -/
theorem run_randomIndex_mono {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) {n m : Nat}
    (le : n ≤ m) : (states n).randomIndex ≤ (states m).randomIndex := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    change (states n).randomIndex ≤ (states (k + 1)).randomIndex
    rcases transition_randomIndex (run.2 k) with h | h <;> omega

/-! ## A closed connection reads no draw -/

/-- No step from a closed state reads a draw: every step enabled there (a lost
transport, a read, EOF delivery, retirement, the two drains) keeps the counter
and the state stays closed. -/
theorem closed_no_draw {c : Config} {s t : State} {i : Input} (closed : s.closed = true)
    (step : EngineStep c s i t) : t.randomIndex = s.randomIndex ∧ t.closed = true := by
  cases step
  case transportLostClosed => exact ⟨rfl, closed⟩
  case read ch n kind bytes tail _ _ head _ =>
    unfold readData
    rw [head]
    exact ⟨rfl, closed⟩
  case deliverEof => exact ⟨rfl, closed⟩
  case retire => exact ⟨rfl, closed⟩
  case drainTransport => exact ⟨rfl, closed⟩
  case drainNotice => exact ⟨rfl, closed⟩
  all_goals (exfalso; simp_all)

/-- The same for every transition: refusals and empty drains change nothing,
and a silent failure is a step whose result is closed. -/
theorem transition_closed {c : Config} {s t : State} {i : Input} {o : Observation}
    (closed : s.closed = true) (tr : Transition c s i o t) :
    t.randomIndex = s.randomIndex ∧ t.closed = true := by
  cases tr with
  | step _ _ _ h => exact closed_no_draw closed h
  | refused | emptyTransport | emptyNotice => exact ⟨rfl, closed⟩
  | silentFailure _ _ _ _ _ _ _ h _ _ _ =>
    exact ⟨(closed_no_draw closed h).1, (closed_no_draw closed h).2⟩

/-- Along a run, once closed the state stays closed and the counter stays. -/
theorem run_closed_stays {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) {n m : Nat}
    (closed : (states n).closed = true) (le : n ≤ m) :
    (states m).randomIndex = (states n).randomIndex ∧ (states m).closed = true := by
  induction le with
  | refl => exact ⟨rfl, closed⟩
  | @step k _ ih =>
    have := transition_closed ih.2 (run.2 k)
    exact ⟨this.1.trans ih.1, this.2⟩

/-- A step from `s` to `t` that may have read the draw at `s.randomIndex`. The
spec reads draws only in `freshOffer` (through `beginExchange`, which always
moves the counter, `beginExchange_draw`), in `localRequestValue` and
`localRequest` (an X11 request moves the counter, `localRequest_randomIndex`;
any other request reads no cookie, `localRequest_noX11`), and in `receiveDh`,
which either reads nothing, or moves the counter, or fails on the f it computed
and closes the connection (`receiveDh_draw`). So a step that read a draw moved
the counter or closed a live connection. -/
def MayDraw (s t : State) : Prop :=
  t.randomIndex = s.randomIndex + 1 ∨ (s.closed = false ∧ t.closed = true)

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: within one run, a step
that may have read a draw reads a different index from every later step that
may read one. A step that closed the connection is followed by no drawing step
at all. -/
theorem run_draws_increase {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) {n m : Nat}
    (before : n < m) (drawsN : MayDraw (states n) (states (n + 1)))
    (drawsM : MayDraw (states m) (states (m + 1))) :
    (states n).randomIndex < (states m).randomIndex := by
  rcases drawsN with moved | ⟨_, closedN⟩
  · have := run_randomIndex_mono run (show n + 1 ≤ m by omega)
    omega
  · have stays := run_closed_stays run closedN (show n + 1 ≤ m by omega)
    have next := transition_closed stays.2 (run.2 m)
    rcases drawsM with movedM | ⟨liveM, _⟩
    · omega
    · rw [stays.2] at liveM; exact absurd liveM (by decide)

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: the draw indices
`(connection, counter)` of two steps of two runs (possibly the same run) that
may have read a draw are equal only when the connections are equal and, in one
run, only when they are the same step. Two live connections of one server are
given different `Config.connection`. -/
theorem draws_distinct {c₁ c₂ : Config} {st₁ st₂ : Nat → State} {in₁ in₂ : Nat → Input}
    {ob₁ ob₂ : Nat → Observation} (run₁ : Run c₁ st₁ in₁ ob₁) (run₂ : Run c₂ st₂ in₂ ob₂)
    {n m : Nat} (draws₁ : MayDraw (st₁ n) (st₁ (n + 1))) (draws₂ : MayDraw (st₂ m) (st₂ (m + 1)))
    (distinct : c₁.connection ≠ c₂.connection ∨ (c₁ = c₂ ∧ st₁ = st₂ ∧ n ≠ m)) :
    (c₁.connection, (st₁ n).randomIndex) ≠ (c₂.connection, (st₂ m).randomIndex) := by
  intro eq
  obtain ⟨hc, hi⟩ := Prod.mk.inj eq
  rcases distinct with different | ⟨rfl, rfl, ne⟩
  · exact different hc
  · rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have := run_draws_increase run₁ lt draws₁ draws₂; omega
    · have := run_draws_increase run₁ gt draws₂ draws₁; omega

end SshSpec.Draws

#print axioms SshSpec.Draws.step_randomIndex
#print axioms SshSpec.Draws.receiveDh_draw
#print axioms SshSpec.Draws.draws_distinct
#print axioms SshSpec.Draws.closed_no_draw
#print axioms SshSpec.Draws.run_draws_increase
#print axioms SshSpec.Draws.localRequest_noX11
