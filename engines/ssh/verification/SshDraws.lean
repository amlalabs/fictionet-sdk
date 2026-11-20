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
  `localRequest_noX11`);
* every engine step and every transition from `s` reads draws only at
  `(c.connection, s.randomIndex)`: it is the same under every draw source
  that agrees there (`step_draws_local`, `transition_draws_local`);
* so every engine step either may have read a draw (`MayDraw`: it moved the
  counter or closed a live connection), or is the same step under every
  other draw source (`step_draws`, and `transition_draws` for transitions,
  where the one other case is the refusal of an X11 request, which reads the
  fake cookie at the current counter and leaves the state);
* every engine step leaves the counter or moves it up by exactly one
  (`step_randomIndex`, `transition_randomIndex`), and a closed connection
  stays closed and reads no draw (`closed_no_draw`, `run_closed_stays`);
* so within one run a step that moved the counter read an index below every
  later counter (`run_draws_increase`), a step that closed the connection is
  followed by no `MayDraw` step (`run_closing_last`), and draws of two runs
  differ unless both are the same connection at the same counter
  (`draws_distinct`). The connection numbers of the composed server are the
  composition's hypothesis: two live connections are given different
  `Config.connection`. -/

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

/-- The configuration `c` with its three draw sources (KEXINIT cookies, DH
exponents, fake X11 cookies) replaced by `ck`, `ex` and `fx`. -/
def withDraws (c : Config) (ck : Nat → Nat → Bytes) (ex : Nat → Nat → Nat → Nat)
    (fx : Nat → Nat → Bytes) : Config :=
  { c with crypto := { c.crypto with cookie := ck, exponent := ex, fakeX11Cookie := fx } }

/-- `f c` reads no draw: replacing every draw source of `c` gives the same result. -/
def NoDraw (c : Config) (f : Config → State) : Prop :=
  ∀ ck ex fx, f (withDraws c ck ex fx) = f c

/-- The draw sources `ck`, `ex` and `fx` give the same values as those of `c` at
the one draw `(c.connection, index)`; elsewhere they may differ. -/
def AgreeAt (c : Config) (index : Nat) (ck : Nat → Nat → Bytes) (ex : Nat → Nat → Nat → Nat)
    (fx : Nat → Nat → Bytes) : Prop :=
  ck c.connection index = c.crypto.cookie c.connection index ∧
    (∀ q, ex c.connection index q = c.crypto.exponent c.connection index q) ∧
    fx c.connection index = c.crypto.fakeX11Cookie c.connection index

/-- `f c` reads draws only at `(c.connection, index)`: every draw source that
agrees there gives the same result. -/
def LocalAt (c : Config) (index : Nat) (f : Config → State) : Prop :=
  ∀ ck ex fx, AgreeAt c index ck ex fx → f (withDraws c ck ex fx) = f c

theorem NoDraw.localAt {c : Config} {index : Nat} {f : Config → State} (h : NoDraw c f) :
    LocalAt c index f := fun ck ex fx _ => h ck ex fx

@[simp] theorem withDraws_connection (c : Config) (ck ex fx) :
    (withDraws c ck ex fx).connection = c.connection := rfl

theorem withDraws_withDraws (c : Config) (ck ex fx ck' ex' fx') :
    withDraws (withDraws c ck ex fx) ck' ex' fx' = withDraws c ck' ex' fx' := rfl

/-- Putting the original sources back gives the original configuration. -/
theorem withDraws_self (c : Config) :
    withDraws c c.crypto.cookie c.crypto.exponent c.crypto.fakeX11Cookie = c := rfl

/-- Agreement is symmetric: `c` agrees with the replaced configuration at the same draw. -/
theorem AgreeAt.symm {c : Config} {index : Nat} {ck ex fx} (agree : AgreeAt c index ck ex fx) :
    AgreeAt (withDraws c ck ex fx) index c.crypto.cookie c.crypto.exponent
      c.crypto.fakeX11Cookie :=
  ⟨agree.1.symm, fun q => (agree.2.1 q).symm, agree.2.2.symm⟩

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: `f c`, applied to a
state whose counter is `index`, reads draws only at `(c.connection, index)`,
and it moved the counter by one, or ended closed, or read no draw. -/
def DrawsAt (c : Config) (index : Nat) (f : Config → State) : Prop :=
  LocalAt c index f ∧ ((f c).randomIndex = index + 1 ∨ (f c).closed = true ∨ NoDraw c f)

theorem DrawsAt.congr {c : Config} {index : Nat} {f g : Config → State}
    (same : ∀ c, f c = g c) (h : DrawsAt c index g) : DrawsAt c index f := by
  have : f = g := funext same
  subst this; exact h

theorem DrawsAt.none {c : Config} {index : Nat} {f : Config → State} (h : NoDraw c f) :
    DrawsAt c index f := ⟨h.localAt, Or.inr (Or.inr h)⟩

/-! ## The three draws are read only at the current counter -/

/-- RFC 4253 section 7.1: the offer reads only the cookie at the current counter. -/
theorem freshOffer_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) : freshOffer (withDraws c ck ex fx) s = freshOffer c s := by
  simp only [freshOffer, withDraws]
  rw [agree.1]

theorem beginExchange_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) :
    beginExchange (withDraws c ck ex fx) s = beginExchange c s := by
  simp only [beginExchange, freshOffer_local agree]

/-- RFC 4254 section 6.3.1: a local request reads only the fake cookie at the
current counter. -/
theorem localRequestValue_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) (r : ChanReq) :
    localRequestValue (withDraws c ck ex fx) s r = localRequestValue c s r := by
  cases r
  case x11Req => simp only [localRequestValue, withDraws]; rw [agree.2.2]
  all_goals rfl

theorem localRequest_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) (ch : Channel) (reply : Bool) (r : ChanReq) :
    localRequest (withDraws c ck ex fx) s ch reply r = localRequest c s ch reply r := by
  unfold localRequest
  rw [localRequestValue_local agree]
  cases r
  case x11Req => simp only [withDraws]; rw [agree.2.2]
  all_goals rfl

/-- RFC 4253 section 8: the reply reads only the exponent at the current counter. -/
theorem receiveDh_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) (e : Int) :
    receiveDh (withDraws c ck ex fx) s e = receiveDh c s e := by
  have fields : exchangeFields (withDraws c ck ex fx) = exchangeFields c := rfl
  have extend : ∀ alg k h n acc, extendKey (withDraws c ck ex fx).crypto alg k h n acc =
      extendKey c.crypto alg k h n acc := by
    intro alg k h n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro acc; simp only [extendKey]; exact ih _
  have derive : deriveMaterial (withDraws c ck ex fx).crypto = deriveMaterial c.crypto := by
    funext alg n k h sid
    simp only [deriveMaterial, deriveKey, extend]
    rfl
  unfold receiveDh
  rw [fields, derive]
  simp only [withDraws, agree.2.1]

theorem receiveKexinit_local {c : Config} {s : State} {ck ex fx}
    (agree : AgreeAt c s.randomIndex ck ex fx) (k : KexInit) (payload : Bytes) :
    receiveKexinit (withDraws c ck ex fx) s k payload = receiveKexinit c s k payload := by
  simp only [receiveKexinit, beginExchange_local agree]

/-- RFC 4253 section 8: `receiveDh` either reads no draw (its result is the
same under every draw source, and the counter stays), or reads the exponent
at the current counter and then fails on an f outside 1 < f < p-1 (RFC 8268
section 4), which ends the connection, or reads it and moves the counter by one,
queueing the reply whose f is `g^y mod p` for the exponent y drawn at the old
counter (g = 2, q = (p - 1) / 2). -/
theorem receiveDh_draw (c : Config) (s : State) (e : Int) :
    ((receiveDh c s e).randomIndex = s.randomIndex ∧ NoDraw c (fun c => receiveDh c s e)) ∨
    ((receiveDh c s e).randomIndex = s.randomIndex ∧ (receiveDh c s e).closed = true) ∨
    ((receiveDh c s e).randomIndex = s.randomIndex + 1 ∧
      ∃ x n m host signature, s.exchange = some x ∧ x.negotiated = some n ∧
        kexOf n.kex = some m ∧
        (receiveDh c s e).transportReady = s.transportReady ++
          [.kexdhReply host
            (c.crypto.modPow 2 (c.crypto.exponent c.connection s.randomIndex
              ((groupPrime m - 1) / 2)) (groupPrime m)) signature, .newkeys]) := by
  rcases hx : s.exchange with _ | x
  · left
    refine ⟨?_, fun _ _ _ => ?_⟩ <;>
      simp only [receiveDh, hx, disconnect_randomIndex]
  · rcases hn : x.negotiated with _ | n
    · left
      refine ⟨?_, fun _ _ _ => ?_⟩ <;>
        simp only [receiveDh, hx, hn, disconnect_randomIndex]
    · by_cases h1 : (x.material.isSome || x.peer.isNone || x.pendingDh.isSome) = true
      · left
        refine ⟨?_, fun _ _ _ => ?_⟩ <;>
          simp only [receiveDh, hx, hn, h1, ↓reduceIte, Bool.false_eq_true,
            disconnect_randomIndex]
      · by_cases h2 : (!x.ownSent) = true
        · left
          refine ⟨?_, fun _ _ _ => ?_⟩ <;>
            simp only [receiveDh, hx, hn, h1, h2, ↓reduceIte, Bool.false_eq_true,
              disconnect_randomIndex]
        · by_cases h3 : s.peerIdentification.isNone = true
          · left
            refine ⟨?_, fun _ _ _ => ?_⟩ <;>
              simp only [receiveDh, hx, hn, h1, h2, h3, ↓reduceIte, Bool.false_eq_true,
                disconnect_randomIndex]
          · rcases hk : kexOf n.kex with _ | m
            · left
              refine ⟨?_, fun _ _ _ => ?_⟩ <;>
                simp only [receiveDh, hx, hn, h1, h2, h3, hk, ↓reduceIte, Bool.false_eq_true,
                  disconnect_randomIndex]
            by_cases h4 : (e ≤ 1 || ((groupPrime m : Nat) : Int) - 1 ≤ e) = true
            · left
              refine ⟨?_, fun _ _ _ => ?_⟩ <;>
                simp only [receiveDh, hx, hn, h1, h2, h3, hk, h4, ↓reduceIte, Bool.false_eq_true,
                  disconnect_randomIndex]
            · by_cases h5 : (c.crypto.modPow 2 (c.crypto.exponent c.connection s.randomIndex
                  ((groupPrime m - 1) / 2)) (groupPrime m) ≤ 1 ||
                  groupPrime m - 1 ≤ c.crypto.modPow 2 (c.crypto.exponent c.connection
                    s.randomIndex ((groupPrime m - 1) / 2)) (groupPrime m)) = true
              · right; left
                simp only [receiveDh, hx, hn, h1, h2, h3, hk, h4, h5, ↓reduceIte]
                exact ⟨disconnect_randomIndex _ _, disconnect_closed _ _⟩
              · right; right
                simp only [receiveDh, hx, hn, h1, h2, h3, hk, h4, h5, ↓reduceIte]
                exact ⟨rfl, x, n, m, _, _, rfl, hn, hk, rfl⟩

/-- RFC 4254 section 6.3.1: a channel request other than X11 reads no draw:
its result is the same under every draw source. -/
theorem localRequest_noX11 (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (r : ChanReq) (other : ∀ single protocol real screen, r ≠ .x11Req single protocol real screen) :
    NoDraw c (fun c => localRequest c s ch reply r) := by
  intro ck ex fx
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
    | (apply first.before; simp; done)
    | split

/-- RFC 4253 sections 7.1, 9: a received KEXINIT either leaves an exchange running or ends
the connection. -/
theorem receiveKexinit_ends (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    (receiveKexinit c s k payload).exchange.isSome = true ∨
      (receiveKexinit c s k payload).closed = true := by
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u
  generalize firstKexinitRefused u k = f
  obtain ⟨r, v⟩ := f
  dsimp only
  split
  · exact .inr (disconnect_closed _ _)
  split
  · exact .inr (disconnect_closed _ _)
  · split
    · exact .inr (disconnect_closed _ _)
    · split
      · exact .inr (disconnect_closed _ _)
      · exact .inl rfl

/-- RFC 4253 section 8: a received KEXDH_INIT either leaves the exchange running (held or
answered) or ends the connection. -/
theorem receiveDh_ends (c : Config) (s : State) (e : Int) :
    (receiveDh c s e).exchange.isSome = true ∨ (receiveDh c s e).closed = true := by
  unfold receiveDh
  repeat' first
    | exact .inr (disconnect_closed _ _)
    | exact .inl rfl
    | (split <;> try dsimp only)

/-- The dispatch of a received message draws only by a KEXINIT or KEXDH_INIT, each of which
leaves an exchange running or ends the connection. -/
theorem receiveMessage_after (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) :
    (receiveMessage c s p seq e).randomIndex = s.randomIndex ∨
      (receiveMessage c s p seq e).exchange.isSome = true ∨
      (receiveMessage c s p seq e).closed = true := by
  rcases p with ⟨m, payload⟩
  cases m
  case kexinit k => exact .inr (receiveKexinit_ends _ _ _ _)
  case kexdhInit e => exact .inr (receiveDh_ends _ _ _)
  case newkeys => exact .inl (receiveNewkeys_randomIndex _)
  all_goals left
  all_goals simp only [receiveMessage]
  all_goals (try split) <;> rfl

theorem receivePacket_after (c : Config) (s : State) (p : Received) :
    (receivePacket c s p).randomIndex = s.randomIndex ∨
      (receivePacket c s p).exchange.isSome = true ∨ (receivePacket c s p).closed = true := by
  apply receivePacket_cases c s p (fun t => t.randomIndex = s.randomIndex ∨
    t.exchange.isSome = true ∨ t.closed = true)
  · exact .inr (.inr (disconnect_closed _ _))
  · intro x _ _; exact .inl rfl
  · exact receiveMessage_after _ _ _ _ _

theorem receiveMessage_atMostOne (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : AtMostOne s (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m
  case kexinit k => exact receiveKexinit_atMostOne _ _ _ _
  case kexdhInit e => exact receiveDh_atMostOne _ _ _
  case newkeys => exact Or.inl (receiveNewkeys_randomIndex _)
  all_goals left
  all_goals simp only [receiveMessage]
  all_goals (try split) <;> rfl

theorem receivePacket_atMostOne (c : Config) (s : State) (p : Received) :
    AtMostOne s (receivePacket c s p) := by
  apply receivePacket_cases c s p (fun t => AtMostOne s t)
  · exact Or.inl (disconnect_randomIndex _ _)
  · intro x _ _; exact Or.inl rfl
  · exact AtMostOne.after rfl (receiveMessage_atMostOne _ _ _ _ _)

/-- RFC 4253 sections 7.1, 8, 9, RFC 4344 section 3.1: a receive draws at most once: the
packet's KEXINIT or KEXDH_INIT leaves an exchange running or ends the connection, so the
rekey on receipt starts one only when the packet drew nothing. -/
theorem receive_atMostOne (c : Config) (s : State) (p : Received) :
    AtMostOne s (SshSpec.receive c s p) := by
  rw [SshSpec.receive]
  rcases receivePacket_after c s p with same | busy | closed
  · unfold rekeyOnReceipt
    split
    · exact Or.inr (by simp [beginExchange, same])
    · exact Or.inl same
  · rw [rekeyOnReceipt_busy c _ busy]; exact receivePacket_atMostOne c s p
  · rw [rekeyOnReceipt_stopped c _ closed]; exact receivePacket_atMostOne c s p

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

/-! ## Which functions read a draw -/

theorem receiveDh_drawsAt (c : Config) (s : State) (e : Int) :
    DrawsAt c s.randomIndex (fun c => receiveDh c s e) := by
  rcases receiveDh_draw c s e with ⟨_, same⟩ | ⟨_, closed⟩ | ⟨moved, _⟩
  · exact .none same
  · exact ⟨fun _ _ _ agree => receiveDh_local agree e, Or.inr (Or.inl closed)⟩
  · exact ⟨fun _ _ _ agree => receiveDh_local agree e, Or.inl moved⟩

/-- RFC 4253 section 7.1: a KEXINIT that starts an exchange draws the cookie of
our offer and moves the counter; one that answers our offer reads no draw. -/
theorem receiveKexinit_drawsAt (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    DrawsAt c s.randomIndex (fun c => receiveKexinit c s k payload) := by
  by_cases h : s.exchange.isNone = true
  · refine ⟨fun _ _ _ agree => receiveKexinit_local agree k payload, Or.inl ?_⟩
    unfold receiveKexinit
    simp only [h, ↓reduceIte, beginExchange]
    repeat' split
    all_goals simp [disconnect_randomIndex]
  · exact .none (fun _ _ _ => by simp only [receiveKexinit, h, ↓reduceIte, Bool.false_eq_true])

/-- RFC 4253 sections 7.1 and 8: the dispatch of a received message reads a draw only
through `receiveKexinit` and `receiveDh`. -/
theorem receiveMessage_drawsAt (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : DrawsAt c s.randomIndex (fun c => receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m
  case kexinit k => exact receiveKexinit_drawsAt c s k payload
  case kexdhInit e => exact receiveDh_drawsAt c s e
  all_goals exact .none (fun _ _ _ => rfl)

/-- RFC 4253 sections 7.1 and 8: taking a packet reads a draw only through
`receiveKexinit` and `receiveDh`. -/
theorem receivePacket_drawsAt (c : Config) (s : State) (p : Received) :
    DrawsAt c s.randomIndex (fun c => receivePacket c s p) := by
  by_cases hr : strictRefuses { s with receiveSequence := s.receiveSequence + 1 }
      p.message.number = true
  · exact .none (fun _ _ _ => by simp only [receivePacket, hr, ↓reduceIte])
  have msg := receiveMessage_drawsAt c
    { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo } p
    s.receiveSequence s.extInfo
  have eq : ∀ c', receivePacket c' s p =
      match s.exchange with
      | some x =>
        if x.skipNext then
          { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo,
                   exchange := some { x with skipNext := false } }
        else receiveMessage c'
          { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }
          p s.receiveSequence s.extInfo
      | none => receiveMessage c'
          { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }
          p s.receiveSequence s.extInfo := by
    intro c'
    simp only [receivePacket, hr, Bool.false_eq_true, ↓reduceIte]
    rfl
  rcases hx : s.exchange with _ | x
  · exact msg.congr (fun c => by simp only [eq, hx])
  · by_cases skip : x.skipNext = true
    · exact .none (fun _ _ _ => by simp only [eq, hx, skip, ↓reduceIte])
    · exact msg.congr fun c => by
        simp only [eq, hx, skip, Bool.false_eq_true, ↓reduceIte]

/-- RFC 4253 sections 7.1, 8, 9, RFC 4344 section 3.1: receiving a packet reads a draw
only through `receiveKexinit` and `receiveDh`, or, when the packet drew nothing and
rekeying is now due, through the cookie of the exchange it starts. -/
theorem receive_drawsAt (c : Config) (s : State) (p : Received) :
    DrawsAt c s.randomIndex (fun c => SshSpec.receive c s p) := by
  obtain ⟨loc0, outcome⟩ := receivePacket_drawsAt c s p
  have loc : ∀ ck ex fx, AgreeAt c s.randomIndex ck ex fx →
      receivePacket (withDraws c ck ex fx) s p = receivePacket c s p := loc0
  have rk : ∀ c', SshSpec.receive c' s p = rekeyOnReceipt c' (receivePacket c' s p) :=
    fun _ => rfl
  rcases receivePacket_after c s p with same | busy | closed
  · rcases outcome with moved | closed | nod
    · have m : (receivePacket c s p).randomIndex = s.randomIndex + 1 := moved
      omega
    · refine ⟨fun ck ex fx agree => ?_, Or.inr (Or.inl ?_)⟩
      · show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
        rw [rk, rk, loc ck ex fx agree, rekeyOnReceipt_stopped _ _ closed,
          rekeyOnReceipt_stopped _ _ closed]
      · show (SshSpec.receive c s p).closed = true
        rw [rk, rekeyOnReceipt_closed]; exact closed
    · have nod' : ∀ ck ex fx, receivePacket (withDraws c ck ex fx) s p = receivePacket c s p :=
        nod
      by_cases go : (!(receivePacket c s p).closed && rekeyDue (receivePacket c s p) &&
          (receivePacket c s p).exchange.isNone) = true
      · refine ⟨fun ck ex fx agree => ?_, Or.inl ?_⟩
        · show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
          rw [rk, rk, nod' ck ex fx]
          unfold rekeyOnReceipt
          simp only [go, ↓reduceIte]
          rw [← same] at agree
          exact beginExchange_local agree
        · show (SshSpec.receive c s p).randomIndex = s.randomIndex + 1
          rw [rk]
          unfold rekeyOnReceipt
          simp only [go, ↓reduceIte, beginExchange, same]
      · have idle : ∀ c', rekeyOnReceipt c' (receivePacket c s p) = receivePacket c s p := by
          intro c'; unfold rekeyOnReceipt; simp only [go, Bool.false_eq_true, ↓reduceIte]
        refine .none (fun ck ex fx => ?_)
        show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
        rw [rk, rk, nod' ck ex fx, idle, idle]
  · refine ⟨fun ck ex fx agree => ?_, ?_⟩
    · show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
      rw [rk, rk, loc ck ex fx agree, rekeyOnReceipt_busy _ _ busy,
        rekeyOnReceipt_busy _ _ busy]
    · have self : SshSpec.receive c s p = receivePacket c s p := by
        rw [rk, rekeyOnReceipt_busy _ _ busy]
      rcases outcome with moved | closed | nod
      · exact .inl (by show (SshSpec.receive c s p).randomIndex = _; rw [self]; exact moved)
      · exact .inr (.inl (by show (SshSpec.receive c s p).closed = _; rw [self]; exact closed))
      · have nod' : ∀ ck ex fx, receivePacket (withDraws c ck ex fx) s p =
            receivePacket c s p := nod
        refine .inr (.inr (fun ck ex fx => ?_))
        show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
        rw [rk, nod' ck ex fx, rekeyOnReceipt_busy _ _ busy, self]
  · refine ⟨fun ck ex fx agree => ?_, ?_⟩
    · show SshSpec.receive (withDraws c ck ex fx) s p = SshSpec.receive c s p
      rw [rk, rk, loc ck ex fx agree, rekeyOnReceipt_stopped _ _ closed,
        rekeyOnReceipt_stopped _ _ closed]
    · refine .inr (.inl ?_)
      show (SshSpec.receive c s p).closed = true
      rw [rk, rekeyOnReceipt_closed]; exact closed

/-- RFC 4253 section 8: sending our KEXINIT reads a draw only when it releases
a held KEXDH_INIT to `receiveDh`. -/
theorem sentEffects_drawsAt (c : Config) (s : State) (m : Message) :
    DrawsAt c s.randomIndex (fun c => sentEffects c s m) := by
  cases m
  case kexinit k =>
    rcases hp : s.exchange.bind (·.pendingDh) with _ | e
    · exact .none (fun _ _ _ => by simp only [sentEffects, hp])
    · have dh := receiveDh_drawsAt c
        { s with exchange := s.exchange.map fun x => { x with ownSent := true, pendingDh := none } }
        e
      exact dh.congr (fun c => by simp only [sentEffects, hp])
  all_goals exact .none (fun _ _ _ => rfl)

theorem flushTransport_drawsAt (c : Config) (s : State) :
    DrawsAt c s.randomIndex (fun c => flushTransport c s) := by
  rcases h : s.transportReady with _ | ⟨m, tail⟩
  · exact .none (fun _ _ _ => by simp only [flushTransport, h])
  · exact (sentEffects_drawsAt c (emit { s with transportReady := tail } m) m).congr
      (fun c => by simp only [flushTransport, h])

theorem flushService_drawsAt (c : Config) (s : State) :
    DrawsAt c s.randomIndex (fun c => flushService c s) := by
  rcases h : s.ready with _ | ⟨m, tail⟩
  · exact .none (fun _ _ _ => by simp only [flushService, h])
  · exact (sentEffects_drawsAt c (emit { s with ready := tail } m) m).congr
      (fun c => by simp only [flushService, h])

theorem tick_drawsAt (c : Config) (s : State) (elapsed : Nat) :
    DrawsAt c s.randomIndex (fun c => tick c s elapsed) := by
  have timeout : ∀ ck ex fx, (withDraws c ck ex fx).authTimeout = c.authTimeout :=
    fun _ _ _ => rfl
  refine ⟨fun ck ex fx agree => ?_, ?_⟩
  · simp only [tick, timeout, beginExchange_local (s := { s with now := s.now + elapsed }) agree]
  · simp only [NoDraw, tick, timeout]
    split_ifs <;> simp [beginExchange, disconnect_closed]

theorem transmitted_drawsAt (c : Config) (s : State) (epoch bytes : Nat) :
    DrawsAt c s.randomIndex (fun c => transmitted c s epoch bytes) := by
  refine ⟨fun ck ex fx agree => ?_, ?_⟩
  · unfold transmitted
    dsimp only
    split_ifs
    · exact beginExchange_local agree
    · rfl
    · exact beginExchange_local agree
    · rfl
  · simp only [NoDraw, transmitted]
    split_ifs <;> simp [beginExchange]

/-! ## Which steps read a draw -/

/-- A step from `s` to `t` that may have read the draw at `s.randomIndex`: it
moved the counter, or it closed a live connection. `step_draws` shows every
step that reads a draw is one of these. -/
def MayDraw (s t : State) : Prop :=
  t.randomIndex = s.randomIndex + 1 ∨ (s.closed = false ∧ t.closed = true)

/-- Closes a step case that reads no draw: the same constructor builds the step
under any draw source, its premises unchanged. -/
macro "no_draw " n:ident : tactic =>
  `(tactic| exact Or.inr fun _ _ _ => by apply $n <;> assumption)

/-- Turns a `DrawsAt` fact about a step's function into the step's result. -/
theorem DrawsAt.step {c : Config} {s : State} {f : Config → State} {i : Input}
    (h : DrawsAt c s.randomIndex f) (live : s.closed = false)
    (build : ∀ ck ex fx, EngineStep (withDraws c ck ex fx) s i (f (withDraws c ck ex fx))) :
    MayDraw s (f c) ∨ ∀ ck ex fx, EngineStep (withDraws c ck ex fx) s i (f c) := by
  rcases h.2 with moved | closed | same
  · exact Or.inl (Or.inl moved)
  · exact Or.inl (Or.inr ⟨live, closed⟩)
  · exact Or.inr fun ck ex fx => same ck ex fx ▸ build ck ex fx

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: every engine step
either may have read a draw (`MayDraw`: it moved the counter or closed a live
connection), or reads none: the same step is taken under every other source of
cookies, exponents and fake X11 cookies. -/
theorem step_draws {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t) :
    MayDraw s t ∨ ∀ ck ex fx, EngineStep (withDraws c ck ex fx) s i t := by
  cases step
  case receive p live identified ours room =>
    exact (receive_drawsAt c s p).step (f := fun c => SshSpec.receive c s p) live
      fun _ _ _ => .receive s p live identified ours room
  case rekey => exact Or.inl (Or.inl rfl)
  case flushTransport m tail live room notices accounted head fresh allowed valid fits =>
    exact (flushTransport_drawsAt c s).step (f := fun c => flushTransport c s) live
      fun _ _ _ => .flushTransport s m tail live room notices accounted head fresh allowed valid fits
  case flushService m tail live room notices accounted head fresh allowed valid fits =>
    exact (flushService_drawsAt c s).step (f := fun c => flushService c s) live
      fun _ _ _ => .flushService s m tail live room notices accounted head fresh allowed valid fits
  case transmitted epoch bytes live pending =>
    exact (transmitted_drawsAt c s epoch bytes).step (f := fun c => transmitted c s epoch bytes)
      live fun _ _ _ => .transmitted s epoch bytes live pending
  case tick elapsed live =>
    exact (tick_drawsAt c s elapsed).step (f := fun c => tick c s elapsed) live
      fun _ _ _ => .tick s elapsed live
  case channelRequest ch reply request live room notices known allowed confirmed no yes ok fits =>
    cases request
    case x11Req => exact Or.inl (Or.inl (localRequest_randomIndex c s ch reply _))
    all_goals
      exact Or.inr fun _ _ _ => (.channelRequest s ch reply _ live room notices known
        allowed confirmed no yes ok fits)
  case identify => no_draw EngineStep.identify
  case preamble => no_draw EngineStep.preamble
  case peerIdentification => no_draw EngineStep.peerIdentification
  case invalidIdentification => no_draw EngineStep.invalidIdentification
  case transportError => no_draw EngineStep.transportError
  case transportLost => no_draw EngineStep.transportLost
  case transportLostClosed => no_draw EngineStep.transportLostClosed
  case process => no_draw EngineStep.process
  case banner => no_draw EngineStep.banner
  case sendGeneric => no_draw EngineStep.sendGeneric
  case answerOpen => no_draw EngineStep.answerOpen
  case answerGlobal => no_draw EngineStep.answerGlobal
  case answerRequest => no_draw EngineStep.answerRequest
  case openLocal => no_draw EngineStep.openLocal
  case globalRequest => no_draw EngineStep.globalRequest
  case sendData ch kind bytes live room known confirmed notClosing window packet valid fits =>
    cases kind <;>
      exact Or.inr fun _ _ _ => .sendData s ch _ bytes live room known confirmed notClosing
        window packet valid fits
  case endOutput => no_draw EngineStep.endOutput
  case closeChannel => no_draw EngineStep.closeChannel
  case grantWindow => no_draw EngineStep.grantWindow
  case read => no_draw EngineStep.read
  case deliverEof => no_draw EngineStep.deliverEof
  case programExit => no_draw EngineStep.programExit
  case closeAfterExit => no_draw EngineStep.closeAfterExit
  case retire => no_draw EngineStep.retire
  case disconnect => no_draw EngineStep.disconnect
  case drainTransport => no_draw EngineStep.drainTransport
  case drainNotice => no_draw EngineStep.drainNotice
  case excessError => no_draw EngineStep.excessError
  case splitData => no_draw EngineStep.splitData
  case outputFailure => no_draw EngineStep.outputFailure
  case transportOutputFailure => no_draw EngineStep.transportOutputFailure
  case transportKeysSpent => no_draw EngineStep.transportKeysSpent
  case serviceKeysSpent => no_draw EngineStep.serviceKeysSpent

/-- Turns a step whose result reads draws only at the current counter into the
same step under a source that agrees there. -/
macro "local_step " n:ident h:term : tactic =>
  `(tactic| (have same := $h; beta_reduce at same; rw [← same]; apply $n <;> assumption))

/-- A step whose result reads no draw: the same constructor, its premises unchanged. -/
macro "same_step " n:ident : tactic => `(tactic| (apply $n <;> assumption))

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: every engine step from
`s` reads draws only at `(c.connection, s.randomIndex)`: under every source of
cookies, exponents and fake X11 cookies that agrees with `c` at that one draw,
the same step is taken to the same state. -/
theorem step_draws_local {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t) :
    ∀ ck ex fx, AgreeAt c s.randomIndex ck ex fx → EngineStep (withDraws c ck ex fx) s i t := by
  intro ck ex fx agree
  cases step
  case receive p _ _ _ _ =>
    local_step EngineStep.receive ((receive_drawsAt c s p).1 ck ex fx agree)
  case rekey => local_step EngineStep.rekey (beginExchange_local agree)
  case flushTransport =>
    local_step EngineStep.flushTransport ((flushTransport_drawsAt c s).1 ck ex fx agree)
  case flushService =>
    local_step EngineStep.flushService ((flushService_drawsAt c s).1 ck ex fx agree)
  case transmitted epoch bytes _ _ =>
    local_step EngineStep.transmitted ((transmitted_drawsAt c s epoch bytes).1 ck ex fx agree)
  case tick elapsed _ =>
    local_step EngineStep.tick ((tick_drawsAt c s elapsed).1 ck ex fx agree)
  case channelRequest ch reply request live room notices known allowed confirmed no yes valid fits =>
    rw [← localRequest_local agree]
    have value := localRequestValue_local agree request
    exact .channelRequest s ch reply request live room notices known allowed confirmed no yes
      (by rw [value]; exact valid) (by rw [value]; exact fits)
  case sendData ch kind bytes live room known confirmed notClosing window packet valid fits =>
    cases kind <;>
      exact .sendData s ch _ bytes live room known confirmed notClosing window packet valid fits
  case identify => same_step EngineStep.identify
  case preamble => same_step EngineStep.preamble
  case peerIdentification => same_step EngineStep.peerIdentification
  case invalidIdentification => same_step EngineStep.invalidIdentification
  case transportError => same_step EngineStep.transportError
  case transportLost => same_step EngineStep.transportLost
  case transportLostClosed => same_step EngineStep.transportLostClosed
  case process => same_step EngineStep.process
  case banner => same_step EngineStep.banner
  case sendGeneric => same_step EngineStep.sendGeneric
  case answerOpen => same_step EngineStep.answerOpen
  case answerGlobal => same_step EngineStep.answerGlobal
  case answerRequest => same_step EngineStep.answerRequest
  case openLocal => same_step EngineStep.openLocal
  case globalRequest => same_step EngineStep.globalRequest
  case endOutput => same_step EngineStep.endOutput
  case closeChannel => same_step EngineStep.closeChannel
  case grantWindow => same_step EngineStep.grantWindow
  case read => same_step EngineStep.read
  case deliverEof => same_step EngineStep.deliverEof
  case programExit => same_step EngineStep.programExit
  case closeAfterExit => same_step EngineStep.closeAfterExit
  case retire => same_step EngineStep.retire
  case disconnect => same_step EngineStep.disconnect
  case drainTransport => same_step EngineStep.drainTransport
  case drainNotice => same_step EngineStep.drainNotice
  case excessError => same_step EngineStep.excessError
  case splitData => same_step EngineStep.splitData
  case outputFailure => same_step EngineStep.outputFailure
  case transportOutputFailure => same_step EngineStep.transportOutputFailure
  case transportKeysSpent => same_step EngineStep.transportKeysSpent
  case serviceKeysSpent => same_step EngineStep.serviceKeysSpent

/-- A step that reads no draw has a step under every source, its premises unchanged. -/
macro "enabled " n:ident : tactic =>
  `(tactic| exact ⟨_, by apply $n <;> assumption⟩)

/-- An X11 channel request: the one input whose having a step can depend on a
draw (whether the request with its fake cookie is valid and fits). -/
def X11Request : Input → Prop
  | .channelRequest _ _ (.x11Req ..) => True
  | _ => False

/-- RFC 4253 sections 7.1 and 8: for every input but an X11 request, whether
some step is taken does not depend on the draws. -/
theorem step_enabled {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (other : ¬ X11Request i) : ∀ ck ex fx, ∃ t', EngineStep (withDraws c ck ex fx) s i t' := by
  intro ck ex fx
  cases step
  case receive p live identified ours room => exact ⟨_, .receive s p live identified ours room⟩
  case rekey live ours idle => exact ⟨_, .rekey s live ours idle⟩
  case flushTransport m tail live room notices accounted head fresh allowed valid fits =>
    exact ⟨_, .flushTransport s m tail live room notices accounted head fresh allowed valid fits⟩
  case flushService m tail live room notices accounted head fresh allowed valid fits =>
    exact ⟨_, .flushService s m tail live room notices accounted head fresh allowed valid fits⟩
  case transmitted epoch bytes live pending => exact ⟨_, .transmitted s epoch bytes live pending⟩
  case tick elapsed live => exact ⟨_, .tick s elapsed live⟩
  case channelRequest ch reply request live room notices known allowed confirmed no yes valid fits =>
    cases request
    case x11Req => exact absurd trivial other
    all_goals exact ⟨_, .channelRequest s ch reply _ live room notices known allowed confirmed
      no yes valid fits⟩
  case sendData ch kind bytes live room known confirmed notClosing window packet valid fits =>
    cases kind <;>
      exact ⟨_, .sendData s ch _ bytes live room known confirmed notClosing window packet valid fits⟩
  case identify => enabled EngineStep.identify
  case preamble => enabled EngineStep.preamble
  case peerIdentification => enabled EngineStep.peerIdentification
  case invalidIdentification => enabled EngineStep.invalidIdentification
  case transportError => enabled EngineStep.transportError
  case transportLost => enabled EngineStep.transportLost
  case transportLostClosed => enabled EngineStep.transportLostClosed
  case process => enabled EngineStep.process
  case banner => enabled EngineStep.banner
  case sendGeneric => enabled EngineStep.sendGeneric
  case answerOpen => enabled EngineStep.answerOpen
  case answerGlobal => enabled EngineStep.answerGlobal
  case answerRequest => enabled EngineStep.answerRequest
  case openLocal => enabled EngineStep.openLocal
  case globalRequest => enabled EngineStep.globalRequest
  case endOutput => enabled EngineStep.endOutput
  case closeChannel => enabled EngineStep.closeChannel
  case grantWindow => enabled EngineStep.grantWindow
  case read => enabled EngineStep.read
  case deliverEof => enabled EngineStep.deliverEof
  case programExit => enabled EngineStep.programExit
  case closeAfterExit => enabled EngineStep.closeAfterExit
  case retire => enabled EngineStep.retire
  case disconnect => enabled EngineStep.disconnect
  case drainTransport => enabled EngineStep.drainTransport
  case drainNotice => enabled EngineStep.drainNotice
  case excessError => enabled EngineStep.excessError
  case splitData => enabled EngineStep.splitData
  case outputFailure => enabled EngineStep.outputFailure
  case transportOutputFailure => enabled EngineStep.transportOutputFailure
  case transportKeysSpent => enabled EngineStep.transportKeysSpent
  case serviceKeysSpent => enabled EngineStep.serviceKeysSpent

/-- The same for every transition, with no draw source excepted: a transition
from `s` reads draws only at `(c.connection, s.randomIndex)`. A refusal is
included: no step is enabled under the replaced sources either. -/
theorem transition_draws_local {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) :
    ∀ ck ex fx, AgreeAt c s.randomIndex ck ex fx → (withDraws c ck ex fx).Valid →
      Transition (withDraws c ck ex fx) s i o t := by
  intro ck ex fx agree valid
  cases tr with
  | step _ _ _ h => exact .step _ _ _ valid (step_draws_local h ck ex fx agree)
  | refused _ _ application disabled =>
    refine .refused _ _ valid application fun ⟨t', h⟩ => disabled ⟨t', ?_⟩
    have back := step_draws_local h _ _ _ agree.symm
    rwa [withDraws_withDraws, withDraws_self] at back
  | emptyTransport _ empty => exact .emptyTransport _ valid empty
  | emptyNotice _ empty => exact .emptyNotice _ valid empty
  | silentFailure _ t packet reason desc lang _ h input closed farewell message notRejection =>
    exact .silentFailure _ _ t packet reason desc lang valid (step_draws_local h ck ex fx agree)
      input closed farewell message notRejection

/-- The same for every transition. Every transition may have read a draw, or
is the same transition under every other valid draw source (`Transition`
requires `Config.Valid`, which constrains the draws), or is the refusal of an
X11 request: whether that request is valid and fits can depend on its fake
cookie, so its refusal reads the draw at the current counter without moving
the counter, and the next X11 request reads the same index again
(`transition_draws_local`: the refusal is the same under every source that
agrees at that index). -/
theorem transition_draws {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) :
    MayDraw s t ∨ (o = .refused ∧ t = s ∧ X11Request i) ∨
      ∀ ck ex fx, (withDraws c ck ex fx).Valid → Transition (withDraws c ck ex fx) s i o t := by
  cases tr with
  | step _ _ _ h =>
    rcases step_draws h with draws | same
    · exact Or.inl draws
    · exact Or.inr (Or.inr fun ck ex fx valid => .step _ _ _ valid (same ck ex fx))
  | refused _ _ application disabled =>
    by_cases x11 : X11Request i
    · exact Or.inr (Or.inl ⟨rfl, rfl, x11⟩)
    · refine Or.inr (Or.inr fun ck ex fx valid =>
        .refused _ _ valid application fun ⟨t', h⟩ => disabled ?_)
      have back := step_enabled h x11 c.crypto.cookie c.crypto.exponent c.crypto.fakeX11Cookie
      rwa [withDraws_withDraws, withDraws_self] at back
  | emptyTransport _ empty =>
    exact Or.inr (Or.inr fun _ _ _ valid => .emptyTransport _ valid empty)
  | emptyNotice _ empty =>
    exact Or.inr (Or.inr fun _ _ _ valid => .emptyNotice _ valid empty)
  | silentFailure _ t packet reason desc lang _ h input closed farewell message notRejection =>
    rcases step_draws h with (moved | ⟨live, _⟩) | same
    · exact Or.inl (Or.inl moved)
    · exact Or.inl (Or.inr ⟨live, closed⟩)
    · exact Or.inr (Or.inr fun ck ex fx valid => .silentFailure _ _ t packet reason desc lang
        valid (same ck ex fx) input closed farewell message notRejection)

/-! ## No index read twice -/

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: within one run, a step
that moved the counter read an index below the counter of every later step. -/
theorem run_draws_increase {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) {n m : Nat}
    (before : n < m) (moved : (states (n + 1)).randomIndex = (states n).randomIndex + 1) :
    (states n).randomIndex < (states m).randomIndex := by
  have := run_randomIndex_mono run (show n + 1 ≤ m by omega)
  omega

/-- Within one run, a step that closed a live connection is followed by no
step that may read a draw: the state stays closed and the counter stays. -/
theorem run_closing_last {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) {n m : Nat}
    (closing : (states n).closed = false ∧ (states (n + 1)).closed = true) (before : n < m) :
    ¬ MayDraw (states m) (states (m + 1)) := by
  have stays := run_closed_stays run closing.2 (show n + 1 ≤ m by omega)
  have next := transition_closed stays.2 (run.2 m)
  rintro (movedM | ⟨liveM, _⟩)
  · omega
  · rw [stays.2] at liveM; exact absurd liveM (by decide)

/-- RFC 4253 sections 7.1 and 8, RFC 4254 section 6.3.1: the draw indices
`(connection, counter)` of two steps of two runs (possibly the same run) that
may have read a draw are equal only when the connections are equal and, in one
run, only when they are the same step. Every step from `s` reads only the draw
at `s.randomIndex` (`step_draws_local`), and every engine step that reads one
is such a step (`step_draws`). A transition that reads a draw without being
such a step is the refusal of an X11 request (`transition_draws`): its index is
read again by the next X11 request, whose fake cookie was never sent. Two live
connections of one server are given different `Config.connection`. -/
theorem draws_distinct {c₁ c₂ : Config} {st₁ st₂ : Nat → State} {in₁ in₂ : Nat → Input}
    {ob₁ ob₂ : Nat → Observation} (run₁ : Run c₁ st₁ in₁ ob₁) (run₂ : Run c₂ st₂ in₂ ob₂)
    {n m : Nat} (draws₁ : MayDraw (st₁ n) (st₁ (n + 1))) (draws₂ : MayDraw (st₂ m) (st₂ (m + 1)))
    (distinct : c₁.connection ≠ c₂.connection ∨ (c₁ = c₂ ∧ st₁ = st₂ ∧ n ≠ m)) :
    (c₁.connection, (st₁ n).randomIndex) ≠ (c₂.connection, (st₂ m).randomIndex) := by
  intro eq
  obtain ⟨hc, hi⟩ := Prod.mk.inj eq
  rcases distinct with different | ⟨rfl, rfl, ne⟩
  · exact different hc
  · have ordered : ∀ {a b : Nat}, a < b → MayDraw (st₁ a) (st₁ (a + 1)) →
        MayDraw (st₁ b) (st₁ (b + 1)) → (st₁ a).randomIndex ≠ (st₁ b).randomIndex := by
      intro a b lt da db same
      rcases da with moved | closing
      · have := run_draws_increase run₁ lt moved; omega
      · exact run_closing_last run₁ closing lt db
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact ordered lt draws₁ draws₂ hi
    · exact ordered gt draws₂ draws₁ hi.symm

end SshSpec.Draws

#print axioms SshSpec.Draws.step_randomIndex
#print axioms SshSpec.Draws.receiveDh_draw
#print axioms SshSpec.Draws.draws_distinct
#print axioms SshSpec.Draws.closed_no_draw
#print axioms SshSpec.Draws.run_draws_increase
#print axioms SshSpec.Draws.localRequest_noX11
#print axioms SshSpec.Draws.step_draws
#print axioms SshSpec.Draws.transition_draws
#print axioms SshSpec.Draws.run_closing_last
#print axioms SshSpec.Draws.step_draws_local
#print axioms SshSpec.Draws.transition_draws_local
#print axioms SshSpec.Draws.step_enabled
