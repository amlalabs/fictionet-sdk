import SshMemory.Basic

/-! Key exchange packets waiting in the transport queue.

RFC 4253 sections 7.1, 7.3, 8: an exchange sends one KEXINIT, one
KEXDH_REPLY and one NEWKEYS, in that order. `KexOk` says the transport
queue never holds more of each than the active exchange still owes, and
that the service queue holds none. This invariant bounds key exchange
packets, rather than the other messages or the bytes retained by them. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace SshSpec.Memory

open Ssh SshSpec

def isKexinit : Message → Bool
  | .kexinit _ => true
  | _ => false

def isReply : Message → Bool
  | .kexdhReply .. => true
  | _ => false

def isNewkeys : Message → Bool
  | .newkeys => true
  | _ => false

/-- The three packets one exchange sends. -/
def isKex (m : Message) : Bool := isKexinit m || isReply m || isNewkeys m

def nonKex (m : Message) : Bool := !isKex m

/-- RFC 4254 section 5.2: CHANNEL_DATA and CHANNEL_EXTENDED_DATA. -/
def isData : Message → Bool
  | .channelData .. | .channelExtendedData .. => true
  | _ => false

/-- A message a service or connection step may add to the service queue on
its own: not a key exchange packet and not data (data enters only by
`EngineStep.sendData` and `splitData`). -/
def fresh (m : Message) : Bool := nonKex m && !isData m

/-- Every message of `t`'s service queue was already in `s`'s or is `fresh`. -/
def ReadyFrom (s t : State) : Prop := ∀ m ∈ t.ready, m ∈ s.ready ∨ fresh m = true

theorem ReadyFrom.refl (s : State) : ReadyFrom s s := fun _ h => .inl h

theorem ReadyFrom.trans {s t u : State} (a : ReadyFrom s t) (b : ReadyFrom t u) :
    ReadyFrom s u := fun m hm => by
  rcases b m hm with h | h
  · exact a m h
  · exact .inr h

/-- A property of every service-queue message that `fresh` messages have is kept. -/
theorem ReadyFrom.all {s t : State} {P : Message → Bool} (h : ReadyFrom s t)
    (fresh_P : ∀ m, fresh m = true → P m = true) (hs : s.ready.all P = true) :
    t.ready.all P = true := by
  rw [List.all_eq_true] at hs ⊢
  intro m hm
  rcases h m hm with h | h
  · exact hs m h
  · exact fresh_P m h

theorem fresh_nonKex {m : Message} (h : fresh m = true) : nonKex m = true := by
  simp only [fresh, Bool.and_eq_true] at h
  exact h.1

theorem readyFrom_append {s t : State} {ms : List Message} (hr : t.ready = s.ready ++ ms)
    (hms : ms.all fresh = true) : ReadyFrom s t := fun m hm => by
  rw [hr, List.mem_append] at hm
  rcases hm with h | h
  · exact .inl h
  · exact .inr (List.all_eq_true.mp hms m h)

theorem readyFrom_sub {s t : State} (hr : ∀ m ∈ t.ready, m ∈ s.ready) : ReadyFrom s t :=
  fun m hm => .inl (hr m hm)

/-- RFC 4253 sections 7-11: what the transport queue holds: the exchange's
packets, UNIMPLEMENTED replies (section 11.4) and the generic IGNORE and
DEBUG messages (sections 11.2, 11.3). Service and connection messages go to
the service queue. -/
def transportKind : Message → Bool
  | .kexinit _ | .kexdhReply .. | .newkeys | .unimplemented _ | .ignore _ | .debug .. => true
  | _ => false

def owedKexinit : Option Exchange → Nat
  | some x => if x.ownSent then 0 else 1
  | none => 0

def owedReply : Option Exchange → Nat
  | some x => if x.material.isSome && !x.replySent then 1 else 0
  | none => 0

def owedNewkeys : Option Exchange → Nat
  | some x => if x.material.isSome && !x.sentNewkeys then 1 else 0
  | none => 0

/-- The exchange's own flags are consistent: keys are derived only after our
KEXINIT is sent, a reply or NEWKEYS is marked sent only after keys are
derived, and the peer's NEWKEYS is taken only after our reply is sent. -/
def FlagsOk : Option Exchange → Prop
  | some x =>
    (x.material.isSome = true → x.ownSent = true) ∧
    (x.material = none → x.replySent = false ∧ x.sentNewkeys = false) ∧
    (x.receivedNewkeys = true → x.replySent = true)
  | none => True

def KexInv (x : Option Exchange) (transport ready : List Message) : Prop :=
  transport.countP isKexinit ≤ owedKexinit x ∧
  transport.countP isReply ≤ owedReply x ∧
  transport.countP isNewkeys ≤ owedNewkeys x ∧
  FlagsOk x ∧
  ready.all nonKex = true

def KexOk (s : State) : Prop := KexInv s.exchange s.transportReady s.ready

theorem KexInv.clear {x : Option Exchange} {tr rd : List Message} (h : KexInv x tr rd) :
    KexInv x [] [] :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h.2.2.2.1, rfl⟩

theorem kex_disconnect {s : State} (h : KexOk s) (r : UInt32) : KexOk (disconnect s r) := by
  unfold KexOk
  rw [disconnect_exchange, disconnect_transportReady, disconnect_ready]
  exact h.clear

theorem kex_stop {s : State} (h : KexOk s) (r : UInt32) : KexOk (stop s r) := h.clear

/-- A fresh exchange owes its KEXINIT. -/
theorem kex_begin {c : Config} {s : State} (h : KexOk s) (idle : s.exchange = none) :
    KexOk (beginExchange c s) := by
  obtain ⟨hk, hr, hn, _, hs⟩ := h
  rw [idle] at hk hr hn
  simp only [owedKexinit, owedReply, owedNewkeys, Nat.le_zero] at hk hr hn
  refine ⟨?_, ?_, ?_, ?_, hs⟩
  · simp [beginExchange, List.countP_append, hk, isKexinit, owedKexinit]
  · simp [beginExchange, List.countP_append, hr, isReply, owedReply]
  · simp [beginExchange, List.countP_append, hn, isNewkeys, owedNewkeys]
  · simp [beginExchange, FlagsOk]

/-- Changing fields of the exchange other than its progress flags. -/
theorem KexInv.flags {x y : Exchange} {tr rd : List Message} (h : KexInv (some x) tr rd)
    (own : y.ownSent = x.ownSent) (material : y.material = x.material)
    (reply : y.replySent = x.replySent) (sent : y.sentNewkeys = x.sentNewkeys)
    (received : y.receivedNewkeys = x.receivedNewkeys) : KexInv (some y) tr rd := by
  simpa only [KexInv, owedKexinit, owedReply, owedNewkeys, FlagsOk, own, material, reply, sent,
    received] using h

theorem kex_receiveKexinit {c : Config} {s : State} (h : KexOk s) (k : KexInit)
    (payload : Bytes) : KexOk (receiveKexinit c s k payload) := by
  have started : KexOk (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · exact kex_begin h (Option.isNone_iff_eq_none.mp ‹_›)
    · exact h
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at started ⊢
  -- Strict KEX: the first KEXINITs' markers change no exchange bookkeeping.
  have first : KexOk (firstKexinitRefused u k).2 := by
    unfold firstKexinitRefused firstKexinit
    split
    · exact started
    · dsimp only
      split <;> split <;> exact started
  generalize firstKexinitRefused u k = f at first ⊢
  obtain ⟨refused, v⟩ := f
  dsimp only at first ⊢
  split
  · exact kex_disconnect first _
  split
  · exact kex_disconnect first _
  · rename_i x hx
    split
    · exact kex_disconnect first _
    · split
      · exact kex_disconnect first _
      · unfold KexOk at first ⊢
        rw [hx] at first
        exact first.flags rfl rfl rfl rfl rfl

/-- RFC 4253 section 8: deriving keys queues the reply and NEWKEYS. -/
theorem kex_receiveDh {c : Config} {s : State} (h : KexOk s) (e : Int) :
    KexOk (receiveDh c s e) := by
  unfold receiveDh
  split
  · exact kex_disconnect h _
  · rename_i x hx
    split
    · exact kex_disconnect h _
    · rename_i n hn
      split
      · exact kex_disconnect h _
      · rename_i guard
        split
        · unfold KexOk at h ⊢
          rw [hx] at h
          exact h.flags rfl rfl rfl rfl rfl
        · rename_i own
          split
          · exact kex_disconnect h _
          · split
            · exact kex_disconnect h _
            dsimp only
            split
            · exact kex_disconnect h _
            split
            · exact kex_disconnect h _
            · unfold KexOk at h ⊢
              rw [hx] at h
              obtain ⟨hk, hr, hw, ⟨_, fresh, recv⟩, hs⟩ := h
              have noMaterial : x.material = none := by
                cases hm : x.material with
                | none => rfl
                | some m => simp [hm] at guard
              have sentOwn : x.ownSent = true := by simpa using own
              obtain ⟨noReply, noNew⟩ := fresh noMaterial
              simp only [owedKexinit, owedReply, owedNewkeys, noMaterial, Option.isSome_none,
                Bool.false_and, Bool.false_eq_true, ite_false, Nat.le_zero] at hk hr hw
              refine ⟨?_, ?_, ?_, ?_, hs⟩
              · simpa [List.countP_append, List.countP_cons, isKexinit, owedKexinit, sentOwn] using hk
              · simp [List.countP_append, List.countP_cons, isReply, owedReply, hr, noReply]
              · simp [List.countP_append, List.countP_cons, isNewkeys, owedNewkeys, hw, noNew]
              · exact ⟨fun _ => sentOwn, by simp, fun received => by
                  have := recv received
                  simp [noReply] at this⟩

/-- RFC 4253 section 7.3: an exchange that has sent and received NEWKEYS owes
nothing. -/
theorem KexInv.finish {x : Exchange} {tr rd : List Message} (h : KexInv (some x) tr rd)
    (sent : x.sentNewkeys = true) (received : x.receivedNewkeys = true) : KexInv none tr rd := by
  obtain ⟨hk, hr, hw, ⟨own, fresh, recv⟩, hs⟩ := h
  have material : x.material.isSome = true := by
    cases hm : x.material with
    | none => simp [(fresh hm).2] at sent
    | some m => rfl
  refine ⟨?_, ?_, ?_, trivial, hs⟩
  · simpa [owedKexinit, own material] using hk
  · simpa [owedReply, recv received] using hr
  · simpa [owedNewkeys, sent] using hw

theorem kex_finishExchange {s : State} (h : KexOk s) : KexOk (finishExchange s) := by
  unfold finishExchange
  split
  · rename_i x hx
    split
    · rename_i both
      unfold KexOk at h ⊢
      rw [hx] at h
      simp only [Bool.and_eq_true] at both
      exact h.finish both.1 both.2
    · exact h
  · exact h

theorem kex_receiveNewkeys {s : State} (h : KexOk s) : KexOk (receiveNewkeys s) := by
  unfold receiveNewkeys
  split
  · exact kex_disconnect h _
  · rename_i x hx
    split
    · exact kex_disconnect h _
    · rename_i keys hkeys
      split
      · exact kex_disconnect h _
      · rename_i guard
        apply kex_finishExchange
        unfold KexOk at h ⊢
        rw [hx] at h
        obtain ⟨hk, hr, hw, ⟨own, fresh, _⟩, hs⟩ := h
        have replied : x.replySent = true := by
          cases hrs : x.replySent with
          | true => rfl
          | false => simp [hrs] at guard
        exact ⟨hk, hr, hw, ⟨own, fresh, fun _ => replied⟩, hs⟩

/-! ## Steps that leave the exchange alone -/

/-- The exchange is unchanged, the transport queue gains no key exchange
packet and nothing but transport messages (`transportKind`), and the
service queue gains only messages it held or `fresh` ones (no key exchange
packet and no data). Every step of the service and connection protocols
except `sendData` has this shape. -/
def Svc (s t : State) : Prop :=
  t.exchange = s.exchange ∧
  t.transportReady.countP isKexinit ≤ s.transportReady.countP isKexinit ∧
  t.transportReady.countP isReply ≤ s.transportReady.countP isReply ∧
  t.transportReady.countP isNewkeys ≤ s.transportReady.countP isNewkeys ∧
  ReadyFrom s t ∧
  (s.transportReady.all transportKind = true → t.transportReady.all transportKind = true)

theorem Svc.refl (s : State) : Svc s s :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ReadyFrom.refl s, id⟩

theorem Svc.trans {s t u : State} (a : Svc s t) (b : Svc t u) : Svc s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    a.2.2.2.2.1.trans b.2.2.2.2.1, fun h => b.2.2.2.2.2 (a.2.2.2.2.2 h)⟩

theorem Svc.kex {s t : State} (step : Svc s t) (h : KexOk s) : KexOk t := by
  obtain ⟨hx, hk, hr, hw, hs, _⟩ := step
  unfold KexOk
  rw [hx]
  exact ⟨hk.trans h.1, hr.trans h.2.1, hw.trans h.2.2.1, h.2.2.2.1,
    hs.all (fun _ => fresh_nonKex) h.2.2.2.2⟩

theorem svc_disconnect (s : State) (r : UInt32) : Svc s (disconnect s r) := by
  refine ⟨disconnect_exchange s r, ?_, ?_, ?_, fun m hm => ?_, fun _ => ?_⟩ <;> (try simp at hm) <;> simp

/-- The three fields `Svc` reads are unchanged. -/
theorem svc_same {s t : State} (hx : t.exchange = s.exchange)
    (ht : t.transportReady = s.transportReady) (hr : t.ready = s.ready) : Svc s t := by
  refine ⟨hx, ?_, ?_, ?_, readyFrom_sub (fun m hm => hr ▸ hm), ?_⟩ <;> simp [ht]

/-- The service queue gains `fresh` messages. -/
theorem svc_ready {s t : State} {ms : List Message} (hx : t.exchange = s.exchange)
    (ht : t.transportReady = s.transportReady) (hr : t.ready = s.ready ++ ms)
    (hms : ms.all fresh = true) : Svc s t := by
  refine ⟨hx, ?_, ?_, ?_, readyFrom_append hr hms, ?_⟩ <;> simp [ht]

/-- The transport queue gains a transport message that is not a key
exchange packet. -/
theorem svc_transport {s t : State} {m : Message} (hx : t.exchange = s.exchange)
    (ht : t.transportReady = s.transportReady ++ [m]) (hr : t.ready = s.ready)
    (hm : nonKex m = true) (kind : transportKind m = true) : Svc s t := by
  simp only [nonKex, isKex, Bool.not_eq_true', Bool.or_eq_false_iff] at hm
  refine ⟨hx, ?_, ?_, ?_, readyFrom_sub (fun m hm => hr ▸ hm), ?_⟩ <;>
    simp [ht, List.countP_append, List.all_append, hm, kind]

/-- Proves `Svc` for a helper whose branches set fields directly. -/
macro "svc_fields" : tactic => `(tactic| first | exact svc_same rfl rfl rfl | (refine svc_ready rfl rfl rfl ?_; rfl) | (refine svc_transport rfl rfl rfl ?_ ?_ <;> rfl) | (refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact ReadyFrom.refl _ | exact readyFrom_sub (fun _ h => h) | (exact readyFrom_append rfl rfl) | simp +contextual [ReadyFrom, List.countP_append, List.all_append, nonKex, isKex, isKexinit, isReply, isNewkeys, transportKind, fresh, isData]))

theorem requestReply_fresh (peer : UInt32) (reply accepted : Bool) :
    (requestReply peer reply accepted).all fresh = true := by
  cases reply <;> cases accepted <;> rfl

theorem requestReplies_fresh (peer : UInt32) (qs : List PendingRequest) :
    ((qs.map (fun q => requestReply peer q.wantReply false)).flatten).all fresh = true := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons, List.all_append, ih, Bool.and_true]
    exact requestReply_fresh _ _ _

theorem svc_ite {s a b : State} {p : Prop} [Decidable p] (ha : Svc s a) (hb : Svc s b) :
    Svc s (if p then a else b) := by
  split <;> assumption

theorem svc_putChannel (s : State) (ch : Channel) : Svc s (putChannel s ch) := Svc.refl s

theorem svc_applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    Svc s (applyRequest c s ch r) := by
  cases r <;> exact Svc.refl s

theorem svc_closeChannel (s : State) (ch : Channel) : Svc s (closeChannel s ch) := by
  refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, readyFrom_append (ms := _ ++ _) (by
    simp only [closeChannel, putChannel_ready, List.append_assoc]; rfl) ?_, id⟩
  simp only [List.all_append, requestReplies_fresh, Bool.true_and]
  split <;> rfl

theorem svc_receiveClose (s : State) (ch : Channel) : Svc s (receiveClose s ch) := by
  unfold receiveClose
  refine Svc.trans ?_ (svc_closeChannel _ _)
  refine ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, readyFrom_sub fun m hm => ?_, id⟩
  simp only [putChannel_ready, List.mem_filter] at hm
  exact hm.1

theorem svc_receiveData (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) :
    Svc s (receiveData s ch kind data) := by
  unfold receiveData
  split
  · exact svc_disconnect _ _
  · exact Svc.refl s

theorem svc_queueChannelRequest (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : Svc s (queueChannelRequest c s ch reply request) := by
  have replies := requestReply_fresh ch.peer
  unfold queueChannelRequest
  dsimp only
  repeat' split
  · exact svc_ready rfl rfl rfl (replies _ _)
  · exact svc_same rfl rfl rfl
  · exact Svc.refl s

theorem svc_receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Svc s (receiveRequestReply c s ch accepted) := by
  unfold receiveRequestReply
  split
  · exact svc_disconnect _ _
  · split
    · exact svc_disconnect _ _
    · dsimp only
      split
      · split <;> svc_fields
      · split
        · exact Svc.trans (by svc_fields) (svc_applyRequest _ _ _ _)
        · svc_fields

theorem svc_receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) :
    Svc s (receiveChannel c s ch m) := by
  unfold receiveChannel
  split
  · exact svc_disconnect _ _
  · split
    · exact svc_receiveData _ _ _ _
    · exact svc_receiveData _ _ _ _
    · split
      · exact svc_disconnect _ _
      · exact Svc.refl s
    · split
      · exact svc_disconnect _ _
      · exact Svc.refl s
    · exact svc_receiveClose _ _
    · split
      · exact Svc.refl s
      · split
        · split
          · exact svc_disconnect _ _
          · split
            · dsimp only
              exact svc_ite (by svc_fields) (Svc.trans (by svc_fields) (svc_applyRequest _ _ _ _))
            · exact Svc.refl s
        · exact svc_queueChannelRequest _ _ _ _ _
    · exact svc_receiveRequestReply _ _ _ _
    · exact svc_receiveRequestReply _ _ _ _
    · exact svc_disconnect _ _

theorem svc_queueGlobal (c : Config) (s : State) (reply : Bool) (request : GlobalReq) :
    Svc s (queueGlobal c s reply request) := by
  unfold queueGlobal
  dsimp only
  repeat' split
  all_goals svc_fields

theorem svc_receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) :
    Svc s (receiveGlobalReply c s success data) := by
  unfold receiveGlobalReply
  split
  · exact svc_disconnect _ _
  · dsimp only
    repeat' split
    all_goals first
      | exact Svc.trans (by svc_fields) (svc_disconnect _ _)
      | svc_fields

theorem svc_receiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : Svc s (receiveOpen c s peer window maxPacket kind) := by
  unfold receiveOpen
  repeat' split
  all_goals first
    | exact svc_disconnect _ _
    | svc_fields

theorem svc_receiveConfirmation (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) : Svc s (receiveConfirmation c s localId peer window maxPacket data) := by
  unfold receiveConfirmation
  repeat' split
  all_goals first
    | exact svc_disconnect _ _
    | svc_fields

theorem svc_receiveOpenFailure (s : State) (localId reason : UInt32) :
    Svc s (receiveOpenFailure s localId reason) := by
  unfold receiveOpenFailure
  split
  · svc_fields
  · exact svc_disconnect _ _

theorem svc_connectionMessage (c : Config) (s : State) (m : Message) :
    Svc s (connectionMessage c s m) := by
  unfold connectionMessage
  repeat' split
  all_goals first
    | exact svc_queueGlobal _ _ _ _
    | exact svc_receiveGlobalReply _ _ _ _
    | exact svc_receiveOpen _ _ _ _ _ _
    | exact svc_receiveConfirmation _ _ _ _ _ _ _
    | exact svc_receiveOpenFailure _ _ _
    | exact svc_receiveChannel _ _ _ _
    | exact svc_disconnect _ _

theorem svc_authReply (s : State) (m : Message) (continuation : Bool) (hm : fresh m = true) :
    Svc s (authReply s m continuation) :=
  svc_ready (ms := [m]) rfl rfl rfl (by simp [hm])

theorem svc_authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    Svc s (authResult c s method ok) := by
  unfold authResult
  dsimp only
  repeat' split
  all_goals exact Svc.trans (by svc_fields) (svc_authReply _ _ _ rfl)

theorem svc_authenticate (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    Svc s (authenticate c s user service m) := by
  unfold authenticate
  dsimp only
  repeat' split
  all_goals first
    | exact Svc.trans (by svc_fields) (svc_authResult _ _ _ _)
    | exact Svc.trans (by svc_fields) (svc_authReply _ _ _ rfl)

theorem svc_process (c : Config) (s : State) : Svc s (process c s) := by
  unfold process
  split
  · exact Svc.refl s
  · dsimp only
    repeat' split
    all_goals first
      | exact Svc.trans (by svc_fields) (svc_disconnect _ _)
      | exact Svc.trans (by svc_fields) (svc_authenticate _ _ _ _ _)
      | exact Svc.trans (by svc_fields) (svc_connectionMessage _ _ _)
      | svc_fields

end SshSpec.Memory
