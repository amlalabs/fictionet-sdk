import Http2EngineSpec

namespace Http2Spec.Interface.Refines

open Http2Spec

theorem scope_not_stream (d : Direction) (e e' : ErrorCode) :
    Scope d true e ≠ .stream e' := by
  unfold Scope; split <;> simp

/-- Error codes FrameError reports are ones a sender may put on the wire. -/
def FaultOK : Fault → Prop
  | .blocked => True
  | .stream e => e.valid = true
  | .connection e => e.valid = true

theorem scope_ok (d : Direction) (b : Bool) (e : ErrorCode) (he : e.valid = true) :
    FaultOK (Scope d b e) := by
  unfold Scope; split
  · trivial
  · split <;> exact he

theorem windowError_ok (w : Int) (n : Nat) (e : ErrorCode) (h : WindowError w n = some e) :
    e.valid = true := by
  unfold WindowError at h
  split at h
  · injection h with h; subst h; rfl
  · split at h
    · injection h with h; subst h; rfl
    · cases h

theorem forbidden_ok (s : Http2Spec.State) (d : Direction) (p : Bool) :
    (∀ e, Forbidden s d p = .streamError e → e.valid = true) ∧
    (∀ e, Forbidden s d p = .connectionError e → e.valid = true) := by
  unfold Forbidden
  constructor <;> intro e h <;> repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

theorem headersTransition_ok (s : Http2Spec.State) (d : Direction) (b : Bool) :
    (∀ e, HeadersTransition s d b = .streamError e → e.valid = true) ∧
    (∀ e, HeadersTransition s d b = .connectionError e → e.valid = true) := by
  unfold HeadersTransition
  constructor <;> intro e h <;> split at h
  all_goals first
    | cases h
    | exact (forbidden_ok _ _ _).1 e h
    | exact (forbidden_ok _ _ _).2 e h

theorem transition_ok (s : Http2Spec.State) (d : Direction) (m : Message) :
    (∀ e, Transition s d m = .streamError e → e.valid = true) ∧
    (∀ e, Transition s d m = .connectionError e → e.valid = true) := by
  unfold Transition
  constructor <;> intro e h <;> dsimp only at h <;> repeat' split at h
  all_goals first
    | cases h
    | exact (forbidden_ok _ _ _).1 e h
    | exact (forbidden_ok _ _ _).2 e h
    | exact (headersTransition_ok _ _ _).1 e h
    | exact (headersTransition_ok _ _ _).2 e h


/-! ## What FrameError decides

`FrameError` is the kernel's check of one frame against the connection. The
facts below are read off its definition, one message at a time. -/

/-- A property of a FrameError result, in a form `apply` can take apart. -/
def Res (P : Option Fault → Prop) (o : Option Fault) : Prop := P o

theorem res_ite {P : Option Fault → Prop} {p : Prop} [Decidable p] {a b : Option Fault}
    (ha : p → Res P a) (hb : ¬ p → Res P b) : Res P (if p then a else b) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- Take a FrameError result apart into its returns. -/
macro "fe_cases" : tactic =>
  `(tactic| repeat' (first | (apply res_ite <;> intro _) | split))

set_option maxHeartbeats 4000000 in
theorem frameError_res_ok (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    Res (fun o => ∀ f, o = some f → FaultOK f) (FrameError c d id m) := by
  cases m <;> simp only [FrameError, Id.run] <;> fe_cases
  all_goals intro f h
  all_goals first
    | (have h' : (none : Option Fault) = some f := h; cases h')
    | (obtain rfl := Option.some.inj h
       first
         | trivial
         | (apply scope_ok; first | rfl | (apply windowError_ok; assumption))
         | (apply (transition_ok _ _ _).1; assumption)
         | (apply (transition_ok _ _ _).2; assumption))

/-- RFC 9113 section 7: every error code FrameError reports is a defined one. -/
theorem frameError_ok (c : Connection) (d : Direction) (id : Nat) (m : Message) (f : Fault)
    (h : FrameError c d id m = some f) : FaultOK f :=
  frameError_res_ok c d id m f h

theorem scope_send (b : Bool) (e : ErrorCode) : Scope .send b e = .blocked := rfl

theorem frameError_high (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : MaxWindow < id) : FrameError c d id m = some (Scope d true .protocolError) := by
  unfold FrameError
  simp only [Id.run]
  have h' : (id > MaxWindow) = True := eq_true h
  simp only [h', ↓reduceIte]
  rfl

/-- RFC 9113 section 5.1.1: a frame FrameError lets through names a stream
    identifier of at most 2^31-1. -/
theorem frameError_none_bound (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : FrameError c d id m = none) : id ≤ MaxWindow := by
  by_cases hb : MaxWindow < id
  · rw [frameError_high c d id m hb] at h; cases h
  · omega

theorem frameError_zero_res (c : Connection) (d : Direction) (m : Message) :
    Res (fun o => ∀ e, o ≠ some (.stream e)) (FrameError c d 0 m) := by
  cases m <;> simp only [FrameError, Id.run, beq_self_eq_true, ↓reduceIte] <;> fe_cases
  all_goals intro e h
  all_goals first
    | (have h' : (none : Option Fault) = some _ := h; cases h')
    | (have h' := Option.some.inj h
       first | exact scope_not_stream _ _ _ h' | cases h')

/-- RFC 9113 sections 5.1.1 and 5.4.2: a stream error is only ever reported
    on a real stream identifier, 1 to 2^31-1. -/
theorem frameError_stream_id (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (e : ErrorCode) (h : FrameError c d id m = some (.stream e)) : 0 < id ∧ id ≤ MaxWindow := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos id with rfl | hpos
    · exact absurd h (frameError_zero_res c d m e)
    · exact hpos
  · by_cases hb : MaxWindow < id
    · rw [frameError_high c d id m hb] at h
      exact absurd (Option.some.inj h) (scope_not_stream _ _ _)
    · omega

/-- Messages that are on a stream. -/
def StreamKind : Message → Prop
  | .headers _ | .interim _ | .data _ _ _ | .priority _ | .reset _ | .pushPromise _ => True
  | _ => False

macro "fe_pos" : tactic =>
  `(tactic| (simp only [FrameError, Id.run]
             fe_cases
             all_goals intro h
             all_goals first
               | (have h' : (some _ : Option Fault) = none := h; cases h')
               | (simp_all; omega)))

theorem frameError_pos_res (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hm : StreamKind m) : Res (fun o => o = none → 0 < id) (FrameError c d id m) := by
  cases m with
  | headers e => fe_pos
  | interim s => fe_pos
  | data b p l => fe_pos
  | priority dep => fe_pos
  | reset e => fe_pos
  | pushPromise p => fe_pos
  | _ => exact hm.elim

/-- RFC 9113 sections 6.1 to 6.4 and 6.6: a stream frame FrameError lets
    through is not on stream 0. -/
theorem frameError_none_pos (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hm : StreamKind m) (h : FrameError c d id m = none) : 0 < id :=
  frameError_pos_res c d id m hm h

/-- Messages a local call can put on the wire. -/
def SendKind : Message → Prop
  | .headers _ | .interim _ | .data _ _ _ | .priority _ | .reset _ | .pushPromise _
  | .windowUpdate _ | .ping _ => True
  | _ => False

macro "fe_kind" : tactic =>
  `(tactic| (simp only [FrameError, Id.run]
             fe_cases
             all_goals intro h
             all_goals first
               | (have h' : (some _ : Option Fault) = none := h; cases h')
               | (exfalso; simp_all [Transition, Forbidden])))

theorem frameError_kind_res (c : Connection) (id : Nat) (m : Message) (hm : ¬ SendKind m) :
    Res (fun o => o ≠ none) (FrameError c .send id m) := by
  cases m with
  | goaway l e => fe_kind
  | pingAck x => fe_kind
  | settings es => fe_kind
  | settingsAck => fe_kind
  | unknown t => fe_kind
  | headersFrame e dep f => fe_kind
  | pushPromiseFrame p f => fe_kind
  | continuation f => fe_kind
  | _ => exact absurd trivial hm

/-- The kernel sends only stream frames, WINDOW_UPDATE and PING on request;
    SETTINGS, their acknowledgment, PING replies and GOAWAY are its own. -/
theorem frameError_send_kind (c : Connection) (id : Nat) (m : Message)
    (h : FrameError c .send id m = none) : SendKind m := by
  by_contra hm
  exact frameError_kind_res c id m hm h

theorem frameError_data_res (c : Connection) (id b p : Nat) (l : Bool) :
    Res (fun o => o = none → b + p ≤ c.peerSettings.maxFrameSize)
      (FrameError c .send id (.data b p l)) := by
  simp only [FrameError, Id.run]
  fe_cases
  all_goals intro h
  all_goals first
    | (have h' : (some _ : Option Fault) = none := h; cases h')
    | simp_all

/-- RFC 9113 section 4.2: DATA the kernel sends fits the peer's
    SETTINGS_MAX_FRAME_SIZE, padding included. -/
theorem frameError_send_data (c : Connection) (id b p : Nat) (l : Bool)
    (h : FrameError c .send id (.data b p l) = none) : b + p ≤ c.peerSettings.maxFrameSize :=
  frameError_data_res c id b p l h

theorem windowError_none (w : Int) (n : Nat) (h : WindowError w n = none) :
    0 < n ∧ n ≤ MaxWindow := by
  unfold WindowError at h
  split at h
  · cases h
  · rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
    omega

theorem wu_ok (s st : Http2Spec.State) (n : Nat)
    (acc : Transition s .send (.windowUpdate n) = .accept st)
    (hn : ¬ (RfcState s != .closed && (n == 0 || decide (n > MaxWindow))) = true) :
    0 < n ∧ n ≤ MaxWindow := by
  by_cases hc : RfcState s = .closed
  · exfalso
    simp [Transition, hc] at acc
  · simp [hc] at hn
    omega

theorem frameError_wu_res (c : Connection) (id n : Nat) :
    Res (fun o => o = none → 0 < n ∧ n ≤ MaxWindow)
      (FrameError c .send id (.windowUpdate n)) := by
  simp only [FrameError, Id.run]
  fe_cases
  all_goals intro h
  all_goals first
    | (have h' : (some _ : Option Fault) = none := h; cases h')
    | (apply windowError_none; assumption)
    | (apply wu_ok <;> assumption)

/-- RFC 9113 section 6.9: a WINDOW_UPDATE the kernel sends carries an
    increment of 1 to 2^31-1. -/
theorem frameError_send_wu (c : Connection) (id n : Nat)
    (h : FrameError c .send id (.windowUpdate n) = none) : 0 < n ∧ n ≤ MaxWindow :=
  frameError_wu_res c id n h

theorem frameError_push_res (c : Connection) (d : Direction) (id p : Nat) :
    Res (fun o => o = none → 0 < p ∧ p ≤ MaxWindow) (FrameError c d id (.pushPromise p)) := by
  simp only [FrameError, Id.run]
  fe_cases
  all_goals intro h
  all_goals first
    | (have h' : (some _ : Option Fault) = none := h; cases h')
    | (apply (fresh_bounds c d p ?_).1; simp_all)

/-- RFC 9113 sections 5.1.1 and 6.6: a promised stream identifier FrameError
    lets through is 1 to 2^31-1. -/
theorem frameError_push (c : Connection) (d : Direction) (id p : Nat)
    (h : FrameError c d id (.pushPromise p) = none) : 0 < p ∧ p ≤ MaxWindow :=
  frameError_push_res c d id p h

/-! ## What the kernel keeps and what it queues

`Inv` is the part of the connection the send rules depend on. `Reply` is
what the kernel may queue on its own account. Each function of the
transition is shown to keep `Inv` and the role, and to queue only frames of
the kind stated (`Good`). -/

/-- RFC 9113 sections 4.2, 5.1.1 and 6.5.2: the peer's SETTINGS_MAX_FRAME_SIZE
    is within 2^14 to 2^24-1; both high-water marks are at most 2^31-1; no
    stream record sits on identifier 0 or above 2^31-1; and no SETTINGS of
    ours waits unsent in the kernel (the interface sends them itself). -/
structure Inv (c : Connection) : Prop where
  peerLow : Http2.minMaxFrameSize ≤ c.peerSettings.maxFrameSize
  peerHigh : c.peerSettings.maxFrameSize ≤ MaxFrame
  localHigh : c.localHigh ≤ MaxWindow
  remoteHigh : c.remoteHigh ≤ MaxWindow
  ids : ∀ id, (id = 0 ∨ MaxWindow < id) → c.streams id = ({} : Stream)
  waiting : c.waiting = none

theorem Inv.same {c c' : Connection} (hc : Inv c) (h1 : c'.peerSettings = c.peerSettings)
    (h2 : c'.localHigh = c.localHigh) (h3 : c'.remoteHigh = c.remoteHigh)
    (h4 : c'.streams = c.streams) (h5 : c'.waiting = c.waiting) : Inv c' :=
  ⟨h1 ▸ hc.peerLow, h1 ▸ hc.peerHigh, h2 ▸ hc.localHigh, h3 ▸ hc.remoteHigh,
    h4 ▸ hc.ids, h5 ▸ hc.waiting⟩

theorem Inv.put {c : Connection} (hc : Inv c) (id : Nat) (s : Stream)
    (hid : 0 < id ∧ id ≤ MaxWindow) : Inv (Put c id s) := by
  refine ⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩
  intro j hj
  have : j ≠ id := by rcases hj with rfl | hj <;> omega
  simp only [Put, Records.get_put, this, ↓reduceIte]
  exact hc.ids j hj

theorem Inv.establish {c : Connection} (hc : Inv c) (id : Nat) (s : Stream)
    (hid : 0 < id ∧ id ≤ MaxWindow) : Inv (Establish c id s) := by
  have hp := hc.put id s hid
  unfold Establish
  split
  · exact ⟨hp.peerLow, hp.peerHigh, Nat.max_le.mpr ⟨hc.localHigh, hid.2⟩, hp.remoteHigh,
      hp.ids, hp.waiting⟩
  · exact ⟨hp.peerLow, hp.peerHigh, hp.localHigh, Nat.max_le.mpr ⟨hc.remoteHigh, hid.2⟩,
      hp.ids, hp.waiting⟩

@[simp] theorem establish_role (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).role = c.role := by
  unfold Establish; split <;> rfl

theorem Inv.debit {c : Connection} (hc : Inv c) (d : Direction) (m : Message) :
    Inv (DebitConnection c d m) := by
  unfold DebitConnection
  split
  · split <;> exact hc.same rfl rfl rfl rfl rfl
  · exact hc

@[simp] theorem debit_role (c : Connection) (d : Direction) (m : Message) :
    (DebitConnection c d m).role = c.role := by
  unfold DebitConnection; split <;> (try split) <;> rfl

theorem Inv.discard {c : Connection} (hc : Inv c) (m : Message) : Inv (DiscardData c m) := by
  unfold DiscardData
  split
  · exact hc.same rfl rfl rfl rfl rfl
  · exact hc

@[simp] theorem discard_role (c : Connection) (m : Message) :
    (DiscardData c m).role = c.role := by
  unfold DiscardData; split <;> rfl

/-- A stream identifier that names no stream looks up as never used or as
    implicitly closed, with every other field at its default. -/
theorem lookup_invalid {c : Connection} (hc : Inv c) (id : Nat) (h : id = 0 ∨ MaxWindow < id) :
    Lookup c id = ({} : Stream) ∨ Lookup c id = ({ state := .closed } : Stream) := by
  unfold Lookup
  simp only [hc.ids id h]
  repeat' split
  all_goals first | exact Or.inr rfl | exact Or.inl rfl

theorem valid_of_record {c : Connection} (hc : Inv c) (id : Nat)
    (h : c.streams id ≠ ({} : Stream)) : 0 < id ∧ id ≤ MaxWindow := by
  by_contra hn
  exact h (hc.ids id (by omega))

theorem lastProcessed_le (c : Connection) : LastProcessed c ≤ c.remoteHigh := by
  unfold LastProcessed
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

/-- RFC 9113 sections 5.4, 6.4, 6.5.3 and 6.8: what the kernel queues on its
    own account: the transport close, GOAWAY, RST_STREAM, a SETTINGS
    acknowledgment, and the field sections a local call asked for. Stream
    identifiers are 1 to 2^31-1 and error codes are defined ones. -/
def Reply : Wire → Prop
  | .closeTransport => True
  | .goaway last e => last ≤ MaxWindow ∧ e.valid = true
  | .frame id m =>
    match m with
    | .reset e => 0 < id ∧ id ≤ MaxWindow ∧ e.valid = true
    | .settingsAck => id = 0
    | .headers _ | .interim _ => 0 < id ∧ id ≤ MaxWindow
    | .pushPromise p => 0 < id ∧ id ≤ MaxWindow ∧ 0 < p ∧ p ≤ MaxWindow
    | _ => False

/-- What each function of the transition keeps. -/
def Good (P : Wire → Prop) (c : Connection) (r : Output × Connection) : Prop :=
  Inv r.2 ∧ r.2.role = c.role ∧ ∀ w ∈ r.1.wire, P w

theorem Good.mono {P Q : Wire → Prop} {c : Connection} {r : Output × Connection}
    (g : Good P c r) (h : ∀ w, P w → Q w) : Good Q c r :=
  ⟨g.1, g.2.1, fun w hw => h w (g.2.2 w hw)⟩

theorem Good.from {P : Wire → Prop} {c c₀ : Connection} {r : Output × Connection}
    (g : Good P c r) (h : c.role = c₀.role) : Good P c₀ r :=
  ⟨g.1, g.2.1.trans h, g.2.2⟩

theorem good_quiet {P : Wire → Prop} {c c' : Connection} (o : Output) (hc : Inv c')
    (hr : c'.role = c.role) (ho : o.wire = []) : Good P c (o, c') :=
  ⟨hc, hr, by simp [ho]⟩

theorem good_ite {P : Wire → Prop} {c : Connection} {p : Prop} {_ : Decidable p}
    {x y : Output × Connection} (hx : p → Good P c x) (hy : ¬ p → Good P c y) :
    Good P c (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem good_mk {P : Wire → Prop} {c : Connection} (o : Output) (c' : Connection) (hc : Inv c')
    (hr : c'.role = c.role) (ho : ∀ w ∈ o.wire, P w) :
    Good P c (pure (o, c') : Id (Output × Connection)) := ⟨hc, hr, ho⟩

theorem good_fail (c : Connection) (e : ErrorCode) (hc : Inv c) (he : e.valid = true) :
    Good Reply c (Fail c e) := by
  refine ⟨hc.same rfl rfl rfl rfl rfl, rfl, ?_⟩
  intro w hw
  simp only [Fail, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨Nat.le_trans (lastProcessed_le c) hc.remoteHigh, he⟩
  · trivial

theorem reset_inv (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) (hc : Inv c)
    (hid : 0 < id ∧ id ≤ MaxWindow) : Inv (Reset c id e send).2 ∧ (Reset c id e send).2.role = c.role := by
  simp only [Reset]
  refine ⟨Inv.establish ?_ id _ hid, by simp⟩
  exact hc.same rfl rfl rfl rfl rfl

theorem good_reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) (hc : Inv c)
    (hid : 0 < id ∧ id ≤ MaxWindow) (he : e.valid = true) : Good Reply c (Reset c id e send) := by
  refine ⟨(reset_inv c id e send hc hid).1, (reset_inv c id e send hc hid).2, ?_⟩
  intro w hw
  simp only [Reset] at hw
  split at hw
  · simp only [List.mem_singleton] at hw; subst hw; exact ⟨hid.1, hid.2, he⟩
  · cases hw

theorem not_unprocessed {c : Connection} (hc : Inv c) (l id : Nat) (h : id = 0 ∨ MaxWindow < id) :
    Unprocessed c l id = false := by
  unfold Unprocessed
  rcases lookup_invalid hc id h with h' | h' <;> simp [h', RfcState]

theorem not_abandoned {c : Connection} (hc : Inv c) (l id : Nat) (h : id = 0 ∨ MaxWindow < id) :
    Abandoned c l id = false := by
  unfold Abandoned
  rcases lookup_invalid hc id h with h' | h' <;> simp [h', RfcState]

theorem good_receiveGoaway (c : Connection) (l : Nat) (e : ErrorCode) (hc : Inv c) :
    Good Reply c (ReceiveGoaway c l e) := by
  refine ⟨⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩, rfl,
    by simp [ReceiveGoaway]⟩
  intro id hid
  simp only [receiveGoaway_stream, not_unprocessed hc _ id hid, Bool.false_eq_true, ↓reduceIte]
  exact hc.ids id hid

theorem applySetting_inv (c c' : Connection) (x : Http2Spec.Setting) (hc : Inv c)
    (h : ApplySetting c x = .ok c') : Inv c' ∧ c'.role = c.role := by
  cases x <;> simp only [ApplySetting] at h <;> (try split at h) <;> (try cases h)
  all_goals first
    | exact ⟨hc, rfl⟩
    | (rename_i hv
       simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
       exact ⟨⟨hv.1, hv.2, hc.localHigh, hc.remoteHigh, hc.ids, hc.waiting⟩, rfl⟩)
    | (refine ⟨⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩, rfl⟩
       intro id hid
       simp [SettingsWindow, hc.ids id hid, SendMaintained])

theorem applySetting_err (c : Connection) (x : Http2Spec.Setting) (e : ErrorCode)
    (h : ApplySetting c x = .error e) : e.valid = true := by
  cases x <;> simp only [ApplySetting] at h <;> (try split at h) <;> cases h <;> rfl

theorem applySettings_inv (c c' : Connection) (xs : List Http2Spec.Setting) (hc : Inv c)
    (h : ApplySettings c xs = .ok c') : Inv c' ∧ c'.role = c.role := by
  induction xs generalizing c with
  | nil => injection h with h; subst h; exact ⟨hc, rfl⟩
  | cons x xs ih =>
    unfold ApplySettings at h
    split at h
    · rename_i c₁ h₁
      have g := applySetting_inv c c₁ x hc h₁
      have g' := ih c₁ g.1 h
      exact ⟨g'.1, g'.2.trans g.2⟩
    · cases h

theorem applySettings_err (c : Connection) (xs : List Http2Spec.Setting) (e : ErrorCode)
    (h : ApplySettings c xs = .error e) : e.valid = true := by
  induction xs generalizing c with
  | nil => cases h
  | cons x xs ih =>
    unfold ApplySettings at h
    split at h
    · rename_i c₁ h₁
      exact ih c₁ h
    · rename_i e' h₁
      injection h with h; subst h
      exact applySetting_err c x _ h₁

theorem good_receiveSettings (c : Connection) (xs : List Http2Spec.Setting) (hc : Inv c) :
    Good Reply c (ReceiveSettings c xs) := by
  unfold ReceiveSettings
  split
  · rename_i c' h
    refine ⟨(applySettings_inv c c' xs hc h).1, (applySettings_inv c c' xs hc h).2, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw; trivial
  · rename_i e h
    exact good_fail c e hc (applySettings_err c xs e h)

theorem localWindow_inv {c : Connection} (hc : Inv c) (d : Int) : Inv (LocalWindow c d) := by
  refine ⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩
  intro id hid
  simp [LocalWindow, hc.ids id hid, ReceiveMaintained]

theorem good_receiveAck (c : Connection) (hc : Inv c) : Good Reply c (ReceiveAck c) := by
  unfold ReceiveAck
  split
  · exact ⟨hc, rfl, by simp⟩
  · simp only [hc.waiting]
    refine ⟨localWindow_inv ?_ _, rfl, by simp⟩
    exact hc.same rfl rfl rfl rfl hc.waiting.symm

/-- What AcceptFrame queues: a reply of the kernel's own, the answer to a
    received PING, or the frame a local call asked for. -/
def Accepted (d : Direction) (id : Nat) (m : Message) (w : Wire) : Prop :=
  Reply w ∨ (d = .receive ∧ ∃ x, m = .ping x ∧ w = .frame 0 (.pingAck x)) ∨
    (d = .send ∧ w = .frame id m)

macro "good_split" : tactic => `(tactic| repeat' (apply good_ite <;> intro _))

set_option maxHeartbeats 1000000 in
theorem good_acceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : Inv c) (hid : id ≤ MaxWindow)
    (hp : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow) :
    Good (Accepted d id m) c (AcceptFrame c d id m) := by
  have out : ∀ w ∈ (if d == .send then [Wire.frame id m] else []), Accepted d id m w := by
    intro w hw
    split at hw
    · rename_i hd
      simp only [List.mem_singleton] at hw; subst hw
      exact Or.inr (Or.inr ⟨by simpa using hd, rfl⟩)
    · cases hw
  unfold AcceptFrame
  simp only [Id.run]
  apply good_ite <;> intro h0
  · cases m <;> dsimp only <;> good_split
    all_goals first
      | exact (good_receiveGoaway c _ _ hc).mono (fun w h => Or.inl h)
      | exact (good_receiveSettings c _ hc).mono (fun w h => Or.inl h)
      | exact (good_receiveAck c hc).mono (fun w h => Or.inl h)
      | exact good_mk _ _ hc rfl out
      | (refine good_mk _ _ hc rfl ?_
         intro w hw
         simp only [List.mem_singleton] at hw; subst hw
         exact Or.inr (Or.inl ⟨by simpa using ‹(d == Direction.receive) = true›, _, rfl, rfl⟩))
      | (refine good_mk _ _ hc rfl ?_
         intro w hw
         cases hw)
      | exact good_mk _ _ (hc.same rfl rfl rfl rfl rfl) rfl out
      | (refine good_mk _ _ ?_ ?_ out
         · split <;> exact hc.same rfl rfl rfl rfl rfl
         · split <;> rfl)
      | (refine good_mk _ _ ⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩
           rfl ?_
         · intro j hj
           simp [hc.ids j hj]
         · intro w hw
           cases hw)
  · have pos : 0 < id := by
      rcases Nat.eq_zero_or_pos id with h | h
      · exact absurd (by simp [h]) h0
      · exact h
    cases m <;> dsimp only <;> good_split
    all_goals first
      | exact good_mk _ _ hc rfl out
      | exact good_mk _ _ (hc.put id _ ⟨pos, hid⟩) rfl out
      | exact good_mk _ _ (reset_inv c id _ _ hc ⟨pos, hid⟩).1 (reset_inv c id _ _ hc ⟨pos, hid⟩).2 out
      | (refine good_mk _ _ (Inv.establish hc _ _ (hp _ rfl)) ?_ out
         simp)
      | (refine good_mk _ _ ((hc.debit d _).discard _) ?_ out
         simp)
      | (refine good_mk _ _ (Inv.establish (hc.debit d _) id _ ⟨pos, hid⟩) ?_ out
         simp)

@[simp] theorem put_role (c : Connection) (id : Nat) (s : Stream) : (Put c id s).role = c.role := rfl

/-- What HandleFrame queues: as `Accepted`, and a frame a local call asked
    for passed FrameError. -/
def Handled (c : Connection) (d : Direction) (id : Nat) (m : Message) (w : Wire) : Prop :=
  Reply w ∨ (d = .receive ∧ ∃ x, m = .ping x ∧ w = .frame 0 (.pingAck x)) ∨
    (d = .send ∧ w = .frame id m ∧ FrameError c .send id m = none)

theorem accepted_receive_reply {id : Nat} {m : Message} {w : Wire} (hm : ∀ x, m ≠ .ping x)
    (h : Accepted .receive id m w) : Reply w := by
  rcases h with h | ⟨-, x, hx, -⟩ | ⟨hd, -⟩
  · exact h
  · exact absurd hx (hm x)
  · cases hd

theorem handled_receive_reply {c : Connection} {id : Nat} {m : Message} {w : Wire}
    (hm : ∀ x, m ≠ .ping x) (h : Handled c .receive id m w) : Reply w := by
  rcases h with h | ⟨-, x, hx, -⟩ | ⟨hd, -⟩
  · exact h
  · exact absurd hx (hm x)
  · cases hd

theorem streamCode_valid (ch : Choice) (e : ErrorCode) (he : e.valid = true) :
    (StreamCode ch e).valid = true := by
  unfold StreamCode
  split
  · rfl
  · exact he

theorem good_closed (ch : Choice) (c : Connection) (id : Nat) (m : Message) (hc : Inv c)
    (hid : 0 < id ∧ id ≤ MaxWindow) (hp : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow) :
    Good (Accepted .receive id m) c (Closed ch c id m) := by
  unfold Closed
  generalize (if ClosedPermitted c id m ch.closed = true then ch.closed else ClosedDefault c id m) = p
  cases p
  · exact good_acceptFrame c .receive id m hc hid.2 hp
  · refine ⟨Inv.put ((hc.debit _ _).discard _) id _ hid, by simp, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw
    exact Or.inl ⟨hid.1, hid.2, rfl⟩
  · exact (good_fail c _ hc rfl).mono (fun w h => Or.inl h)
  · exact (good_fail c _ hc rfl).mono (fun w h => Or.inl h)

theorem good_handleFrame (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : Inv c) : Good (Handled c d id m) c (HandleFrame ch c d id m) := by
  unfold HandleFrame
  apply good_ite <;> intro _
  · exact (good_fail c _ hc rfl).mono (fun w h => Or.inl h)
  apply good_ite <;> intro _
  · exact good_quiet _ ((hc.debit d m).discard m) (by simp) rfl
  generalize hfe : FrameError c d id m = fe
  cases fe with
  | none =>
    have hb := frameError_none_bound c d id m hfe
    have hpp : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow := by
      intro p hm; subst hm; exact frameError_push c d id p hfe
    apply good_ite <;> intro hcl
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcl
      obtain ⟨⟨⟨hd, hne⟩, -⟩, -⟩ := hcl
      subst hd
      refine (good_closed ch c id m hc ⟨Nat.pos_of_ne_zero hne, hb⟩ hpp).mono ?_
      intro w h
      rcases h with h | h | ⟨hd, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · cases hd
    · refine (good_acceptFrame c d id m hc hb hpp).mono ?_
      intro w h
      rcases h with h | h | ⟨hd, hw⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · subst hd
        exact Or.inr (Or.inr ⟨rfl, hw, hfe⟩)
  | some f =>
    have hok := frameError_ok c d id m f hfe
    cases f with
    | blocked => exact good_quiet _ hc rfl rfl
    | connection e => exact (good_fail c e hc hok).mono (fun w h => Or.inl h)
    | stream e =>
      have hsid := frameError_stream_id c d id m e hfe
      dsimp only
      split
      · exact (good_fail c _ hc hok).mono (fun w h => Or.inl h)
      · apply good_ite <;> intro _
        · exact (good_fail c _ hc (streamCode_valid ch e hok)).mono (fun w h => Or.inl h)
        · have g := good_reset (DiscardData (DebitConnection c d m) m) id (StreamCode ch e) true
            ((hc.debit d m).discard m) hsid (streamCode_valid ch e hok)
          exact ⟨g.1, g.2.1.trans (by simp), fun w hw => Or.inl (g.2.2 w hw)⟩

theorem lookup_live_valid {c : Connection} (hc : Inv c) (id : Nat)
    (h1 : (Lookup c id).state ≠ .idle) (h2 : RfcState (Lookup c id).state ≠ .closed) :
    0 < id ∧ id ≤ MaxWindow := by
  by_contra hn
  rcases lookup_invalid hc id (by omega) with h | h
  · exact h1 (by rw [h])
  · exact h2 (by rw [h]; rfl)

theorem good_protocolFault (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (hc : Inv c)
    (hid : 0 < id ∧ id ≤ MaxWindow) : Good Reply c (ProtocolFault ch c id e) := by
  unfold ProtocolFault
  dsimp only
  apply good_ite <;> intro _
  · exact (good_closed ch c id (.headers e) hc hid (fun p h => nomatch h)).mono
      (fun w h => accepted_receive_reply (m := .headers e) (fun x h => nomatch h) h)
  apply good_ite <;> intro _
  · exact good_fail c _ hc rfl
  apply good_ite <;> intro _
  · have g := good_reset (Establish c id
      { Lookup c id with
        state := Finish .opened .receive e
        sendWindow := c.peerSettings.initialWindowSize
        recvWindow := c.localSettings.initialWindowSize
        requested := true }) id .protocolError true (hc.establish id _ hid) hid rfl
    exact ⟨g.1, g.2.1.trans (by simp), g.2.2⟩
  · have g := good_reset c id .protocolError true hc hid rfl
    exact ⟨g.1, g.2.1, g.2.2⟩

theorem good_malformedHeaders (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (hc : Inv c) :
    Good Reply c (MalformedHeaders ch c id e) := by
  unfold MalformedHeaders
  apply good_ite <;> intro _
  · exact good_quiet _ hc rfl rfl
  split
  · exact (good_handleFrame ch c .receive id (.headers e) hc).mono
      (fun w h => handled_receive_reply (m := .headers e) (fun x h => nomatch h) h)
  · rename_i hfe
    exact good_protocolFault ch c id e hc
      ⟨frameError_none_pos c .receive id (.headers e) trivial hfe,
       frameError_none_bound c .receive id (.headers e) hfe⟩

theorem good_malformedPromise (ch : Choice) (c : Connection) (id p : Nat) (hc : Inv c) :
    Good Reply c (MalformedPromise ch c id p) := by
  unfold MalformedPromise
  have g := (good_handleFrame ch c .receive id (.pushPromise p) hc).mono
    (fun w h => handled_receive_reply (m := .pushPromise p) (fun x h => nomatch h) h)
  dsimp only
  apply good_ite <;> intro hcond
  · have hpv : 0 < p ∧ p ≤ MaxWindow := by
      apply valid_of_record g.1 p
      intro h
      simp [h] at hcond
    apply good_ite <;> intro _
    · have g' := good_fail (HandleFrame ch c .receive id (.pushPromise p)).2 .protocolError g.1 rfl
      exact ⟨g'.1, g'.2.1.trans g.2.1, g'.2.2⟩
    · have g' := good_reset (HandleFrame ch c .receive id (.pushPromise p)).2 p .protocolError true
        g.1 hpv rfl
      refine ⟨g'.1, g'.2.1.trans g.2.1, ?_⟩
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with hw | hw
      · exact g.2.2 w hw
      · exact g'.2.2 w hw
  · exact g

theorem good_informational (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (st : Nat)
    (hc : Inv c) : Good Reply c (Informational ch c id e st) := by
  unfold Informational
  dsimp only
  apply good_ite <;> intro _
  · exact good_quiet _ hc rfl rfl
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id e hc
  split
  · exact (good_handleFrame ch c .receive id (.headers false) hc).mono
      (fun w h => handled_receive_reply (m := .headers false) (fun x h => nomatch h) h)
  · rename_i hfe
    have hid : 0 < id ∧ id ≤ MaxWindow :=
      ⟨frameError_none_pos c .receive id (.headers false) trivial hfe,
       frameError_none_bound c .receive id (.headers false) hfe⟩
    apply good_ite <;> intro _
    · exact (good_closed ch c id (.headers false) hc hid (fun p h => nomatch h)).mono
        (fun w h => accepted_receive_reply (m := .headers false) (fun x h => nomatch h) h)
    · exact good_quiet _ (hc.put id _ hid) rfl rfl

theorem good_sized (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (n : Nat) (hc : Inv c) :
    Good Reply c (Sized ch c id e n) := by
  unfold Sized
  dsimp only
  have g := (good_handleFrame ch c .receive id (.headers e) hc).mono
    (fun w h => handled_receive_reply (m := .headers e) (fun x h => nomatch h) h)
  apply good_ite <;> intro _
  · exact g
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id e hc
  apply good_ite <;> intro hcond
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    exact ⟨g.1.put id _ (lookup_live_valid g.1 id hcond.1.2 hcond.2), g.2.1, g.2.2⟩
  · exact g

/-! ## Typed receive validation -/

/-- The former direct input path could answer an empty PING with an empty
    PING acknowledgment, which RFC 9113 section 6.7 forbids. -/
def pingState : State := { engine := { role := .server, prefaceReceived := true } }

theorem former_ping_reply :
    (receive {} pingState (.ping false []) none).1.wire = [.frame 0 (.pingAck 0)] := by
  decide +kernel

theorem former_ping_not_decodable :
    Http2.decodeFrame (Http2.Frame.ping true []).header (Http2.Frame.ping true []).payload = none := by
  decide +kernel

theorem empty_ping_rejected :
    (receiveChecked {} pingState (.ping false []) none).2.failure = some .frameSizeError := by
  decide +kernel

theorem empty_settings_ack_rejected :
    (receiveChecked {} pingState (.settings true [⟨1, 0⟩]) none).2.failure =
      some .frameSizeError := by
  decide +kernel

theorem noncanonical_stream_rejected :
    (receiveChecked {} pingState (.priority (MaxWindow + 1) ⟨false, 0, 0⟩) none).2.failure =
      some .protocolError := by
  decide +kernel

/-- A typed frame the protocol codec can decode, within the configured
    receive limit, retains every engine transition and receiver choice. -/
theorem receive_checked_accepts (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) (width : f.header.inRange = true)
    (allowed : Http2.Interface.DecodeAllowed (ReceiveLimits s.engine).maxFrameSize
      f.header f.payload (.ok f)) :
    receiveChecked ch s f decoded = receive ch s f decoded := by
  rcases allowed with ⟨length, frame⟩
  simp only [receiveChecked, width, length, frame, decide_true, Bool.true_and, ↓reduceIte]

/-- Every frame codec result accepted by an engine read remains an allowed
    codec read, with exactly the engine's actual consumed prefix and its
    HPACK result. Both complete and early rejected frames are retained. -/
theorem read_refines_protocol {σ : Type} {e : Engine σ} (ob : Obligations e)
    (cfg : Config) (s : σ) (bs : Bytes) (input : Input) (used : Nat)
    (reachable : e.Reachable cfg s) (magic : MagicRejected (e.view s) bs = false)
    (read : e.read s bs = some (input, used)) :
    used ≤ bs.length ∧ ∃ h d ctx,
      ((∃ p, used = magicLength (e.view s) + 9 + h.length ∧
          Http2.Interface.ReadAllowed (ReceiveLimits (e.view s).engine).maxFrameSize
            (bs.drop (magicLength (e.view s))) (.frame h p d (bs.drop used))) ∨
       ∃ v, used = magicLength (e.view s) + 9 ∧ d = .error v ∧
          Http2.Interface.ReadAllowed (ReceiveLimits (e.view s).engine).maxFrameSize
            (bs.drop (magicLength (e.view s))) (.early h v)) ∧
      FrameInput cfg.hpack (e.decoder s) (e.view s) h d input ctx := by
  obtain ⟨h, d, ctx, wire, frame, -⟩ := ob.read cfg s bs input used reachable magic read
  exact ⟨wire.1, h, d, ctx, wire.2, frame⟩

/-- The engine handles both codec rejection scopes. A stream frame-size
    rejection on DATA or PRIORITY keeps its stream scope; all other codec
    rejections are connection errors, as RFC 9113 section 5.4.1 permits. -/
theorem codec_rejection_has_transition (s : State) (h : Http2.FrameHeader)
    (v : Http2.Violation) : ∃ t, Step s (violationInput h v) t :=
  ⟨advance {} s (violationInput h v), {}, rfl⟩

/-- The frame codec's completeness and soundness obligations together mean
    it writes the specified encoding of every canonical frame in range. -/
theorem codec_writes_frame (codec : Http2.Interface.Codec)
    (ob : Http2.Interface.Obligations codec) (f : Frame)
    (width : f.header.inRange = true)
    (canonical : Http2.decodeFrame f.header f.payload = some f) :
    codec.write f = some (Http2.encode f) := by
  have available := ob.writeComplete f width canonical
  cases write : codec.write f with
  | none => simp [write] at available
  | some bs => simp [ob.writeSound f bs write]

theorem invalid_decoder_code_rejected :
    (baseAdvance {} pingState (.decoderError (.unknown (2 ^ 32)))).engine.failure =
      some .internalError := by
  decide +kernel

#print axioms receive_checked_accepts
#print axioms read_refines_protocol
#print axioms codec_rejection_has_transition
#print axioms codec_writes_frame

/-- Reading a network integer cannot introduce a value wider than its
    supplied octets. -/
theorem beNat_width (bs : Bytes) : Http2.beNat bs < 256 ^ bs.length := by
  simpa only [Http2.beNat, List.length_map] using
    Wire.beNat_lt (bs.map fun b => ⟨b.toBitVec⟩)

/-- Every setting the protocol parser delivers has a 16-bit identifier and
    a 32-bit value, including unknown extension settings. -/
theorem decoded_settings_widths (bs : Bytes) :
    ∀ p ∈ Http2.decodeSettings bs, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32 := by
  match bs with
  | a :: b :: c :: d :: e :: f :: rest =>
    intro p member
    simp only [Http2.decodeSettings, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨by simpa using beNat_width [a, b],
        by simpa using beNat_width [c, d, e, f]⟩
    · exact decoded_settings_widths rest p member
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    intro p member
    cases member

/-- A canonical typed SETTINGS frame carries only fields the decoder could
    have read. This fact bounds table-size notices independently of whether
    a setting is recognized or changes the currently active table size. -/
theorem canonical_settings_widths (ack : Bool) (params : List Setting)
    (canonical : Http2.decodeFrame (Http2.Frame.settings ack params).header
      (Http2.Frame.settings ack params).payload = some (.settings ack params)) :
    ∀ p ∈ params, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32 := by
  unfold Http2.decodeFrame at canonical
  split at canonical
  · have body := Option.some.inj canonical
    have fields := congrArg (fun f : Frame => match f with
      | .settings _ ps => ps
      | _ => []) body
    simp only [Http2.decodeBody, Http2.Frame.header, Http2.Frame.frameType,
      Http2.FrameType.toNat, Http2.FrameType.ofNat] at fields
    rw [← fields]
    exact decoded_settings_widths _
  · cases canonical

#print axioms decoded_settings_widths
#print axioms canonical_settings_widths

theorem zero_headers (ch : Choice) (c : Connection) (last : Bool) :
    HandleFrame ch c .receive 0 (.headers last) = Fail c .protocolError := by
  cases goaway : c.goawaySent <;>
    simp [HandleFrame, Ignored, StreamFrame, goaway, FrameError, Scope]

theorem malformed_zero (ch : Choice) (c : Connection) (last : Bool) :
    MalformedHeaders ch c 0 last = Fail c .protocolError := by
  cases goaway : c.goawaySent <;>
    simp [MalformedHeaders, Ignored, StreamFrame, goaway, FrameError, Scope, zero_headers]

theorem sized_zero (ch : Choice) (c : Connection) (last : Bool) (n : Nat) :
    Sized ch c 0 last n = Fail c .protocolError := by
  simp [Sized, zero_headers, malformed_zero, Fail]

theorem informational_zero (ch : Choice) (c : Connection) (last : Bool) (n : Nat) :
    Informational ch c 0 last n = Fail c .protocolError := by
  cases goaway : c.goawaySent <;>
    simp [Informational, Ignored, StreamFrame, goaway, FrameError, Scope,
      malformed_zero, zero_headers]

theorem semantic_zero_eq (ch : Choice) (c : Connection) (last : Bool) (f : Fields) :
    SemanticHeaders ch c 0 last f = Fail c .protocolError := by
  cases f with
  | request head connect length =>
    cases length <;>
      simp [SemanticHeaders, zero_headers, sized_zero, malformed_zero, Fail]
  | response status length =>
    cases length <;>
      simp [SemanticHeaders, zero_headers, sized_zero, malformed_zero, informational_zero, Fail]
  | trailers pseudo => simp [SemanticHeaders, zero_headers, malformed_zero]
  | _ => exact malformed_zero ch c last

theorem semantic_zero (ch : Choice) (c : Connection) (last : Bool) (f : Fields)
    (hc : Inv c) : Good Reply c (SemanticHeaders ch c 0 last f) := by
  rw [semantic_zero_eq]
  exact good_fail c .protocolError hc rfl

theorem transition_send_errors (s : Http2Spec.State) (m : Message) :
    (∀ e, Transition s .send m ≠ .streamError e) ∧
    (∀ e, Transition s .send m ≠ .connectionError e) := by
  cases s <;> cases m <;> simp [Transition, HeadersTransition, Forbidden, RfcState]

theorem frameError_send_fault (c : Connection) (id : Nat) (m : Message) :
    Res (fun o => o = none ∨ o = some .blocked) (FrameError c .send id m) := by
  cases m <;> simp only [FrameError, Id.run] <;> fe_cases
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (exfalso; simp_all; done)
    | (exfalso; exact (transition_send_errors _ _).1 _ (by assumption))
    | (exfalso; exact (transition_send_errors _ _).2 _ (by assumption))

theorem handle_send_none {c : Connection} {id : Nat} {m : Message}
    (nonempty : (HandleFrame {} c .send id m).1.wire.isEmpty = false) :
    FrameError c .send id m = none := by
  rcases frameError_send_fault c id m with h | h
  · exact h
  · simp [HandleFrame, Ignored, h] at nonempty

theorem send_headers_reply {c : Connection} {id : Nat} {last : Bool} {w : Wire}
    (h : Handled c .send id (.headers last) w) : Reply w := by
  rcases h with h | ⟨hd, -⟩ | ⟨-, rfl, fe⟩
  · exact h
  · cases hd
  · exact ⟨frameError_none_pos c .send id (.headers last) trivial fe,
      frameError_none_bound c .send id (.headers last) fe⟩

theorem send_interim_reply {c : Connection} {id status : Nat} {w : Wire}
    (h : Handled c .send id (.interim status) w) : Reply w := by
  rcases h with h | ⟨hd, -⟩ | ⟨-, rfl, fe⟩
  · exact h
  · cases hd
  · exact ⟨frameError_none_pos c .send id (.interim status) trivial fe,
      frameError_none_bound c .send id (.interim status) fe⟩

theorem good_put {P : Wire → Prop} {c c' : Connection} {o : Output}
    (good : Good P c (o, c')) (id : Nat) (stream : Stream)
    (valid : 0 < id ∧ id ≤ MaxWindow) : Good P c (o, Put c' id stream) :=
  ⟨good.1.put id stream valid, good.2.1, good.2.2⟩

theorem good_received_headers (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (hc : Inv c) : Good Reply c (HandleFrame ch c .receive id (.headers last)) :=
  (good_handleFrame ch c .receive id (.headers last) hc).mono
    (fun _ h => handled_receive_reply (m := .headers last) (fun _ h => nomatch h) h)

theorem good_semanticHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (f : Fields) (hc : Inv c) (valid : 0 < id ∧ id ≤ MaxWindow) :
    Good Reply c (SemanticHeaders ch c id last f) := by
  unfold SemanticHeaders
  dsimp only
  split
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    · rename_i length _
      have g : Good Reply c (match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
        cases length
        · exact good_received_headers ch c id last hc
        · exact good_sized ch c id last _ hc
      apply good_ite <;> intro _
      · exact g
      · exact good_put g id _ valid
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    apply good_ite <;> intro _
    · exact good_informational ch c id last _ hc
    rename_i length _ _
    have g : ∀ b : Bool, Good Reply c (if b then HandleFrame ch c .receive id (.headers last)
        else match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
      intro b
      apply good_ite <;> intro _
      · exact good_received_headers ch c id last hc
      · cases length
        · exact good_received_headers ch c id last hc
        · exact good_sized ch c id last _ hc
    apply good_ite <;> intro _
    · exact g _
    · exact good_put (g _) id _ valid
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    · exact good_received_headers ch c id last hc
  · exact good_malformedHeaders ch c id last hc

theorem good_semanticHeaders_bounded (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (f : Fields) (hc : Inv c) (bound : id ≤ MaxWindow) :
    Good Reply c (SemanticHeaders ch c id last f) := by
  rcases Nat.eq_zero_or_pos id with rfl | positive
  · exact semantic_zero ch c last f hc
  · exact good_semanticHeaders ch c id last f hc ⟨positive, bound⟩

theorem good_sendHeaders (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (hc : Inv c) (valid : 0 < id ∧ id ≤ MaxWindow) :
    Good Reply c (SendHeaders c id last f) := by
  have send : ∀ (length : Option Nat) (empty tunnel : Bool),
      Good Reply c (if (last && !empty && !tunnel && length.any (· != 0)) = true then
        (({} : Output), c) else
        if (HandleFrame {} c .send id (.headers last)).1.wire.isEmpty = true then
          HandleFrame {} c .send id (.headers last)
        else ((HandleFrame {} c .send id (.headers last)).1,
          Put (HandleFrame {} c .send id (.headers last)).2 id
            { Lookup (HandleFrame {} c .send id (.headers last)).2 id with
              sendDeclared := if empty || tunnel then none else length.map capLength
              sendNoContent := empty
              tunnel := tunnel })) := by
    intro length empty tunnel
    have g := (good_handleFrame {} c .send id (.headers last) hc).mono
      (fun _ h => send_headers_reply h)
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    apply good_ite <;> intro _
    · exact g
    · exact good_put g id _ valid
  unfold SendHeaders
  dsimp only
  split
  · apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · rename_i length _
      have g := send length false false
      apply good_ite <;> intro _
      · exact g
      · exact good_put g id _ valid
  · apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact good_quiet _ hc rfl rfl
      · exact (good_handleFrame {} c .send id (.interim _) hc).mono
          (fun _ h => send_interim_reply h)
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · exact send _ _ _
  · apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · exact (good_handleFrame {} c .send id (.headers last) hc).mono
        (fun _ h => send_headers_reply h)
  · exact good_quiet _ hc rfl rfl

theorem handle_send_invalid (c : Connection) (id : Nat) (m : Message)
    (kind : StreamKind m) (invalid : id = 0 ∨ MaxWindow < id) :
    HandleFrame {} c .send id m = ({}, c) := by
  rcases frameError_send_fault c id m with frame | blocked
  · have positive := frameError_none_pos c .send id m kind frame
    have bound := frameError_none_bound c .send id m frame
    rcases invalid with zero | high <;> omega
  · simp [HandleFrame, Ignored, blocked]

theorem send_headers_invalid (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (invalid : id = 0 ∨ MaxWindow < id) : SendHeaders c id last f = ({}, c) := by
  have headers := handle_send_invalid c id (.headers last) trivial invalid
  have interim : ∀ n, HandleFrame {} c .send id (.interim n) = ({}, c) :=
    fun n => handle_send_invalid c id (.interim n) trivial invalid
  cases f <;> simp [SendHeaders, headers, interim]

theorem good_sendHeaders_all (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (hc : Inv c) : Good Reply c (SendHeaders c id last f) := by
  by_cases valid : 0 < id ∧ id ≤ MaxWindow
  · exact good_sendHeaders c id last f hc valid
  · rw [send_headers_invalid c id last f (by omega)]
    exact good_quiet _ hc rfl rfl

def PromisesBound (out : Output) : Prop :=
  ∀ p id, out.events.contains (.promised p id) = true → 0 < p ∧ p ≤ MaxWindow

theorem promises_fail (c : Connection) (e : ErrorCode) : PromisesBound (Fail c e).1 := by
  intro p id member
  simp [Fail] at member

theorem promises_reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) :
    PromisesBound (Reset c id e send).1 := by
  intro p parent member
  simp only [Reset] at member
  split at member <;> simp at member

theorem promises_ite {p : Prop} [Decidable p] {a b : Output × Connection}
    (ha : p → PromisesBound a.1) (hb : ¬p → PromisesBound b.1) :
    PromisesBound (if p then a else b).1 := by
  by_cases h : p
  · simpa [h] using ha h
  · simpa [h] using hb h

theorem promises_receiveGoaway (c : Connection) (last : Nat) (e : ErrorCode) :
    PromisesBound (ReceiveGoaway c last e).1 := by
  intro p parent member
  simp [ReceiveGoaway] at member

theorem promises_receiveSettings (c : Connection) (entries : List Http2Spec.Setting) :
    PromisesBound (ReceiveSettings c entries).1 := by
  unfold ReceiveSettings
  split
  · intro p parent member; simp at member
  · exact promises_fail c _

theorem promises_receiveAck (c : Connection) : PromisesBound (ReceiveAck c).1 := by
  unfold ReceiveAck
  split
  · intro p parent member; cases member
  · split <;> intro p parent member <;> simp at member

@[simp] theorem pure_output_events (out : Output) (c : Connection) :
    (pure (out, c) : Id (Output × Connection)).1.events = out.events := rfl

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem promises_accept (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (valid : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow) :
    PromisesBound (AcceptFrame c d id m).1 := by
  intro p parent member
  cases m <;> simp only [AcceptFrame, Id.run, pure_output_events, ite_self] at member
  all_goals repeat' (split at member <;>
    try simp only [pure_output_events, ite_self] at member)
  all_goals first
    | exact promises_receiveGoaway c _ _ p parent member
    | exact promises_receiveSettings c _ p parent member
    | exact promises_receiveAck c p parent member
    | exact promises_reset c id _ _ p parent member
    | simp_all [List.contains_iff_mem]

theorem promises_closed (ch : Choice) (c : Connection) (id : Nat) (m : Message)
    (valid : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow) :
    PromisesBound (Closed ch c id m).1 := by
  unfold Closed
  generalize (if ClosedPermitted c id m ch.closed = true then ch.closed else ClosedDefault c id m) = p
  cases p
  · exact promises_accept c .receive id m valid
  · intro p parent member; simp at member
  · exact promises_fail c _
  · exact promises_fail c _

theorem promises_handle (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message) :
    PromisesBound (HandleFrame ch c d id m).1 := by
  unfold HandleFrame
  apply promises_ite <;> intro _
  · exact promises_fail c _
  apply promises_ite <;> intro _
  · intro p parent member; cases member
  generalize fe : FrameError c d id m = fault
  cases fault with
  | none =>
    have valid : ∀ p, m = .pushPromise p → 0 < p ∧ p ≤ MaxWindow := by
      intro p eq; subst eq; exact frameError_push c d id p fe
    apply promises_ite <;> intro _
    · exact promises_closed ch c id m valid
    · exact promises_accept c d id m valid
  | some fault =>
    cases fault with
    | blocked => intro p parent member; cases member
    | connection e => exact promises_fail c e
    | stream e =>
      dsimp only
      split
      · exact promises_fail c _
      apply promises_ite <;> intro _
      · exact promises_fail c _
      · exact promises_reset _ id _ true

theorem good_received_promise (ch : Choice) (c : Connection) (id p : Nat) (hc : Inv c) :
    Good Reply c (HandleFrame ch c .receive id (.pushPromise p)) :=
  (good_handleFrame ch c .receive id (.pushPromise p) hc).mono
    (fun _ h => handled_receive_reply (m := .pushPromise p) (fun _ h => nomatch h) h)

theorem good_complete (ch : Choice) (c : Connection) (id : Nat) (b : Block) (f : Fields)
    (hc : Inv c) (bound : id ≤ MaxWindow) : Good Reply c (Complete ch c id b f) := by
  unfold Complete
  split
  · exact good_quiet _ hc rfl rfl
  · exact good_received_headers ch c id _ hc
  · exact good_sized ch c id _ _ hc
  · exact good_received_promise ch c id _ hc
  · exact good_informational ch c id _ _ hc
  · exact good_malformedHeaders ch c id _ hc
  · exact good_received_promise ch c id _ hc
  · exact good_malformedPromise ch c id _ hc
  · exact good_malformedPromise ch c id _ hc
  · exact good_semanticHeaders_bounded ch c id _ _ hc bound
  · exact good_semanticHeaders_bounded ch c id _ _ hc bound
  · exact good_semanticHeaders_bounded ch c id _ _ hc bound
  · apply good_ite <;> intro _
    · exact good_malformedPromise ch c id _ hc
    · rename_i p _ _ _ _
      have g := good_received_promise ch c id p hc
      dsimp only
      apply good_ite <;> intro accepted
      · simp only [Bool.and_eq_true] at accepted
        have valid : 0 < p ∧ p ≤ MaxWindow :=
          promises_handle ch c .receive id (.pushPromise p) p id accepted.2
        exact good_put g p _ valid
      · exact g
  · exact good_malformedPromise ch c id _ hc
  · exact good_malformedPromise ch c id _ hc

theorem lookup_active_valid (c : Connection) (id : Nat) (hc : Inv c)
    (active : Active (Lookup c id).state = true) : 0 < id ∧ id ≤ MaxWindow := by
  by_contra invalid
  rcases lookup_invalid hc id (by omega) with idle | closed
  · simp [idle, Active] at active
  · simp [closed, Active] at active

theorem good_assemble (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : Inv c) (bound : d = .receive → id ≤ MaxWindow) :
    Good (Handled c d id m) c (Assemble ch c d id m) := by
  cases d with
  | send =>
    simp only [Assemble, beq_self_eq_true, ↓reduceIte]
    exact good_handleFrame {} c .send id m hc
  | receive =>
    have hid := bound rfl
    unfold Assemble
    simp only [show (Direction.receive == Direction.send) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    split
    · apply good_ite <;> intro _
      · split
        · exact good_quiet _ hc rfl rfl
        · have cleared : Inv { c with block := none } := hc.same rfl rfl rfl rfl rfl
          exact (good_complete ch { c with block := none } id _ _ cleared hid).mono
            (fun _ h => Or.inl h)
      · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
    · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
    · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
    · apply good_ite <;> intro active
      · apply good_ite <;> intro _
        · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
        · simp only [Bool.and_eq_true] at active
          have valid := lookup_active_valid c id hc active.2
          exact (good_reset c id _ true hc valid rfl).mono (fun _ h => Or.inl h)
      · exact good_quiet _ hc rfl rfl
    · exact (good_informational ch c id _ _ hc).mono (fun _ h => Or.inl h)
    · split
      · apply good_ite <;> intro _
        · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
        · exact good_quiet _ (hc.same rfl rfl rfl rfl rfl) rfl rfl
      · exact (good_complete ch c id _ _ hc hid).mono (fun _ h => Or.inl h)
    · split
      · apply good_ite <;> intro _
        · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
        · exact good_quiet _ (hc.same rfl rfl rfl rfl rfl) rfl rfl
      · exact (good_complete ch c id _ _ hc hid).mono (fun _ h => Or.inl h)
    · exact good_handleFrame ch c .receive id _ hc

theorem good_sizeError (ch : Choice) (c : Connection) (id : Nat) (fault : SizeFault)
    (hc : Inv c) : Good Reply c (SizeError ch c id fault) := by
  unfold SizeError
  dsimp only
  apply good_ite <;> intro invalid
  · exact good_fail c _ hc rfl
  have valid : 0 < id ∧ id ≤ MaxWindow := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at invalid
    omega
  apply good_ite <;> intro _
  · exact good_fail c _ hc rfl
  apply good_ite <;> intro _
  · exact good_fail c _ hc rfl
  apply good_ite <;> intro _
  · exact good_fail c _ hc rfl
  apply good_ite <;> intro _
  · exact good_fail c _ hc rfl
  apply good_ite <;> intro _
  · exact ⟨((hc.debit .receive _).discard _).put id _ valid, by simp, by
      intro w member
      simp only [List.mem_singleton] at member
      subst member
      exact ⟨valid.1, valid.2, rfl⟩⟩
  · exact (good_reset _ id _ true ((hc.debit .receive _).discard _) valid rfl).from (by simp)

theorem good_shutdown (c : Connection) (last : Nat) (hc : Inv c) (bound : last ≤ MaxWindow) :
    Good Reply c (Shutdown c last) := by
  refine ⟨⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩, rfl, ?_⟩
  · intro id invalid
    simp [Shutdown, not_abandoned hc last id invalid, hc.ids id invalid]
  · intro w member
    simp only [Shutdown, List.mem_singleton] at member
    subst member
    exact ⟨bound, rfl⟩

theorem good_transportLost (c : Connection) (hc : Inv c) :
    Good Reply c (TransportLost c) := by
  refine ⟨⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩, rfl,
    by simp [TransportLost]⟩
  intro id invalid
  have inactive : Active (Lookup c id).state = false := by
    rcases lookup_invalid hc id invalid with idle | closed
    · simp [idle, Active]
    · simp [closed, Active]
  simp [TransportLost, List.mem_filter, inactive, hc.ids id invalid]

def InputAllowed : Http2Spec.Input → Prop
  | .frame .receive id _ => id ≤ MaxWindow
  | .connectionError e => e.valid = true
  | .settings _ => False
  | _ => True

def Produced (c : Connection) (input : Http2Spec.Input) (w : Wire) : Prop :=
  Reply w ∨ match input with
    | .frame d id m => Handled c d id m w
    | _ => False

theorem reply_produced (c : Connection) (i : Http2Spec.Input) (w : Wire) (h : Reply w) :
    Produced c i w := Or.inl h

theorem good_advance (ch : Choice) (c : Connection) (input : Http2Spec.Input) (hc : Inv c)
    (allowed : InputAllowed input) : Good (Produced c input) c (Advance ch c input) := by
  unfold Advance
  apply good_ite <;> intro _
  · exact good_quiet _ hc rfl rfl
  cases input with
  | frame d id m =>
    have bound : d = .receive → id ≤ MaxWindow := by
      intro receive; subst receive; exact allowed
    dsimp only
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact good_quiet _ hc rfl rfl
      · exact (good_assemble ch c d id m hc bound).mono (fun _ h => Or.inr h)
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    apply good_ite <;> intro _
    · exact (good_assemble ch c d id m hc bound).mono (fun _ h => Or.inr h)
    split
    · rename_i _ entries
      have g := good_assemble ch { c with prefaceReceived := true } d id (.settings entries)
        (hc.same rfl rfl rfl rfl rfl) bound
      exact g.mono (fun _ h => Or.inr h)
    · exact (good_fail c _ hc rfl).mono (reply_produced c _)
  | sizeError id fault =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    apply good_ite <;> intro _
    · exact (good_fail c _ hc rfl).mono (reply_produced c _)
    · exact (good_sizeError ch c id fault hc).mono (reply_produced c _)
  | settings _ => exact False.elim allowed
  | deliver id bytes =>
    dsimp only
    apply good_ite <;> intro delivered
    · have valid : 0 < id ∧ id ≤ MaxWindow := by
        by_contra invalid
        rcases lookup_invalid hc id (by omega) with idle | closed
        · simp [idle] at delivered; omega
        · simp [closed] at delivered; omega
      have base : Inv { c with owed := c.owed + bytes } := hc.same rfl rfl rfl rfl rfl
      exact good_quiet _ (base.put id _ valid) rfl rfl
    · exact good_quiet _ hc rfl rfl
  | endStream id =>
    dsimp only
    apply good_ite <;> intro delivered
    · have valid : 0 < id ∧ id ≤ MaxWindow := by
        by_contra invalid
        rcases lookup_invalid hc id (by omega) with idle | closed
        · simp [idle] at delivered
        · simp [closed] at delivered
      exact good_quiet _ (hc.put id _ valid) rfl rfl
    · exact good_quiet _ hc rfl rfl
  | closed id =>
    dsimp only
    apply good_ite <;> intro delivered
    · have valid : 0 < id ∧ id ≤ MaxWindow := by
        by_contra invalid
        rcases lookup_invalid hc id (by omega) with idle | closed
        · simp [idle] at delivered
        · simp [closed] at delivered
      exact good_quiet _ (hc.put id _ valid) rfl rfl
    · exact good_quiet _ hc rfl rfl
  | connectionError e => exact (good_fail c e hc allowed).mono (reply_produced c _)
  | shutdown last =>
    dsimp only
    apply good_ite <;> intro permitted
    · simp only [Bool.and_eq_true] at permitted
      have allowed := goawayAllowedCheck_true c last |>.mp permitted.2
      exact (good_shutdown c last hc allowed.2.1).mono (reply_produced c _)
    · exact good_quiet _ hc rfl rfl
  | finish =>
    dsimp only
    apply good_ite <;> intro _
    · split
      · exact ⟨hc.same rfl rfl rfl rfl rfl, rfl, by
          intro w member
          simp only [List.mem_singleton] at member
          subst member
          exact Or.inl trivial⟩
      · exact ⟨hc.same rfl rfl rfl rfl rfl, rfl, by
          intro w member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact Or.inl ⟨Nat.le_trans (lastProcessed_le c) hc.remoteHigh, rfl⟩
          · exact Or.inl trivial⟩
    · exact good_quiet _ hc rfl rfl
  | pause => exact good_quiet _ hc rfl rfl
  | sendHeaders id last fields =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · exact (good_sendHeaders_all c id last fields hc).mono (reply_produced c _)
  | tick ms => exact good_quiet _ (hc.same rfl rfl rfl rfl rfl) rfl rfl
  | settingsTimeout =>
    dsimp only
    apply good_ite <;> intro _
    · exact (good_fail c _ hc rfl).mono (reply_produced c _)
    · exact good_quiet _ hc rfl rfl
  | transportLost =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · exact (good_transportLost c hc).mono (reply_produced c _)
  | terminate =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_quiet _ hc rfl rfl
    · have lost := good_transportLost c hc
      exact ⟨lost.1.same rfl rfl rfl rfl rfl, rfl, by
        intro w member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact Or.inl ⟨Nat.le_trans (lastProcessed_le c) hc.remoteHigh, rfl⟩
        · exact Or.inl trivial⟩
  | tunnelConnected id =>
    dsimp only
    apply good_ite <;> intro connected
    · have valid : 0 < id ∧ id ≤ MaxWindow := by
        by_contra invalid
        rcases lookup_invalid hc id (by omega) with idle | closed
        · simp [idle] at connected
        · simp [closed] at connected
      exact good_quiet _ (hc.put id _ valid) rfl rfl
    · exact good_quiet _ hc rfl rfl
  | tunnelFailed id =>
    dsimp only
    apply good_ite <;> intro failed
    · simp only [Bool.and_eq_true] at failed
      have active : Active (Lookup c id).state = true := failed.1.2
      exact (good_reset c id _ true hc (lookup_active_valid c id hc active) rfl).mono
        (reply_produced c _)
    · exact good_quiet _ hc rfl rfl

theorem reported_code_valid (e : ErrorCode) :
    (if codeValid e then e else .internalError).valid = true := by
  unfold codeValid
  split
  · assumption
  · rfl

theorem canonical_stream_bound (f : Frame) (width : f.header.inRange = true) :
    f.streamId ≤ MaxWindow := by
  simp only [Http2.Frame.header, Http2.FrameHeader.inRange, Bool.and_eq_true] at width
  exact of_decide_eq_true width.2

set_option linter.unusedSimpArgs false in
theorem frame_violation_code (limit : Nat) (h : Http2.FrameHeader) (payload : Bytes)
    (v : Http2.Violation) (member : v ∈ Http2.Interface.frameViolations limit h payload) :
    v.code.valid = true := by
  cases kind : Http2.FrameType.ofNat h.type <;>
    simp only [Http2.Interface.frameViolations, Http2.structuralViolations, kind] at member
  all_goals try unfold Http2.padViolations at member
  all_goals repeat' (first
    | simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, false_or] at member
    | split at member
    | (rcases member with member | member))
  all_goals simp_all [Http2.sizeViolation, Http2.Violation.conn,
    Http2.Violation.mayConn, Http2.ErrorCode.valid]

theorem nonzero_padding_preserved :
    receiveChecked {} pingState (.data 1 false (some [1]) [2]) none =
      receive {} pingState (.data 1 false (some [1]) [2]) none := by
  apply receive_checked_accepts
  · decide +kernel
  · unfold Http2.Interface.DecodeAllowed
    decide +kernel

#print axioms good_advance
#print axioms frame_violation_code

def ReceiverInput (f : Frame) (a : Http2Spec.Input) : Prop :=
  ∃ id m, a = .frame .receive id m ∧ id ≤ MaxWindow ∧
    (∀ x, m = .ping x → ∃ bytes, f = .ping false bytes)

def ReceivedReply (f : Frame) (w : Wire) : Prop :=
  Reply w ∨ ∃ bytes x, f = .ping false bytes ∧ w = .frame 0 (.pingAck x)

theorem received_receiver (c : Connection) (f : Frame) (decoded : Option (List Field))
    (bound : f.streamId ≤ MaxWindow) : ReceiverInput f (received c f decoded) := by
  cases f with
  | data id last pad bytes => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | headers id last complete pad pri frag => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | pushPromise id complete pad promised frag => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | continuation id complete frag => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | priority id priority => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | rstStream id error => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | settings ack params =>
    cases ack <;> exact ⟨0, _, rfl, by decide, fun _ h => nomatch h⟩
  | ping ack bytes =>
    cases ack
    · exact ⟨0, _, rfl, by decide, fun _ _ => ⟨bytes, rfl⟩⟩
    · exact ⟨0, _, rfl, by decide, fun _ h => nomatch h⟩
  | goaway last error debug => exact ⟨0, _, rfl, by decide, fun _ h => nomatch h⟩
  | windowUpdate id increment => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
  | unknown type flags id payload => exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩

theorem promised_fields_receiver (c : Connection) (f : Frame) (bad : Bool)
    (action : Http2Spec.Input) (h : ReceiverInput f action) :
    ReceiverInput f (match action with
      | .frame .receive id (.pushPromiseFrame p fields) =>
        .frame .receive id (.pushPromiseFrame p (if fields != .more && bad then .malformed else fields))
      | .frame .receive id (.continuation fields) =>
        match c.block with
        | some (.promise _ _) =>
          .frame .receive id (.continuation (if fields != .more && bad then .malformed else fields))
        | _ => action
      | _ => action) := by
  obtain ⟨id, m, rfl, bound, origin⟩ := h
  cases m <;> dsimp only
  all_goals first
    | exact ⟨id, _, rfl, bound, origin⟩
    | exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩
    | (split <;> exact ⟨id, _, rfl, bound, fun _ h => nomatch h⟩)

theorem produced_receiver {c : Connection} {f : Frame} {a : Http2Spec.Input} {w : Wire}
    (input : ReceiverInput f a) (queued : Produced c a w) : ReceivedReply f w := by
  obtain ⟨id, m, rfl, bound, origin⟩ := input
  rcases queued with reply | reply | ⟨-, x, same, rfl⟩ | ⟨impossible, -⟩
  · exact Or.inl reply
  · exact Or.inl reply
  · obtain ⟨bytes, frame⟩ := origin x same
    exact Or.inr ⟨bytes, x, frame, rfl⟩
  · cases impossible

theorem good_receive (ch : Choice) (s : State) (f : Frame) (decoded : Option (List Field))
    (hc : Inv s.engine) (bound : f.streamId ≤ MaxWindow) :
    Good (ReceivedReply f) s.engine (receive ch s f decoded) := by
  let c := s.engine
  let bad := decoded.any (fun fs => !validPromise s fs)
  let action : Http2Spec.Input := match received c f decoded with
    | .frame .receive id (.pushPromiseFrame p fields) =>
      .frame .receive id (.pushPromiseFrame p (if fields != .more && bad then .malformed else fields))
    | .frame .receive id (.continuation fields) =>
      match c.block with
      | some (.promise _ _) =>
        .frame .receive id (.continuation (if fields != .more && bad then .malformed else fields))
      | _ => received c f decoded
    | _ => received c f decoded
  have input : ReceiverInput f action := by
    obtain ⟨id, m, eq, within, origin⟩ := received_receiver c f decoded bound
    dsimp only [action]
    rw [eq]
    cases m <;> dsimp only
    all_goals first
      | exact ⟨id, _, rfl, within, origin⟩
      | exact ⟨id, _, rfl, within, fun _ h => nomatch h⟩
      | (split <;> exact ⟨id, _, rfl, within, fun _ h => nomatch h⟩)
  let needsDecoded := match f with
    | .headers _ _ complete _ _ _ | .pushPromise _ complete _ _ _ |
      .continuation _ complete _ => complete
    | _ => false
  let result := if needsDecoded && decoded.isNone && c.prefaceReceived &&
      !c.transportClosed && c.failure.isNone then Fail c .compressionError
    else Advance ch c action
  have good : Good (ReceivedReply f) c result := by
    unfold result
    apply good_ite <;> intro _
    · exact (good_fail c _ hc rfl).mono (fun _ h => Or.inl h)
    · have allowed : InputAllowed action := by
        obtain ⟨id, m, eq, bound, -⟩ := input
        rw [eq]
        exact bound
      exact (good_advance ch c action hc allowed).mono (fun _ h => produced_receiver input h)
  let newReservations := (result.2.streams.keys result.2.remoteHigh).filter
    (fun id => (result.2.streams id).state == .reservedRemote && (c.streams id).state != .reservedRemote)
  change Good (ReceivedReply f) c
    (if result.2.failure.isSome || reservedCount result.2 ≤ c.reservedLimit then result else
      match newReservations with
      | [] => result
      | id :: _ =>
        let r := Reset result.2 id .enhanceYourCalm true
        ({ wire := result.1.wire ++ r.1.wire,
           events := result.1.events.filter (fun e => match e with
             | .promised child _ => child != id | _ => true) ++ r.1.events,
           processFields := result.1.processFields }, r.2))
  apply good_ite <;> intro _
  · exact good
  cases reservation : newReservations with
  | nil => exact good
  | cons id rest =>
    have member : id ∈ newReservations := by rw [reservation]; simp
    have reserved : (result.2.streams id).state = .reservedRemote := by
      have := (List.mem_filter.mp member).2
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.1
    have valid : 0 < id ∧ id ≤ MaxWindow := by
      apply valid_of_record good.1 id
      intro empty
      rw [empty] at reserved
      cases reserved
    have reset := good_reset result.2 id .enhanceYourCalm true good.1 valid rfl
    refine ⟨reset.1, reset.2.1.trans good.2.1, ?_⟩
    intro w member
    simp only [List.mem_append] at member
    rcases member with member | member
    · exact good.2.2 w member
    · exact Or.inl (reset.2.2 w member)

theorem selected_violation_mem (vs : List Http2.Violation) (v : Http2.Violation)
    (selected : ((vs.find? (fun v => decide (v.scope = .connection))).orElse
      (fun _ => vs.head?)) = some v) : v ∈ vs := by
  cases found : vs.find? (fun v => decide (v.scope = .connection)) with
  | none =>
    simp only [found, Option.orElse_none] at selected
    exact List.mem_of_head? selected
  | some first =>
    simp only [found, Option.orElse_some, Option.some.injEq] at selected
    subst selected
    exact List.mem_of_find?_eq_some found

theorem good_receiveChecked (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) (hc : Inv s.engine) :
    Good (ReceivedReply f) s.engine (receiveChecked ch s f decoded) := by
  unfold receiveChecked
  apply good_ite <;> intro checked
  · simp only [Bool.and_eq_true] at checked
    exact good_receive ch s f decoded hc (canonical_stream_bound f checked.1.1)
  dsimp only
  split
  · rename_i v selected
    have member : v ∈ Http2.Interface.frameViolations (ReceiveLimits s.engine).maxFrameSize
        f.header f.payload :=
      List.mem_of_mem_filter (selected_violation_mem _ v selected)
    have valid := frame_violation_code _ _ _ v member
    split
    · exact (good_advance ch s.engine (.sizeError _ (.data f.header.length)) hc trivial).mono
        (fun _ h => Or.inl (Or.resolve_right h (fun impossible => impossible)))
    · exact (good_advance ch s.engine (.sizeError _ .priority) hc trivial).mono
        (fun _ h => Or.inl (Or.resolve_right h (fun impossible => impossible)))
    · exact (good_advance ch s.engine (.connectionError v.code) hc valid).mono
        (fun _ h => Or.inl (Or.resolve_right h (fun impossible => impossible)))
  · exact (good_advance ch s.engine (.connectionError .protocolError) hc rfl).mono
      (fun _ h => Or.inl (Or.resolve_right h (fun impossible => impossible)))

theorem canonical_ping_length (ack : Bool) (bytes : Bytes)
    (canonical : Http2.decodeFrame (Http2.Frame.ping ack bytes).header
      (Http2.Frame.ping ack bytes).payload = some (.ping ack bytes)) : bytes.length = 8 := by
  by_contra length
  have differs : (bytes.length != 8) = true := by simpa using length
  simp [Http2.decodeFrame, Http2.structurallyValid, Http2.structuralViolations,
    Http2.Frame.header, Http2.Frame.frameType, Http2.FrameType.toNat, Http2.FrameType.ofNat,
    Http2.Frame.payload, differs, Http2.Violation.conn] at canonical

#print axioms good_receive
#print axioms good_receiveChecked

theorem produced_push_bound (c : Connection) (id p : Nat)
    (queued : Produced c (.frame .send id (.pushPromise p)) (.frame id (.pushPromise p))) :
    0 < p ∧ p ≤ MaxWindow := by
  rcases queued with reply | reply | ⟨impossible, -⟩ | ⟨-, -, checked⟩
  · exact ⟨reply.2.2.1, reply.2.2.2⟩
  · exact ⟨reply.2.2.1, reply.2.2.2⟩
  · cases impossible
  · exact frameError_push c .send id p checked

theorem sendSettings_inv (c : Connection) (entries : List Setting) (hc : Inv c) :
    Inv (sendSettings c entries).2 := by
  unfold sendSettings
  dsimp only
  split
  · exact hc
  · split
    · exact hc
    · exact hc.same rfl rfl rfl rfl rfl

theorem baseAdvance_inv (ch : Choice) (s : State) (input : Input) (hc : Inv s.engine) :
    Inv (baseAdvance ch s input).engine := by
  unfold baseAdvance
  cases input
  case receive f decoded => exact (good_receiveChecked ch s f decoded hc).1
  case sendHeaders id last fields =>
    exact (good_advance {} s.engine
      (.sendHeaders id last (classify s.engine true id false fields)) hc trivial).1
  case sendData id last padding bytes =>
    dsimp only
    split
    · exact (good_advance {} s.engine
        (.frame .send id (.data bytes.length (paddingSize padding) last)) hc trivial).1
    · exact hc
  case pushPromise id promised fields =>
    dsimp only
    split
    · exact hc
    · have g := good_advance {} s.engine (.frame .send id (.pushPromise promised)) hc trivial
      split
      · rename_i queued
        have member : .frame id (.pushPromise promised) ∈
            (Advance {} s.engine (.frame .send id (.pushPromise promised))).1.wire := by
          simpa only [List.contains_iff_mem] using queued
        have valid := produced_push_bound s.engine id promised (g.2.2 _ member)
        exact g.1.put promised _ valid
      · exact g.1
  case priority id priority =>
    dsimp only
    split
    · exact (good_advance {} s.engine (.frame .send id (.priority priority.dependency)) hc trivial).1
    · exact hc
  case reset id error =>
    dsimp only
    split
    · exact (good_advance {} s.engine (.frame .send id (.reset error)) hc trivial).1
    · exact hc
  case ping bytes =>
    dsimp only
    split
    · exact (good_advance {} s.engine (.frame .send 0 (.ping (pingKey bytes))) hc trivial).1
    · exact hc
  case settings entries => exact sendSettings_inv s.engine entries hc
  case rttEstimate ms => exact hc.same rfl rfl rfl rfl rfl
  case decoderError error => exact (good_advance {} s.engine
    (.connectionError (if codeValid error then error else .internalError)) hc
    (reported_code_valid error)).1
  case windowUpdate id n => exact (good_advance {} s.engine (.frame .send id (.windowUpdate n)) hc trivial).1
  case deliver id n => exact (good_advance {} s.engine (.deliver id n) hc trivial).1
  case endStream id => exact (good_advance {} s.engine (.endStream id) hc trivial).1
  case closed id => exact (good_advance {} s.engine (.closed id) hc trivial).1
  case tick ms => exact (good_advance {} s.engine (.tick ms) hc trivial).1
  case settingsTimeout => exact (good_advance {} s.engine .settingsTimeout hc trivial).1
  case shutdown last => exact (good_advance {} s.engine (.shutdown last) hc trivial).1
  case finish => exact (good_advance {} s.engine .finish hc trivial).1
  case terminate => exact (good_advance {} s.engine .terminate hc trivial).1
  case transportLost => exact (good_advance {} s.engine .transportLost hc trivial).1
  case tunnelConnected id => exact (good_advance {} s.engine (.tunnelConnected id) hc trivial).1
  case tunnelFailed id => exact (good_advance {} s.engine (.tunnelFailed id) hc trivial).1
  case frameSizeError id fault => exact (good_advance ch s.engine (.sizeError id fault) hc trivial).1
  case compressionFailure => exact (good_advance {} s.engine (.connectionError .compressionError) hc rfl).1
  case drainWire => exact hc.same rfl rfl rfl rfl rfl
  all_goals exact hc

theorem sweep_inv (s : State) (hc : Inv s.engine) : Inv (sweep s).engine := by
  refine ⟨hc.peerLow, hc.peerHigh, hc.localHigh, hc.remoteHigh, ?_, hc.waiting⟩
  intro id invalid
  simp only [sweep_stream]
  split
  · rfl
  · exact hc.ids id invalid

theorem attempted_inv (options : Options) (s : State) (input : Input) (hc : Inv s.engine) :
    Inv (attempted options s input).engine := by
  let raw := baseAdvance options.receiver
    { s with wire := [], events := [], processFields := [] } input
  have failed : ∀ e, Inv (Fail s.engine e).2 :=
    fun _ => hc.same rfl rfl rfl rfl rfl
  let paddingError := options.rejectNonzeroPadding && (match input with
    | .receive (.data _ _ p _) _ | .receive (.headers _ _ _ p _ _) _ |
      .receive (.pushPromise _ _ p _ _) _ => p.any (fun (bs : Bytes) => bs.any (· != 0))
    | _ => false)
  let overloaded : Bool := match input with
    | .receive f decoded =>
      s.wire.length + s.events.length + s.processFields.length + s.fragments.frames ≥ s.outputLimit ||
      s.fragments.bytes.length + fragmentSize f > s.blockLimit ||
      decoded.any (fun (fs : List Field) =>
        (fs.map (fun field => field.name.length + field.value.length + 32)).sum > s.blockLimit)
    | _ => false
  let base := if (paddingError || overloaded) && s.engine.failure.isNone &&
      !s.engine.transportClosed then
      let pair := Fail s.engine (if paddingError then .protocolError else .enhanceYourCalm)
      { s with engine := pair.2,
                 wire := pair.1.wire.map (transmission input),
                 events := pair.1.events.map (fun e => Notice.mk e none []),
                 processFields := [] }
    else raw
  have rawInv := baseAdvance_inv options.receiver
    { s with wire := [], events := [], processFields := [] } input hc
  have baseInv : Inv base.engine := by
    by_cases error : ((paddingError || overloaded) && s.engine.failure.isNone &&
        !s.engine.transportClosed) = true
    · simpa only [base, error, ↓reduceIte] using
        failed (if paddingError then .protocolError else .enhanceYourCalm)
    · simpa only [base, error, Bool.false_eq_true, ↓reduceIte] using rawInv
  cases input
  case drainWire => exact baseAdvance_inv _ _ _ hc
  case drainEvent => exact baseAdvance_inv _ _ _ hc
  case drainFields => exact baseAdvance_inv _ _ _ hc
  case shutdown last =>
    by_cases blocked : (s.engine.role == Http2.Role.server &&
      ((s.engine.goawaySent.isNone && last != MaxWindow) ||
        (s.engine.goawaySent == some MaxWindow && last < MaxWindow &&
          s.engine.firstGoawayAt.any (fun sent => s.engine.now < sent + s.engine.rtt)))) = true
    · simpa only [attempted, blocked, ↓reduceIte] using hc
    · simp only [attempted, blocked, Bool.false_eq_true, ↓reduceIte]
      refine baseInv.same ?_ ?_ ?_ ?_ ?_ <;> rfl
  all_goals simp only [attempted, Bool.false_eq_true, ↓reduceIte]
  all_goals refine baseInv.same ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem overflowed_inv (s : State) (hc : Inv s.engine) : Inv (overflowed s).engine :=
  hc.same rfl rfl rfl rfl rfl

theorem proposed_inv (options : Options) (s : State) (input : Input) (hc : Inv s.engine) :
    Inv (proposed options s input).engine := by
  by_cases exceeds : (input.peerDriven && !fits s (attempted options s input)) = true
  · simp only [proposed, exceeds, ↓reduceIte]
    by_cases live : (s.engine.failure.isNone && !s.engine.transportClosed) = true
    · simp only [live, ↓reduceIte]
      exact hc.same rfl rfl rfl rfl rfl
    · simpa only [live, Bool.false_eq_true, ↓reduceIte] using hc
  · simpa only [proposed, exceeds, Bool.false_eq_true, ↓reduceIte] using attempted_inv options s input hc

theorem advance_inv (options : Options) (s : State) (input : Input) (hc : Inv s.engine) :
    Inv (advance options s input).engine := by
  unfold advance
  split
  · exact sweep_inv _ (proposed_inv options s input hc)
  · exact hc

theorem config_inv (cfg : Config) (s : State) (start : cfg.start = some s) : Inv s.engine := by
  unfold Config.start initial at start
  split at start
  · cases start
    refine ⟨Nat.le_refl _, ?_, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl, rfl⟩
    change Http2.minMaxFrameSize ≤ MaxFrame
    decide +kernel
  · cases start

theorem reachable_inv {σ : Type} {e : Engine σ} (ob : Obligations e) (cfg : Config) (s : σ)
    (reachable : e.Reachable cfg s) : Inv (e.view s).engine := by
  induction reachable with
  | start s start =>
    have hs := ob.start cfg
    rw [start] at hs
    exact config_inv cfg (e.view s) hs.symm
  | step s input reachable ih =>
    obtain ⟨options, accepted, step⟩ := ob.step cfg s input reachable
    rw [← step]
    exact advance_inv options (e.view s) input ih

theorem reachable_protocol_widths {σ : Type} {e : Engine σ} (ob : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) :
    Http2.minMaxFrameSize ≤ (e.view s).engine.peerSettings.maxFrameSize ∧
    (e.view s).engine.peerSettings.maxFrameSize ≤ MaxFrame ∧
    (e.view s).engine.localHigh ≤ MaxWindow ∧ (e.view s).engine.remoteHigh ≤ MaxWindow := by
  have valid := reachable_inv ob cfg s reachable
  exact ⟨valid.peerLow, valid.peerHigh, valid.localHigh, valid.remoteHigh⟩

#print axioms advance_inv
#print axioms reachable_protocol_widths

@[simp] theorem beBytes_length (n width : Nat) : (Http2.beBytes n width).length = width := by
  simp only [Http2.beBytes, List.length_map, Wire.length_beBytes]

theorem beNat_beBytes (n width : Nat) :
    Http2.beNat (Http2.beBytes n width) = n % 256 ^ width := by
  unfold Http2.beNat Http2.beBytes
  rw [List.map_map]
  have mapped : (fun b : Wire.Byte => (⟨(UInt8.ofBitVec b.bv).toBitVec⟩ : Wire.Byte)) = id := by
    funext b
    cases b
    rfl
  simp only [Function.comp_def] at mapped ⊢
  rw [mapped, List.map_id, Wire.beNat_beBytes]

theorem error_code_roundtrip (e : ErrorCode) (valid : e.valid = true) :
    Http2.ErrorCode.ofNat e.toNat = e ∧ e.toNat < 2 ^ 32 := by
  cases e <;> simp only [Http2.ErrorCode.valid, Http2.ErrorCode.toNat] at valid ⊢
  all_goals try exact ⟨rfl, by decide⟩
  rename_i n
  simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
  refine ⟨?_, valid.2⟩
  unfold Http2.ErrorCode.ofNat
  split <;> first | rfl | omega

theorem decode_setting_entry (p : Setting) (rest : Bytes) :
    Http2.decodeSettings (Http2.beBytes p.id 2 ++ Http2.beBytes p.value 4 ++ rest) =
      ⟨p.id % 256 ^ 2, p.value % 256 ^ 4⟩ :: Http2.decodeSettings rest := by
  change ⟨Http2.beNat (Http2.beBytes p.id 2), Http2.beNat (Http2.beBytes p.value 4)⟩ ::
      Http2.decodeSettings rest = _
  rw [beNat_beBytes, beNat_beBytes]

theorem decode_settings_roundtrip (params : List Setting)
    (widths : ∀ p ∈ params, p.id < 2 ^ 16 ∧ p.value < 2 ^ 32) :
    Http2.decodeSettings (params.flatMap (fun p => Http2.beBytes p.id 2 ++ Http2.beBytes p.value 4)) =
      params := by
  induction params with
  | nil => rfl
  | cons p params ih =>
    simp only [List.flatMap_cons]
    rw [decode_setting_entry]
    have bounds := widths p (by simp)
    have lower : p.id < 256 ^ 2 := by simpa using bounds.1
    have upper : p.value < 256 ^ 4 := by simpa using bounds.2
    rw [Nat.mod_eq_of_lt lower, Nat.mod_eq_of_lt upper,
      ih (fun q member => widths q (by simp [member]))]

theorem split_padded_roundtrip (data padding : Bytes) (width : padding.length < 256) :
    Http2.splitPadded true (UInt8.ofNat padding.length :: (data ++ padding)) =
      (data, some padding) := by
  simp only [Http2.splitPadded, Http2.padLengthOf, List.headD_cons, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt width, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
    List.length_append]
  rw [show data.length + padding.length - padding.length = data.length by omega]
  simp

#print axioms beNat_beBytes
#print axioms error_code_roundtrip
#print axioms decode_settings_roundtrip
#print axioms split_padded_roundtrip

end Http2Spec.Interface.Refines
