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
  simp only [Put, this, ↓reduceIte]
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
    | .settingsAck => True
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
  simp only [ReceiveGoaway, not_unprocessed hc _ id hid, Bool.false_eq_true, ↓reduceIte]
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
