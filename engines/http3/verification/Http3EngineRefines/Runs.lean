import Http3EngineRefines.Witness

/-! # Witness runs with rows

Two runs from the engine `new` returns, every event taken by `handle`, and
the engine's run the spec's `Run` from `initial`:

* a client opens its control stream, queues the stream type and SETTINGS,
  the provider takes both, and the server's control stream arrives and
  is typed (`client_run`);
* a server opens its control stream, takes a peer request stream, the
  peer's STOP_SENDING on it (a RESET_STREAM is queued and drained), and a
  peer unidirectional stream; the unidirectional stream ends before its
  type arrives, and the engine's own service turn retires it
  (`server_run`).

Each step is taken by `taken_of_step`: the spec has one successor
(`step_unique`) and it is within the capacity (`Core.floor`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-! ## One successor -/

/-- An error code with no wire alternative (RFC 9114 section 8.1) that no
error alternative of `Result` escalates. -/
def Rigid (e : Http3Engine.Error) : Prop :=
  e ∉ [.message, .requestIncomplete, .decompression, .connect, .internal] ∧
    ∀ chosen, Http3Engine.ErrorChoice e chosen → chosen = e

/-- H3_REQUEST_CANCELLED has no alternative. -/
theorem rigid_cancelled : Rigid .requestCancelled := by
  refine ⟨by simp, fun chosen h => ?_⟩
  rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · cases h
  · simp at h

/-- A command no error alternative of `Result` and no wire choice can come
from: anything but a HEADERS frame and a RESET_STREAM, STOP_SENDING or
CONNECTION_CLOSE whose code is not `Rigid`. -/
def Plain : Http3Engine.Lower → Prop
  | .reset _ e | .stop _ e | .close e => Rigid e
  | .frame _ (.headers _) => False
  | _ => True

/-- Wire choices change only the codes of resets, stops and closes. -/
theorem choices_plain : ∀ (old fresh : List Http3Engine.Lower), old.length = fresh.length →
    (∀ pair ∈ old.zip fresh, Http3Engine.LowerChoice pair.1 pair.2) → (∀ out ∈ old, Plain out) →
    fresh = old
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | o :: os, f :: fs, hl, hp, hplain => by
    have rest := choices_plain os fs (by simpa using hl)
      (fun p hm => hp p (by simp [List.zip_cons_cons, hm])) (fun x hx => hplain x (by simp [hx]))
    have ho := hplain o (by simp)
    have h1 := hp (o, f) (by simp [List.zip_cons_cons])
    cases h1 with
    | same => rw [rest]
    | reset _ _ _ v => rw [rest, ho.2 _ v]
    | stop _ _ _ v => rw [rest, ho.2 _ v]
    | close _ _ v => rw [rest, ho.2 _ v]

/-- A step whose core transition has one result `n`, which adds only plain
commands and stays open, has `n` as its only successor. -/
theorem step_unique {c : Http3Engine.Config} {a n : Http3Engine.Connection} {e : Http3Engine.Event}
    (core : ∀ m, Http3Engine.CoreStep c a e m → m = n)
    (plain : ∀ added, n.lower = a.lower ++ added → ∀ out ∈ added, Plain out)
    (notReset : ∀ id err, e ≠ .reset id err)
    (drain : ∀ l u, e = .drain l u → { a with lower := a.lower.drop l, upper := a.upper.drop u } = n)
    (live : n.closed = false) :
    ∀ after, Http3Engine.Step c a e after → after = n := by
  intro after step
  rcases step with ⟨_, _, inter, chosen, result, choices, rfl⟩ | ⟨l, u, he, _, _, _, rfl⟩
  · have hi : inter = n := by
      cases result with
      | core next valid => exact core _ valid
      | escalate next _ error valid live detected kind =>
        exfalso
        rw [core _ valid] at detected
        obtain ⟨added, produced, member⟩ := detected
        rcases member with m | m
        · exact (plain added produced _ m).1 kind
        · exact (plain added produced _ m).1 kind
      | errorResponse next _ r status fields sec clean valid live detected =>
        exfalso
        rw [core _ valid] at detected
        obtain ⟨added, produced, member⟩ := detected
        rcases member with m | m
        · exact (plain added produced _ m).1 (by simp)
        · exact (plain added produced _ m).1 (by simp)
      | finalInsteadOfContinue next base response _ fields sec body valid continued =>
        exfalso
        rw [core _ valid] at continued
        exact plain _ continued _ (List.mem_singleton_self _)
      | otherOversizedStatus next _ r status fields sec added valid found produced oversized =>
        exfalso
        rw [core _ valid] at produced
        exact plain added produced _ oversized
      | cancelAfterReset _ r error input => exact absurd input (notReset _ _)
    subst hi
    have same : chosen = inter := by
      rcases choices with same | ⟨old, fresh, produced, lengths, pairs, rfl⟩
      · exact same
      · rw [choices_plain old fresh lengths pairs (plain old produced), ← produced]
    subst same
    unfold Http3Engine.closeNotifications
    simp [live]
  · exact drain l u he

/-- `handle` takes every event of the list in turn. -/
inductive Takes : Engine ROWS LOWER UPPER → List fictionet_engine_http3.Event → Engine ROWS LOWER UPPER → Prop
  | nil (s : Engine ROWS LOWER UPPER) : Takes s [] s
  | cons (s s1 s2 : Engine ROWS LOWER UPPER) (ev : fictionet_engine_http3.Event)
      (evs : List fictionet_engine_http3.Event) (taken : Http3.handle s ev = ok (.Ok (), s1))
      (rest : Takes s1 evs s2) : Takes s (ev :: evs) s2

/-- One taken step of a run: from a related state, an event whose spec step
has one successor, within the capacity, is taken to a related state. -/
theorem take {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a a1 : Http3Engine.Connection}
    {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (h : Rel c s a) (he : EventRel ev e)
    (step : Http3Engine.Step c a e a1)
    (unique : ∀ a', Http3Engine.Step c a e a' → a' = a1)
    (bounded : Output.Floor c (capacity s.config) → Output.Bounded (capacity s.config) a1) :
    ∃ s', Http3.handle s ev = ok (.Ok (), s') ∧ Rel c s' a1 :=
  taken_of_step h he step unique (bounded h.floor)

/-! ## The control stream opens -/

/-- The control stream's row. -/
def controlRow : Http3Engine.Stream :=
  { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true }

/-- After the provider opened the control stream `id`: its type and the
local SETTINGS are queued. -/
def controlOpened (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) : Http3Engine.Connection :=
  { Http3Engine.initial c n with
    localControl := some id
    streams := fun x => if x = id then some controlRow else none
    streamIds := [id]
    lower := [.prefix id 0, .frame id (.settings c.localSettings)] }

/-- After the provider took the type and the SETTINGS frame. -/
def controlSent (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) : Http3Engine.Connection :=
  { controlOpened c n id with lower := [] }

theorem afterDrain_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    afterDrain c n = { Http3Engine.initial c n with opening := some ⟨0, 0, .uni⟩ } := rfl

theorem opened_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    Http3Engine.flushFeedback (Http3Engine.startup c (afterDrain c n) .control id) = controlOpened c n id := by
  rw [afterDrain_eq]
  rfl

theorem opened_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {id : Nat}
    (wire : Http3Engine.VarInt id) (local_ : id % 4 = if c.role = .client then 2 else 3) :
    Http3Engine.Step c (afterDrain c n) (.opened ⟨0, 0, .uni⟩ id) (controlOpened c n id) := by
  rw [← opened_eq, afterDrain_eq]
  refine Or.inl ⟨rfl, by simp [Http3Engine.InputReady, Http3Engine.initial], _, _,
    .core _ (.opened _ _ .control id ?_ ?_ ?_ ?_ ?_), Or.inl rfl, ?_⟩
  · rfl
  · rfl
  · simp [Http3Engine.initial]
  · rfl
  · exact ⟨wire, rfl, by simp [Http3Engine.initial], local_⟩
  · rw [← afterDrain_eq, opened_eq]
    simp [Http3Engine.closeNotifications, controlOpened, Http3Engine.initial]

theorem opened_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    ∀ a', Http3Engine.Step c (afterDrain c n) (.opened ⟨0, 0, .uni⟩ id) a' → a' = controlOpened c n id := by
  apply step_unique
  · intro m hm
    cases hm with
    | allocated _ _ _ _ application => simp at application
    | opened _ kind _ _ correlated _ _ _ =>
      cases kind with
      | control => exact opened_eq c n id
      | encoder => simp [Http3Engine.criticalRequest, Http3Engine.Critical.ticket] at correlated
      | decoder => simp [Http3Engine.criticalRequest, Http3Engine.Critical.ticket] at correlated
  · intro added produced
    simp only [controlOpened, afterDrain_eq, Http3Engine.initial, List.nil_append] at produced
    subst produced
    intro out hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
    rcases hout with rfl | rfl <;> simp [Plain]
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · rfl

theorem opened_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (id : Nat) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (controlOpened c n id) := by
  have fl := floor.1
  unfold Output.startupCharge at fl
  have hm : Output.mandatoryCharge [.prefix id 0, .frame id (.settings c.localSettings)] =
      3 + c.localSettings.length := by
    show 1 + ((1 + (1 + c.localSettings.length)) + 0) = _
    omega
  have ha : Output.applicationCharge [.prefix id 0, .frame id (.settings c.localSettings)] = 0 := rfl
  have hd : Output.deferred (controlOpened c n id) = 0 := by
    simp [Output.deferred, controlOpened, Http3Engine.initial]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Output.applicationCharge [.prefix id 0, .frame id (.settings c.localSettings)] ≤ _
    rw [ha]; omega
  · show Output.mandatoryCharge [.prefix id 0, .frame id (.settings c.localSettings)] + _ ≤ _
    rw [hm, hd]; omega
  · simp [controlOpened, Http3Engine.initial]
  · simp [controlOpened, Http3Engine.initial, Http3Engine.outstandingStorage, Output.applicationItems,
      Output.Mandatory]

theorem sent_step (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    Http3Engine.Step c (controlOpened c n id) (.drain 2 0) (controlSent c n id) :=
  Or.inr ⟨2, 0, rfl, by simp [controlOpened], by simp, fun _ hl => by simp [controlOpened] at hl,
    by simp [controlSent, controlOpened]⟩

theorem sent_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    ∀ a', Http3Engine.Step c (controlOpened c n id) (.drain 2 0) a' → a' = controlSent c n id := by
  apply step_unique
  · intro m hm
    cases hm
    simp [controlSent, controlOpened]
  · intro added produced
    have := congrArg List.length produced
    simp [controlSent, controlOpened] at this
  · intro _ _ h; cases h
  · intro l u h
    cases h
    simp [controlSent, controlOpened]
  · rfl

theorem sent_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (id : Nat) {cap : Output.Capacity} :
    Output.Bounded cap (controlSent c n id) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [controlSent, controlOpened, Http3Engine.initial, Output.applicationCharge, Output.mandatoryCharge,
      Admission.charge, Output.deferred, Http3Engine.outstandingStorage, Output.applicationItems]

/-- The run both roles share: `new`, the startup turn, the drain of the
open request, the control stream opening as `id`, and the drain of its type
and SETTINGS. The engine after the opening is related to `controlOpened`,
whose queue holds the type and SETTINGS; the drain then takes both. -/
theorem control_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s))
    (id : U64) (local_ : id.val % 4 = if c.role = .client then 2 else 3) (wire : Http3Engine.VarInt id.val) :
    ∃ s3 s', Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ id] s3 ∧
      Rel c s3 (controlOpened c n id.val) ∧ Takes s3 [.Drain 2#u64 0#u64] s' ∧
      Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ id,
        .Drain 2#u64 0#u64] s' ∧ s'.config = cfg ∧ Rel c s' (controlSent c n id.val) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ id.val, .drain 2 0] (controlSent c n id.val) := by
  obtain ⟨s1, s2, h1, h2, cfg2, rel2, run2⟩ := witness_run hc n setup attempted accepted remembered s started
  obtain ⟨s3, h3, rel3⟩ := take rel2 (ev := .Opened ⟨0#u64, 0#u64, .Uni⟩ id) rfl
    (opened_step n wire local_) (opened_unique c n id.val) (opened_bounded n id.val)
  obtain ⟨s4, h4, rel4⟩ := take rel3 (ev := .Drain 2#u64 0#u64) rfl
    (sent_step c n id.val) (sent_unique c n id.val) (fun _ => sent_bounded n id.val)
  refine ⟨s3, s4, .cons _ _ _ _ _ h1 (.cons _ _ _ _ _ h2 (.cons _ _ _ _ _ h3 (.nil _))), rel3,
    .cons _ _ _ _ _ h4 (.nil _),
    .cons _ _ _ _ _ h1 (.cons _ _ _ _ _ h2 (.cons _ _ _ _ _ h3 (.cons _ _ _ _ _ h4 (.nil _)))),
    (handle_config rel3 (ev := .Drain 2#u64 0#u64) rfl h4).trans
      ((handle_config rel2 (ev := .Opened ⟨0#u64, 0#u64, .Uni⟩ id) rfl h3).trans cfg2), rel4, ?_⟩
  have run4 : Http3Engine.Run c (afterDrain c n) [.opened ⟨0, 0, .uni⟩ id.val, .drain 2 0]
      (controlSent c n id.val) :=
    .cons _ _ _ _ _ (opened_step n wire local_) (.cons _ _ _ _ _ (sent_step c n id.val) (.nil _))
  cases run2 with
  | cons _ m1 _ _ _ st1 tail1 =>
    cases tail1 with
    | cons _ m2 _ _ _ st2 tail2 =>
      cases tail2
      exact .cons _ _ _ _ _ st1 (.cons _ _ _ _ _ st2 run4)


theorem takes_append {s s1 s2 : Engine ROWS LOWER UPPER} {xs ys : List fictionet_engine_http3.Event}
    (h1 : Takes s xs s1) (h2 : Takes s1 ys s2) : Takes s (xs ++ ys) s2 := by
  induction h1 with
  | nil => exact h2
  | cons _ _ _ _ _ taken _ ih => exact .cons _ _ _ _ _ taken (ih h2)

theorem run_append {c : Http3Engine.Config} {a a1 a2 : Http3Engine.Connection} {xs ys : List Http3Engine.Event}
    (h1 : Http3Engine.Run c a xs a1) (h2 : Http3Engine.Run c a1 ys a2) : Http3Engine.Run c a (xs ++ ys) a2 := by
  induction h1 with
  | nil => exact h2
  | cons _ _ _ _ _ step _ ih => exact .cons _ _ _ _ _ step (ih h2)

/-! ## Peer streams -/

/-- A peer unidirectional stream whose type has not arrived. -/
def prefixRow : Http3Engine.Stream := { kind := .prefix, isLocal := false, sendingOpen := false }

/-- A peer request stream. -/
def requestRow : Http3Engine.Stream := { kind := .request, isLocal := false }

/-- A state with no output, no push and no GOAWAY: what a peer-open or a
typing step needs to have one successor and fit any capacity. -/
structure Quiet (a : Http3Engine.Connection) : Prop where
  closed : a.closed = false
  restart : a.restartPending = none
  lower : a.lower = []
  upper : a.upper = []
  deferred : a.deferredControl = []
  feedback : a.qpack.feedback = []
  outstanding : a.qpack.outstanding = []
  pushes : ∀ push, a.pushes push = none
  sentGoaway : a.sentGoaway = none

theorem quiet_bounded {a : Http3Engine.Connection} (q : Quiet a) (cap : Output.Capacity) :
    Output.Bounded cap a := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [q.lower, q.upper, q.deferred, q.feedback, q.outstanding, Output.applicationCharge,
      Output.mandatoryCharge, Admission.charge, Output.deferred, Http3Engine.outstandingStorage,
      Output.applicationItems]

theorem quiet_put {a : Http3Engine.Connection} (q : Quiet a) (id : Nat) (r : Http3Engine.Stream) :
    Quiet (Http3Engine.putStream a id r) :=
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem quiet_sent (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (id : Nat) :
    Quiet (controlSent c n id) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- A step of a quiet state into a quiet state that adds no output has one
successor. -/
theorem quiet_unique {c : Http3Engine.Config} {a n : Http3Engine.Connection} {e : Http3Engine.Event}
    (qa : Quiet a) (qn : Quiet n) (core : ∀ m, Http3Engine.CoreStep c a e m → m = n)
    (notReset : ∀ id err, e ≠ .reset id err) (notDrain : ∀ l u, e ≠ .drain l u) :
    ∀ a', Http3Engine.Step c a e a' → a' = n := by
  apply step_unique core
  · intro added produced
    rw [qa.lower, qn.lower, List.nil_append] at produced
    subst produced
    simp
  · exact notReset
  · intro l u he; exact absurd he (notDrain l u)
  · exact qn.closed

/-- A peer opens stream `id`. -/
theorem close_quiet {c : Http3Engine.Config} {a n : Http3Engine.Connection} (h : n.closed = false) :
    Http3Engine.closeNotifications c a n = n := by
  unfold Http3Engine.closeNotifications; simp [h]

theorem peer_step {c : Http3Engine.Config} {a : Http3Engine.Connection} {id : Nat} (q : Quiet a)
    (qn : (Http3Engine.peerOpen c a id).closed = false)
    (ready : c.role = .server ∨ a.earlyPending = false) (provider : Http3Engine.ProviderPeerStream c id)
    (fresh : a.streams id = none) (credit : Http3Engine.PeerOpenCredit c a id) :
    Http3Engine.Step c a (.peerOpen id) (Http3Engine.peerOpen c a id) := by
  refine Or.inl ⟨q.closed, ?_, _, _, .core _ (.peerOpen _ _ provider ⟨fresh, ?_⟩ credit), Or.inl rfl, ?_⟩
  · simp only [Http3Engine.InputReady, q.restart]; exact ready
  · intro push p hp; rw [q.pushes] at hp; cases hp
  · exact (close_quiet qn).symm

theorem peer_unique {c : Http3Engine.Config} {a : Http3Engine.Connection} {id : Nat} (q : Quiet a)
    (qn : Quiet (Http3Engine.peerOpen c a id)) :
    ∀ a', Http3Engine.Step c a (.peerOpen id) a' → a' = Http3Engine.peerOpen c a id :=
  quiet_unique q qn (fun m hm => by cases hm; rfl) (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-! ## The client run -/

/-- The client after the server's control stream `3` opened. -/
def clientPeer (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (controlSent c n 2) 3 prefixRow

/-- The client after that stream's type: the peer's control stream. -/
def clientTyped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (clientPeer c n) 3 { prefixRow with kind := .control } with peerControl := some 3 }

theorem client_peer_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (client : c.role = .client) :
    Http3Engine.peerOpen c (controlSent c n 2) 3 = clientPeer c n := by
  simp [Http3Engine.peerOpen, client, controlSent, controlOpened, Http3Engine.initial, clientPeer, prefixRow,
    Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem client_typed_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.peerPrefix c (clientPeer c n) 3 0 false = clientTyped c n := by
  simp [Http3Engine.peerPrefix, clientPeer, clientTyped, Http3Engine.putStream, controlSent, controlOpened,
    Http3Engine.initial, prefixRow]

theorem quiet_client_typed (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (clientTyped c n) :=
  let q := quiet_put (quiet_put (quiet_sent c n 2) 3 prefixRow) 3 { prefixRow with kind := .control }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

/-- The client run: after the control stream is open and its type and
SETTINGS are taken, the server's control stream `3` opens and is typed.
The engine ends related to a spec state with both control streams, rows
for both, and nothing queued. -/
theorem client_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s3 s', Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64] s3 ∧
      Rel c s3 (controlOpened c n 2) ∧
      (controlOpened c n 2).lower = [.prefix 2 0, .frame 2 (.settings c.localSettings)] ∧
      Takes s3 [.Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s' ∧
      Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s' ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false]
        (clientTyped c n) ∧
      Rel c s' (clientTyped c n) ∧
      (clientTyped c n).localControl = some 2 ∧ (clientTyped c n).peerControl = some 3 ∧
      (clientTyped c n).streamIds = [2, 3] ∧ (clientTyped c n).lower = [] := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨s3, s4, t3, rel3, t34, t4, _, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started 2#u64
    (by simp [client]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 2
  have pending : (controlSent c n 2).earlyPending = false := by
    simp [controlSent, controlOpened, Http3Engine.initial, early]
  have fresh3 : (controlSent c n 2).streams 3 = none := by simp [controlSent, controlOpened]
  have credit3 : Http3Engine.PeerOpenCredit c (controlSent c n 2) 3 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, client]
    exact Nat.lt_of_lt_of_le (by decide) scalar.1
  have provider3 : Http3Engine.ProviderPeerStream c 3 := by
    simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
      Http3Spec.varintMax, Wire.Varint.max, client]
  have q5 : Quiet (clientPeer c n) := quiet_put q4 3 prefixRow
  have st5 : Http3Engine.Step c (controlSent c n 2) (.peerOpen 3) (clientPeer c n) := by
    rw [← client_peer_eq n client]; exact peer_step q4 (by rw [client_peer_eq n client]; exact q5.closed) (Or.inr pending) provider3 fresh3 credit3
  have un5 : ∀ a', Http3Engine.Step c (controlSent c n 2) (.peerOpen 3) a' → a' = clientPeer c n := by
    rw [← client_peer_eq n client]; exact peer_unique q4 (by rw [client_peer_eq n client]; exact q5)
  obtain ⟨s5, h5, rel5⟩ := take rel4 (ev := .PeerOpen 3#u64) rfl st5 un5
    (fun _ => quiet_bounded q5 _)
  have q6 := quiet_client_typed c n
  have st6 : Http3Engine.Step c (clientPeer c n) (.prefix 3 0 false) (clientTyped c n) := by
    rw [← client_typed_eq n]
    refine Or.inl ⟨q5.closed, ?_, _, _, .core _ (.prefix _ 3 0 false (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
      ⟨prefixRow, ?_, rfl, rfl⟩), Or.inl rfl, ?_⟩
    · simp only [Http3Engine.InputReady, q5.restart]
      exact Or.inr (by simpa [clientPeer, Http3Engine.putStream] using pending)
    · simp [clientPeer, Http3Engine.putStream]
    · rw [client_typed_eq n]; exact (close_quiet q6.closed).symm
  have un6 : ∀ a', Http3Engine.Step c (clientPeer c n) (.prefix 3 0 false) a' → a' = clientTyped c n :=
    quiet_unique q5 q6 (fun m hm => by cases hm; exact client_typed_eq n) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .Prefix 3#u64 0#u64 false) rfl st6 un6
    (fun _ => quiet_bounded q6 _)
  refine ⟨s3, s6, t3, rel3, rfl, takes_append t34 (.cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.nil _))),
    takes_append t4 (.cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.nil _))),
    run_append run4 (.cons _ _ _ _ _ st5 (.cons _ _ _ _ _ st6 (.nil _))), rel6, rfl, rfl, ?_, rfl⟩
  simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened]


/-! ## The server run -/

/-- The server after the client's request stream `0` opened. -/
def serverOpened (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (controlSent c n 3) 0 requestRow

/-- The request row after the client's STOP_SENDING: its sending half is
over. -/
def stoppedRow : Http3Engine.Stream := { requestRow with sendingOpen := false }

/-- After the client's STOP_SENDING on stream `0` with H3_REQUEST_CANCELLED:
the row stops sending and a RESET_STREAM with that code is queued (RFC 9114
section 4.1.1). -/
def serverStopped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (serverOpened c n) 0 stoppedRow with lower := [.reset 0 .requestCancelled] }

/-- After the provider took the RESET_STREAM. -/
def serverRequest (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (serverOpened c n) 0 stoppedRow

theorem peer_cancelled {c : Http3Engine.Config} (server : c.role = .server) :
    Http3Engine.peerCode c requestRow .requestCancelled = .requestCancelled := by
  obtain ⟨e, he, hpc⟩ := peer_code_spec (c := c) server engineRequestRow rfl .RequestCancelled 268#u64 rfl
  have hrow : row engineRequestRow = requestRow := by
    simp [row, kind, requestRow, engineRequestRow, sendingOf]
  rw [hrow] at hpc
  unfold fictionet_engine_http3.peer_code at he
  simp at he
  subst he
  exact hpc

theorem server_stopped_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.receiveStop c (serverOpened c n) 0 .requestCancelled = serverStopped c n := by
  have hpc := peer_cancelled (c := c) server
  have hb : (Http3Engine.Error.requestCancelled == Http3Engine.Error.requestRejected) = false := by decide
  simp [Http3Engine.receiveStop, serverOpened, Http3Engine.putStream, requestRow] at hpc ⊢
  simp [hpc, hb, Http3Engine.emit, server, serverStopped, serverOpened, Http3Engine.putStream, stoppedRow,
    requestRow, controlSent, controlOpened, Http3Engine.initial, Http3Engine.acceptedFloor]

theorem server_request_drained (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    { serverStopped c n with
      lower := (serverStopped c n).lower.drop 1, upper := (serverStopped c n).upper.drop 0 } =
      serverRequest c n := by
  simp [serverStopped, serverRequest, serverOpened, Http3Engine.putStream, controlSent, controlOpened,
    Http3Engine.initial]

theorem stopped_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (serverStopped c n) := by
  have fl := floor.1
  unfold Output.startupCharge at fl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [serverStopped, Output.applicationCharge, Output.Mandatory, Admission.charge]
  · have hd : Output.deferred (serverStopped c n) = 0 := by
      simp [Output.deferred, serverStopped, serverOpened, Http3Engine.putStream, controlSent, controlOpened,
        Http3Engine.initial]
    rw [hd]
    have hm : Output.mandatoryCharge [.reset 0 .requestCancelled] = 1 := rfl
    show Output.mandatoryCharge [.reset 0 .requestCancelled] + 0 ≤ _
    rw [hm]
    omega
  · simp [serverStopped, serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]
  · simp [serverStopped, serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial,
      Http3Engine.outstandingStorage, Output.applicationItems, Output.Mandatory]

/-- After the client's unidirectional stream `2` opened. -/
def serverUni (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (serverRequest c n) 2 prefixRow

/-- After stream `2` ended before its type arrived. -/
def serverEnded (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (serverUni c n) 2 { prefixRow with receivingOpen := false }

/-- After the engine retired stream `2`. -/
def serverRetired (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.retireStream (serverEnded c n) 2

theorem server_request_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.peerOpen c (controlSent c n 3) 0 = serverOpened c n := by
  simp [Http3Engine.peerOpen, server, controlSent, controlOpened, Http3Engine.initial, serverOpened, requestRow,
    Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem server_uni_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.peerOpen c (serverRequest c n) 2 = serverUni c n := by
  simp [Http3Engine.peerOpen, server, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened,
    Http3Engine.initial, serverUni, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max, prefixRow]

theorem server_ended_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.receiveFinish c (serverUni c n) 2 = serverEnded c n := by
  simp [Http3Engine.receiveFinish, Http3Engine.processFinish, serverUni, serverEnded, Http3Engine.putStream,
    prefixRow]

theorem server_retirable {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.Retirable c (serverEnded c n) 2 :=
  ⟨{ prefixRow with receivingOpen := false }, by simp [serverEnded, Http3Engine.putStream], rfl, rfl, rfl,
    by simp [prefixRow], by simp [prefixRow], by simp [prefixRow], Or.inl server,
    by simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened]⟩

/-- The engine's own choice on a service turn after stream `2` ended: retire
it. The control stream is open, no QPACK feedback is owed, and stream `2` is
the first retirable row. -/
theorem server_dispatch {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.dispatch c (serverEnded c n) .service = some (.retireStream 2) := by
  classical
  have cand : Http3Engine.retireCandidate c (serverEnded c n) = some 2 := by
    have ids : (serverEnded c n).streamIds = [3, 0, 2] := by
      simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened]
    unfold Http3Engine.retireCandidate
    rw [ids]
    have r3 : ¬ Http3Engine.Retirable c (serverEnded c n) 3 := by
      rintro ⟨r, hr, _, _, _, hk, _⟩
      simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened] at hr
      subst hr
      exact hk rfl
    have r0 : ¬ Http3Engine.Retirable c (serverEnded c n) 0 := by
      rintro ⟨r, hr, hro, _⟩
      simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened] at hr
      subst hr
      simp [requestRow] at hro
    simp [List.find?, r3, r0, server_retirable n server]
  have push : Http3Engine.retirePushCandidate c (serverEnded c n) = none := by
    unfold Http3Engine.retirePushCandidate
    simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial]
  have gate : ¬ ((serverEnded c n).closed = false ∧ Http3Engine.InputReady c (serverEnded c n) .sendOpportunity ∧
      (((serverEnded c n).opening = none ∧ Http3Engine.nextCritical (serverEnded c n) ≠ none) ∨
        ((serverEnded c n).localDecoder ≠ none ∧ ((serverEnded c n).qpack.feedback ≠ [] ∨
          (serverEnded c n).qpack.reportedReceived < (serverEnded c n).qpack.decoding.insertCount)))) := by
    simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.nextCritical]
  simp only [Http3Engine.dispatch, gate, ↓reduceIte, cand, push]
  simp [serverEnded, serverUni, serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened,
    Http3Engine.initial]

/-- The server run: after the control stream is open and its type and
SETTINGS are taken, the client opens request stream `0` and
unidirectional stream `2`; stream `2` ends before its type arrives; the
engine's service turn picks it (`drive`) and `handle` retires it. The
engine ends related to a spec state with the control row and the request
row, and counts one message. -/
theorem server_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s5 s7 s', Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64, .Stop 0#u64 .RequestCancelled] s5 ∧
      Rel c s5 (serverStopped c n) ∧
      (serverStopped c n).lower = [.reset 0 .requestCancelled] ∧
      (serverStopped c n).streams 0 = some stoppedRow ∧ stoppedRow.sendingOpen = false ∧
      Takes s5 [.Drain 1#u64 0#u64, .PeerOpen 2#u64, .Finish 2#u64] s7 ∧
      Http3.drive s7 .Service = ok (some (.RetireStream 2#u64)) ∧
      Http3.handle s7 (.RetireStream 2#u64) = ok (.Ok (), s') ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .stop 0 .requestCancelled, .drain 1 0, .peerOpen 2, .finish 2, .retireStream 2] (serverRetired c n) ∧
      Rel c s' (serverRetired c n) ∧
      Http3Engine.Retirable c (serverEnded c n) 2 ∧
      (serverRetired c n).streamIds = [3, 0] ∧ (serverRetired c n).streams 0 = some stoppedRow := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨_, s4, _, _, _, t4, _, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started 3#u64
    (by simp [server]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 3
  have qo : Quiet (serverOpened c n) := quiet_put q4 0 requestRow
  have q5 : Quiet (serverRequest c n) := quiet_put qo 0 stoppedRow
  have q6 : Quiet (serverUni c n) := quiet_put q5 2 prefixRow
  have q7 : Quiet (serverEnded c n) := quiet_put q6 2 _
  have q8 : Quiet (serverRetired c n) :=
    ⟨q7.closed, q7.restart, q7.lower, q7.upper, q7.deferred, q7.feedback, q7.outstanding, q7.pushes,
      q7.sentGoaway⟩
  -- the request stream
  have credit0 : Http3Engine.PeerOpenCredit c (controlSent c n 3) 0 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, server]
    exact Nat.lt_of_lt_of_le (by decide) (scalar.2.2.1 server).1
  have sto : Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) (serverOpened c n) := by
    rw [← server_request_eq n server]
    exact peer_step q4 (by rw [server_request_eq n server]; exact qo.closed) (Or.inl server)
      (by simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
        Http3Spec.varintMax, Wire.Varint.max, server])
      (by simp [controlSent, controlOpened]) credit0
  have uno : ∀ a', Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) a' → a' = serverOpened c n := by
    rw [← server_request_eq n server]; exact peer_unique q4 (by rw [server_request_eq n server]; exact qo)
  obtain ⟨so, ho, relo⟩ := take rel4 (ev := .PeerOpen 0#u64) rfl sto uno
    (fun _ => quiet_bounded qo _)
  -- the client's STOP_SENDING on the request stream
  have stS : Http3Engine.Step c (serverOpened c n) (.stop 0 .requestCancelled) (serverStopped c n) := by
    rw [← server_stopped_eq n server]
    refine Or.inl ⟨qo.closed, ?_, _, _, .core _ (.stop _ 0 .requestCancelled ?_ ?_ ?_), Or.inl rfl, ?_⟩
    · simp only [Http3Engine.InputReady, qo.restart]; exact Or.inl server
    · simp [Http3Engine.ProviderStreamId, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
    · unfold Http3Engine.ProviderApplicationError Http3Engine.VarInt
      decide
    · simp [Http3Engine.ProviderSendDirection, server]
    · rw [server_stopped_eq n server]
      exact (close_quiet (n := serverStopped c n) qo.closed).symm
  have unS : ∀ a', Http3Engine.Step c (serverOpened c n) (.stop 0 .requestCancelled) a' →
      a' = serverStopped c n := by
    apply step_unique
    · intro m hm; cases hm; exact server_stopped_eq n server
    · intro added produced
      simp only [serverStopped, qo.lower, List.nil_append] at produced
      subst produced
      intro out hout
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hout
      subst hout
      exact rigid_cancelled
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · exact qo.closed
  obtain ⟨sS, hS, relS⟩ := take relo (ev := .Stop 0#u64 .RequestCancelled) rfl stS
    unS (fun fl => stopped_bounded n fl)
  -- the provider takes the RESET_STREAM
  have st5 : Http3Engine.Step c (serverStopped c n) (.drain 1 0) (serverRequest c n) :=
    Or.inr ⟨1, 0, rfl, by simp [serverStopped], by simp, fun _ hl => by
      simp [serverStopped, serverOpened, Http3Engine.putStream, controlSent, controlOpened] at hl,
      (server_request_drained c n).symm⟩
  have un5 : ∀ a', Http3Engine.Step c (serverStopped c n) (.drain 1 0) a' → a' = serverRequest c n := by
    apply step_unique
    · intro m hm; cases hm; exact server_request_drained c n
    · intro added produced
      have := congrArg List.length produced
      rw [q5.lower] at this
      simp [serverStopped] at this
    · intro _ _ h; cases h
    · intro l u h; cases h; exact server_request_drained c n
    · exact q5.closed
  obtain ⟨s5, h5, rel5⟩ := take relS (ev := .Drain 1#u64 0#u64) rfl st5 un5
    (fun _ => quiet_bounded q5 _)
  -- the unidirectional stream
  have credit2 : Http3Engine.PeerOpenCredit c (serverRequest c n) 2 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, serverRequest, serverOpened, stoppedRow,
      Http3Engine.putStream, controlSent, controlOpened, server]
    exact Nat.lt_of_lt_of_le (by decide) scalar.1
  have st6 : Http3Engine.Step c (serverRequest c n) (.peerOpen 2) (serverUni c n) := by
    rw [← server_uni_eq n server]
    exact peer_step q5 (by rw [server_uni_eq n server]; exact q6.closed) (Or.inl server)
      (by simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
        Http3Spec.varintMax, Wire.Varint.max, server])
      (by simp [serverRequest, serverOpened, stoppedRow, Http3Engine.putStream, controlSent, controlOpened]) credit2
  have un6 : ∀ a', Http3Engine.Step c (serverRequest c n) (.peerOpen 2) a' → a' = serverUni c n := by
    rw [← server_uni_eq n server]; exact peer_unique q5 (by rw [server_uni_eq n server]; exact q6)
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .PeerOpen 2#u64) rfl st6 un6
    (fun _ => quiet_bounded q6 _)
  -- stream 2 ends before its type
  have st7 : Http3Engine.Step c (serverUni c n) (.finish 2) (serverEnded c n) := by
    rw [← server_ended_eq c n]
    refine Or.inl ⟨q6.closed, ?_, _, _, .core _ (.finish _ 2 ?_ ?_), Or.inl rfl, ?_⟩
    · simp only [Http3Engine.InputReady, q6.restart]; exact Or.inl server
    · simp [Http3Engine.ProviderStreamId, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
    · simp [Http3Engine.ProviderReceiveDirection, server]
    · rw [server_ended_eq c n]; exact (close_quiet q7.closed).symm
  have un7 : ∀ a', Http3Engine.Step c (serverUni c n) (.finish 2) a' → a' = serverEnded c n :=
    quiet_unique q6 q7 (fun m hm => by cases hm; exact server_ended_eq c n) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s7, h7, rel7⟩ := take rel6 (ev := .Finish 2#u64) rfl st7 un7 (fun _ => quiet_bounded q7 _)
  -- the service turn retires stream 2
  have st8 : Http3Engine.Step c (serverEnded c n) (.retireStream 2) (serverRetired c n) :=
    Or.inl ⟨q7.closed, by simp [Http3Engine.InputReady, q7.restart], _, _,
      .core _ (.retireStream _ 2 (server_retirable n server)), Or.inl rfl, (close_quiet q8.closed).symm⟩
  obtain ⟨r, hr, hd⟩ := drive_dispatch rel7 (op := .Service) rfl
  cases r with
  | none =>
    exfalso
    simp only [Driven, server_dispatch n server] at hd
    rcases hd with hd | ⟨e, ev, he, _, _, _, why⟩
    · cases hd
    · cases he
      rcases why with no | ⟨a', st, unb⟩
      · exact no ⟨_, st8⟩
      · rw [Http3Engine.Interface.retire_successor st] at unb
        exact unb (quiet_bounded q8 _)
  | some ev =>
    simp only [Driven, server_dispatch n server] at hd
    obtain ⟨e, he, hrel, s', a', hh, st, rel'⟩ := hd
    cases he
    have ha' := Http3Engine.Interface.retire_successor st
    subst ha'
    have isRetire : ∃ x : U64, ev = .RetireStream x ∧ x.val = 2 := by
      cases ev with
      | RetireStream x =>
        simp only [EventRel, Http3Engine.Event.retireStream.injEq] at hrel
        exact ⟨x, rfl, hrel.symm⟩
      | UnknownData w l => obtain ⟨_, _, h⟩ := hrel; cases h
      | DataChunk w l => obtain ⟨_, _, h⟩ := hrel; cases h
      | Frame w f d => obtain ⟨_, _, _, _, h⟩ := hrel; cases h
      | _ => simp only [EventRel] at hrel; cases hrel
    obtain ⟨x, rfl, hxv⟩ := isRetire
    have hx : x = 2#u64 := UScalar.eq_of_val_eq (by simpa using hxv)
    subst hx
    refine ⟨sS, s7, s', takes_append t4 (.cons _ _ _ _ _ ho (.cons _ _ _ _ _ hS (.nil _))), relS, rfl,
      by simp [serverStopped, Http3Engine.putStream],
      rfl, .cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.cons _ _ _ _ _ h7 (.nil _))),
      hr, hh, run_append run4 (.cons _ _ _ _ _ sto (.cons _ _ _ _ _ stS (.cons _ _ _ _ _ st5
        (.cons _ _ _ _ _ st6 (.cons _ _ _ _ _ st7 (.cons _ _ _ _ _ st8 (.nil _))))))), rel',
      server_retirable n server, ?_, ?_⟩
    · simp [serverRetired, Http3Engine.retireStream, Admission.eraseKey, serverEnded, serverUni, serverRequest,
        serverOpened, Http3Engine.putStream, controlSent, controlOpened]
    · simp [serverRetired, Http3Engine.retireStream, Admission.clearAt, serverEnded, serverUni, serverRequest,
        serverOpened, Http3Engine.putStream]


/-! ## Concrete engines -/

/-- The client run on the example client engine of `Witness`. -/
theorem example_client_run : ∃ (s s' : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s' ∧
    Rel Http3Engine.Examples.config s' (clientTyped Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    (clientTyped Http3Engine.Examples.config Http3Engine.Examples.negotiated).peerControl = some 3 := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨_, s', _, _, _, _, t, _, rel, _, peer, _⟩ := client_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl s hs
  exact ⟨s, s', hs, t, rel, peer⟩

/-- An example server: the spec's example settings, room for 100 peer
requests and four local streams, and application capacity 16. -/
def serverConfig : Http3Engine.Config :=
  { Http3Engine.Examples.config with
    role := .server, maxBidirectional := 100, bidirectionalCredit := 100, maximumLocalStreams := 4 }

def exampleServerConfig : fictionet_engine_http3.Config where
  role := .Server
  decoder_required := false
  settings_count := 2#u64
  field_max := 16384#u64
  capacity := { lower := 16#u64, upper := 16386#u64, outstanding := 0#u64, mandatory := 11#u64, lower_items := 16#u64, upper_items := 16#u64 }
  max_bidirectional := 100#u64
  bidirectional_credit := 100#u64
  max_unidirectional := 3#u64
  unidirectional_credit := 1024#u64
  push_wait := 1#u64
  idle_timeout := 1000#u64
  maximum_remembered_pushes := 1#u64
  maximum_unknown_bytes := 1024#u64
  maximum_local_streams := 4#u64
  idempotent_empty := false
  table_capacity_bytes := 0#u64
  blocked_streams_max := 0#u64

theorem exampleServerConfig_rel : ConfigRel exampleServerConfig serverConfig where
  role := rfl
  decoder := by decide
  settings := rfl
  fieldMax := by decide
  maxBidirectional := rfl
  bidirectionalCredit := rfl
  maxUnidirectional := rfl
  unidirectionalCredit := rfl
  pushWait := rfl
  idleTimeout := rfl
  rememberedPushes := rfl
  unknownBytes := rfl
  localStreams := rfl
  idempotent := by simp [Http3Engine.Examples.config, serverConfig, exampleServerConfig]
  table := by decide
  blocked := by decide

/-- `new` returns the example server at the sizes its configuration needs:
110 rows (100 peer requests, 3 peer unidirectional streams, 4 local
streams and the 3 critical streams), 27 commands and 16 notification
slots. -/
theorem example_server_new : ∃ s : Engine 110#usize 27#usize 16#usize,
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := 110#usize) (LOWER := 27#usize) (UPPER := 16#usize)
    exampleServerConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered
  cases o with
  | some s => exact ⟨s, ho⟩
  | none =>
    exfalso
    apply hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ScalarValid, serverConfig, Http3Engine.Examples.config]
    · exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, ?_, ?_, by decide, by decide⟩
      · simp [Output.startupCharge, capacity, exampleServerConfig, serverConfig, Http3Engine.Examples.config]
      · simp only [Output.receiveCharge, capacity, exampleServerConfig]
        decide
      · simp only [Output.receiveItems, capacity, exampleServerConfig]
        decide
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide⟩

/-- The server run on the example server engine. -/
theorem example_server_run : ∃ (s s7 s' : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64, .Stop 0#u64 .RequestCancelled, .Drain 1#u64 0#u64,
      .PeerOpen 2#u64, .Finish 2#u64] s7 ∧
    Http3.drive s7 .Service = ok (some (.RetireStream 2#u64)) ∧
    Http3.handle s7 (.RetireStream 2#u64) = ok (.Ok (), s') ∧
    Rel serverConfig s' (serverRetired serverConfig Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨_, s7, s', t5, _, _, _, _, t7, d, h, _, rel, _, _, _⟩ := server_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  exact ⟨s, s7, s', hs, takes_append t5 t7, d, h, rel⟩

#print axioms client_run
#print axioms server_run
#print axioms example_client_run
#print axioms example_server_run

end Http3EngineRefines
