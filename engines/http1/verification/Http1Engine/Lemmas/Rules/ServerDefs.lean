import Http1Engine.Lemmas.Rules.Code
import Http1Properties.ServerStep

/-! # Server rule invariant definitions and row/log lemmas

Definitions of `Accepted`, `Refused`, `HeadFacts`, `RowOk`, `Live`, `RulesInv`,
`Globals`, named builders for `ServerStepOk`, and row/flag/transfer helpers. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRules

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The log -/

/-- Requests received: the spec's own count (`ServerTraceOk`, its `recvRequest`
clause). -/
def recvCount (log : List ServerEvent) : Nat :=
  (log.filter (fun ev => match ev with | .recvRequest .. => true | _ => false)).length

/-- Final responses sent. -/
def finalCount (log : List ServerEvent) : Nat :=
  (log.filter (fun ev => match ev with
    | .sendResponse _ s _ => !isInformational s
    | _ => false)).length

/-- Request `n` waits for an immediate 100 or final response
(`ServerEvent.continueDue` without its clause on the earlier requests). -/
structure specDueData (ch : Choices) (log : List ServerEvent) (n : Nat) where
  m : Bytes
  v : Version
  fs : List Field
  k : BodyKind
  mem : ServerEvent.recvRequest n m v fs ∈ log
  at_least_11 : v.atLeast11 = true
  expects : hasExpect100 fs
  framing : Framing ch ⟨true, [], 0, fs⟩ (.ok k)
  has_content : contentFollows k
  no_content : ServerEvent.recvContent n ∉ log
  no_100 : ∀ c, ServerEvent.sendResponse n 100 c ∉ log
  unanswered : ¬ ServerEvent.answered log n

abbrev specDue (ch : Choices) (log : List ServerEvent) (n : Nat) : Prop :=
  Nonempty (specDueData ch log n)

/-! ## What a row says -/

/-- The facts of an accepted request head the engine records. -/
structure Accepted (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop where
  error : info.error = none
  work : info.work = connection.Work.Waiting
  sent100 : info.expect.sent100 = false
  connect : info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT"
  safe : info.traits.safe = safeMethodKnown (fun _ => false) m
  modern : info.traits.modern = v.atLeast11
  close : info.close = true ↔ closeRequired ch v fs
  expects : info.expect.expects = true ↔ hasExpect100 fs
  upgrade : info.upgrade = true ↔ hasConnectionOption fs (str "upgrade")
  due : info.expect.continue_due = true ↔
    (v.atLeast11 = true ∧ hasExpect100 fs ∧
      ∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k)

/-- A request head the decoder refused: it is answered with an error and the
connection closes after it. -/
structure Refused (info : connection.Info) : Prop where
  error : info.error.isSome = true
  work : info.work = connection.Work.Waiting
  sent100 : info.expect.sent100 = false
  close : info.close = true
  due : info.expect.continue_due = false

/-- Accepted-head facts kept in a row across its lifetime. -/
structure HeadAccepted (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop where
  connect : info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT"
  safe : info.traits.safe = safeMethodKnown (fun _ => false) m
  modern : info.traits.modern = v.atLeast11
  close : info.error = none → (info.close = true ↔ closeRequired ch v fs)
  expects : info.expect.expects = true ↔ hasExpect100 fs
  upgrade : info.upgrade = true ↔ hasConnectionOption fs (str "upgrade")

/-- Refused-head facts kept in a row across its lifetime. -/
structure HeadRefused (fs : List Field) (info : connection.Info) : Prop where
  empty_fields : fs = []
  has_error : info.error.isSome = true
  waiting : info.work = connection.Work.Waiting
  no_due : info.expect.continue_due = false

/-- The facts of a request head the engine records at `recvRequest`. -/
def HeadFacts (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop :=
  HeadAccepted ch m v fs info ∨ HeadRefused fs info

/-- Membership and recorded head facts for pending request `n`. -/
structure RowRecvData (ch : Choices) (log : List ServerEvent) (n : Nat)
    (info : connection.Info) where
  m : Bytes
  v : Version
  fs : List Field
  mem : ServerEvent.recvRequest n m v fs ∈ log
  head : HeadFacts ch m v fs info

abbrev RowRecv (ch : Choices) (log : List ServerEvent) (n : Nat)
    (info : connection.Info) : Prop :=
  Nonempty (RowRecvData ch log n info)

/-- What row `info` says about pending request `n` of `log`. -/
structure RowOk (ch : Choices) (log : List ServerEvent) (n : Nat) (info : connection.Info) :
    Prop where
  recv : RowRecv ch log n info
  errorClose : info.error.isSome = true → info.close = true
  due : info.error = none → (info.expect.continue_due = true ↔ specDue ch log n)
  waiting : info.work = connection.Work.Waiting →
    ServerEvent.process n ∉ log ∧ ServerEvent.finishProcessing n ∉ log
  running : info.work = connection.Work.Running →
    ServerEvent.process n ∈ log ∧ ServerEvent.finishProcessing n ∉ log
  finished : info.work = connection.Work.Finished →
    ServerEvent.process n ∈ log ∧ ServerEvent.finishProcessing n ∈ log
  sent100 : info.expect.sent100 = true ↔ ∃ c, ServerEvent.sendResponse n 100 c ∈ log
  interims : ∀ s c, ServerEvent.sendResponse n s c ∈ log → isInformational s = true ∧ s ≠ 101

/-! ## The invariant -/

/-- While HTTP/1.1 goes on (no `close` yet): the pending requests and their
rows. -/
structure Live {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) : Prop where
  count : recvCount log = finalCount log + r.pending.val
  first : r.first.val = finalCount log % 2 ^ 64
  next : r.next_number.val = recvCount log % 2 ^ 64
  rows : ∀ k < r.pending.val, ∃ info, rowAt r k = some info ∧
    RowOk ch log (finalCount log + k) info
  errors : r.errors.val = ((List.range r.pending.val).filter fun k =>
    match rowAt r k with | some info => info.error.isSome | none => false).length
  unrepeatable : r.unrepeatable.val = ((List.range r.pending.val).filter fun k =>
    match rowAt r k with | some info => !info.traits.idempotent | none => false).length
  answered : ∀ j, ServerEvent.answered log j ↔ j < finalCount log
  /-- A request after which the connection closes is the last one read. -/
  lastClose : ∀ k < r.pending.val, ∀ info, rowAt r k = some info → info.close = true →
    r.stop_requests = true ∧ k + 1 = r.pending.val
  /-- A request that waits for 100 (Continue) is the last one read. -/
  lastDue : ∀ k < r.pending.val, specDue ch log (finalCount log + k) → k + 1 = r.pending.val

/-- No response that ends HTTP/1.1 on the connection was sent. -/
def NoEnd (ch : Choices) (log : List ServerEvent) : Prop :=
  ∀ i s c, ServerEvent.sendResponse i s c ∈ log →
    ¬ (ServerEvent.closesAfter ch log i s c ∨ ServerEvent.switchesAt log i s)

/-- The rule state `r` is the state for the events `log`. -/
structure RulesInv {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) : Prop where
  pos : 0 < P.val
  start : r.start.val < P.val
  pend : r.pending.val ≤ P.val
  live : ServerEvent.close ∉ log → Live ch r log
  recvLt : ∀ j m v fs, ServerEvent.recvRequest j m v fs ∈ log → j < recvCount log
  unique : ∀ j m v fs m' v' fs', ServerEvent.recvRequest j m v fs ∈ log →
    ServerEvent.recvRequest j m' v' fs' ∈ log → m = m' ∧ v = v' ∧ fs = fs'
  sentRecv : ∀ j s c, ServerEvent.sendResponse j s c ∈ log → j < recvCount log
  procRecv : ∀ j, ServerEvent.process j ∈ log → j < recvCount log
  finishProc : ∀ j, ServerEvent.finishProcessing j ∈ log → ServerEvent.process j ∈ log
  contentRecv : ∀ j, ServerEvent.recvContent j ∈ log → j < recvCount log
  /-- Stopping processing stops reading. -/
  procReq : r.stop_processing = true → r.stop_requests = true
  /-- Until processing stops, nothing ended the connection. -/
  open_ : r.stop_processing = false → ServerEvent.close ∉ log ∧ NoEnd ch log

/-! ## Named builders for `ServerStepOk` -/

/-- Named fields for the `sendResponse` clause of `ServerStepOk`. -/
structure OpenSendSpec (log : List ServerEvent) (i s : Nat) : Prop where
  received : ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ log
  unanswered : ¬ ServerEvent.answered log i
  earlier_answered : ∀ j, j < i → ∃ s' c', ServerEvent.sendResponse j s' c' ∈ log ∧
    isInformational s' = false
  modern_interim : isInformational s = true →
    ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ log → v ≠ http10
  upgrade_100 : s = 101 → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ log →
    countOf fs (str "Upgrade") > 0 → hasExpect100 fs →
    ∃ c', ServerEvent.sendResponse i 100 c' ∈ log

/-- Named fields for the `process` clause of `ServerStepOk`. -/
structure OpenProcessSpec (log : List ServerEvent) (i : Nat) : Prop where
  received : ∃ m v fs, ServerEvent.recvRequest i m v fs ∈ log
  not_started : ServerEvent.process i ∉ log
  unanswered : ¬ ServerEvent.answered log i
  no_earlier_close : ∀ j, j < i → ¬ ServerEvent.reqCloses log j
  safe_concurrent : ∀ j, ServerEvent.processing log j →
    ∀ k m, (k = j ∨ k = i) → ServerEvent.methodOf log k m →
      safeMethodKnown (fun _ => false) m = true

/-- Named fields for `ServerStepOk` directly. -/
structure ServerStepSpec (ch : Choices) (log : List ServerEvent) (e : ServerEvent) : Prop where
  after_close : ServerEvent.close ∈ log → e = .peerClosed ∧ ServerEvent.peerClosed ∉ log
  after_switch : (∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧
    ServerEvent.switchesAt log i s) → e = .close
  on_send : ∀ i s c, e = .sendResponse i s c →
    OpenSendSpec log i s ∧ ¬ ServerEvent.switchedBefore log i
  on_recv : ∀ j m v fs, e = .recvRequest j m v fs →
    j = recvCount log ∧ ¬ ServerEvent.switchedBefore log j
  on_process : ∀ i, e = .process i →
    OpenProcessSpec log i ∧
    (∀ j s, ¬ ServerEvent.sendResponse j s true ∈ log) ∧
    ¬ ServerEvent.switchedBefore log i
  on_finish : ∀ i, e = .finishProcessing i →
    ServerEvent.process i ∈ log ∧ ServerEvent.finishProcessing i ∉ log
  after_closeDue : ServerEvent.closeDue ch log → e = .close ∨ e = .peerClosed
  after_continueDue : ∀ i, ServerEvent.continueDue ch log i →
    (∃ s c, e = .sendResponse i s c ∧ (s = 100 ∨ isInformational s = false)) ∨
    e = .process i ∨ e = .finishProcessing i ∨ e = .recvContent i ∨
    (∃ j m v fs, e = .recvRequest j m v fs) ∨ e = .close ∨ e = .peerClosed

theorem ServerStepSpec.to_stepOk {ch : Choices} {log : List ServerEvent} {e : ServerEvent}
    (h : ServerStepSpec ch log e) : ServerStepOk ch true (fun _ => false) log e := by
  constructor; · exact h.after_close
  constructor; · exact h.after_switch
  constructor
  · intro i s c he
    obtain ⟨hs, hnsw⟩ := h.on_send i s c he
    constructor; · exact hs.received
    constructor; · exact hs.unanswered
    constructor; · exact hs.earlier_answered
    constructor; · exact hs.modern_interim
    constructor; · intro _; exact hs.unanswered
    constructor; · intro hf; cases hf
    constructor; · exact hs.upgrade_100
    · exact hnsw
  constructor; · exact h.on_recv
  constructor
  · intro i he
    obtain ⟨hp, hns, hnsw⟩ := h.on_process i he
    constructor; · exact hp.received
    constructor; · exact hp.not_started
    constructor; · exact hp.unanswered
    constructor; · exact hp.no_earlier_close
    constructor; · exact hns
    constructor; · exact hnsw
    · exact hp.safe_concurrent
  constructor; · exact h.on_finish
  constructor; · exact h.after_closeDue
  · exact h.after_continueDue

/-! ## The log, one event later -/

section Lemmas

variable {ch : Choices}

theorem mem_snoc {x e : ServerEvent} {log : List ServerEvent} :
    x ∈ log ++ [e] ↔ x ∈ log ∨ x = e := by
  simp

theorem recvCount_append (a b : List ServerEvent) :
    recvCount (a ++ b) = recvCount a + recvCount b := by
  simp [recvCount, List.filter_append]

theorem finalCount_append (a b : List ServerEvent) :
    finalCount (a ++ b) = finalCount a + finalCount b := by
  simp [finalCount, List.filter_append]

theorem finalCount_interim {i s : Nat} {c : Bool} (h : isInformational s = true) :
    finalCount [.sendResponse i s c] = 0 := by
  simp [finalCount, h]

theorem finalCount_final {i s : Nat} {c : Bool} (h : isInformational s = false) :
    finalCount [.sendResponse i s c] = 1 := by
  simp [finalCount, h]

theorem answered_snoc (log : List ServerEvent) (e : ServerEvent) (j : Nat) :
    ServerEvent.answered (log ++ [e]) j ↔
      ServerEvent.answered log j ∨ ∃ s c, e = .sendResponse j s c ∧ isInformational s = false := by
  unfold ServerEvent.answered
  constructor
  · rintro ⟨s, c, hm, hi⟩
    rcases mem_snoc.mp hm with hm | hm
    · exact Or.inl ⟨s, c, hm, hi⟩
    · exact Or.inr ⟨s, c, hm.symm, hi⟩
  · rintro (⟨s, c, hm, hi⟩ | ⟨s, c, rfl, hi⟩)
    · exact ⟨s, c, List.mem_append_left _ hm, hi⟩
    · exact ⟨s, c, by simp, hi⟩

/-- Named view of `ServerEvent.continueDue ch log i`. -/
structure ContinueDueView (ch : Choices) (log : List ServerEvent) (i : Nat) : Prop where
  due : specDue ch log i
  prior_answered : ∀ j < i, ServerEvent.answered log j

theorem ContinueDueView.of_continueDue {log : List ServerEvent} {i : Nat}
    (h : ServerEvent.continueDue ch log i) : ContinueDueView ch log i := by
  revert h
  simp only [ServerEvent.continueDue, forall_exists_index, and_imp]
  intro m v fs k hm h11 hexp hfr hhas hnc h100 hna hall
  exact {
    due := ⟨{
      m := m, v := v, fs := fs, k := k, mem := hm, at_least_11 := h11
      expects := hexp, framing := hfr, has_content := hhas
      no_content := hnc, no_100 := h100, unanswered := hna
    }⟩
    prior_answered := hall
  }

theorem specDue_snoc_mono {log : List ServerEvent} {e : ServerEvent} {n : Nat}
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (hd : specDue ch (log ++ [e]) n) :
    specDue ch log n := by
  obtain ⟨hd⟩ := hd
  exact ⟨{
    m := hd.m
    v := hd.v
    fs := hd.fs
    k := hd.k
    mem := by
      rcases mem_snoc.mp hd.mem with hm | hm
      · exact hm
      · exact absurd hm.symm (h1 hd.m hd.v hd.fs)
    at_least_11 := hd.at_least_11
    expects := hd.expects
    framing := hd.framing
    has_content := hd.has_content
    no_content := fun h => hd.no_content (List.mem_append_left _ h)
    no_100 := fun c h => hd.no_100 c (List.mem_append_left _ h)
    unanswered := fun h => hd.unanswered ((answered_snoc _ _ _).mpr (Or.inl h))
  }⟩

theorem specDue_snoc_iff {log : List ServerEvent} {e : ServerEvent} {n : Nat}
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (h2 : e ≠ .recvContent n)
    (h3 : ∀ c, e ≠ .sendResponse n 100 c)
    (h4 : ¬ ∃ s c, e = .sendResponse n s c ∧ isInformational s = false) :
    specDue ch (log ++ [e]) n ↔ specDue ch log n := by
  refine ⟨specDue_snoc_mono h1, fun ⟨hd⟩ => ⟨{
    m := hd.m, v := hd.v, fs := hd.fs, k := hd.k
    mem := List.mem_append_left _ hd.mem
    at_least_11 := hd.at_least_11, expects := hd.expects, framing := hd.framing
    has_content := hd.has_content
    no_content := fun h => by rcases mem_snoc.mp h with h | h; exact hd.no_content h; exact h2 h.symm
    no_100 := fun c h => by rcases mem_snoc.mp h with h | h; exact hd.no_100 c h; exact h3 c h.symm
    unanswered := fun h => by rcases (answered_snoc _ _ _).mp h with h | h; exact hd.unanswered h; exact h4 h
  }⟩⟩

theorem continueDue_specDue {log : List ServerEvent} {i : Nat}
    (h : ServerEvent.continueDue ch log i) : specDue ch log i :=
  (ContinueDueView.of_continueDue h).due

theorem recv_snoc_iff {log : List ServerEvent} {e : ServerEvent} {i : Nat}
    (h : ∀ m v fs, e ≠ .recvRequest i m v fs) (m : Bytes) (v : Version) (fs : List Field) :
    ServerEvent.recvRequest i m v fs ∈ log ++ [e] ↔ ServerEvent.recvRequest i m v fs ∈ log := by
  constructor
  · intro hm
    rcases mem_snoc.mp hm with hm | hm
    · exact hm
    · exact absurd hm.symm (h m v fs)
  · exact fun hm => List.mem_append_left _ hm

theorem closesAfter_snoc_iff {log : List ServerEvent} {e : ServerEvent} {i s : Nat} {c : Bool}
    (h : ∀ m v fs, e ≠ .recvRequest i m v fs) :
    ServerEvent.closesAfter ch (log ++ [e]) i s c ↔ ServerEvent.closesAfter ch log i s c := by
  unfold ServerEvent.closesAfter ServerEvent.reqCloses ServerEvent.reqMustClose
  simp only [recv_snoc_iff h]

theorem switchesAt_snoc_iff {log : List ServerEvent} {e : ServerEvent} {i s : Nat}
    (h : ∀ m v fs, e ≠ .recvRequest i m v fs) :
    ServerEvent.switchesAt (log ++ [e]) i s ↔ ServerEvent.switchesAt log i s := by
  unfold ServerEvent.switchesAt
  simp only [recv_snoc_iff h]

theorem noEnd_snoc {log : List ServerEvent} {e : ServerEvent} (hno : NoEnd ch log)
    (hnew : ∀ i s c, e = .sendResponse i s c →
      ¬ (ServerEvent.closesAfter ch (log ++ [e]) i s c ∨ ServerEvent.switchesAt (log ++ [e]) i s))
    (hold : ∀ i s c, ServerEvent.sendResponse i s c ∈ log → ∀ m v fs, e ≠ .recvRequest i m v fs) :
    NoEnd ch (log ++ [e]) := by
  intro i s c hm hc
  rcases mem_snoc.mp hm with hm | hm
  · rw [closesAfter_snoc_iff (hold i s c hm), switchesAt_snoc_iff (hold i s c hm)] at hc
    exact hno i s c hm hc
  · exact hnew i s c hm.symm hc

/-- An event that is no request, response or close keeps `NoEnd`. -/
theorem noEnd_snoc_quiet {log : List ServerEvent} {e : ServerEvent} (hno : NoEnd ch log)
    (hr : ∀ j m v fs, e ≠ .recvRequest j m v fs) (hs : ∀ j s c, e ≠ .sendResponse j s c) :
    NoEnd ch (log ++ [e]) :=
  noEnd_snoc hno (fun i s c he => absurd he (hs i s c)) (fun i _ _ _ m v fs => hr i m v fs)

theorem switchedBefore_of_noEnd {log : List ServerEvent} (hno : NoEnd ch log) (i : Nat) :
    ¬ ServerEvent.switchedBefore log i := by
  unfold ServerEvent.switchedBefore
  simp only [not_exists, not_and]
  intro j s c _ hm hsw
  exact hno j s c hm (Or.inr hsw)

/-- `ServerStepOk` for an event while HTTP/1.1 goes on. -/
theorem stepOk_open {log : List ServerEvent} {e : ServerEvent}
    (hc : ServerEvent.close ∉ log) (hno : NoEnd ch log)
    (h3 : ∀ i s c, e = .sendResponse i s c → OpenSendSpec log i s)
    (h4 : ∀ j m v fs, e = .recvRequest j m v fs → j = recvCount log)
    (h5 : ∀ i, e = .process i → OpenProcessSpec log i)
    (h6 : ∀ i, e = .finishProcessing i → ServerEvent.process i ∈ log ∧
      ServerEvent.finishProcessing i ∉ log)
    (h8 : ∀ i, ServerEvent.continueDue ch log i →
      (∃ s c, e = .sendResponse i s c ∧ (s = 100 ∨ isInformational s = false)) ∨
      e = .process i ∨ e = .finishProcessing i ∨ e = .recvContent i ∨
      (∃ j m v fs, e = .recvRequest j m v fs) ∨ e = .close ∨ e = .peerClosed) :
    ServerStepOk ch true (fun _ => false) log e :=
  ServerStepSpec.to_stepOk {
    after_close := fun h => absurd h hc
    after_switch := by
      simp only [forall_exists_index, and_imp]
      intro i s c hm hsw
      exact absurd (Or.inr hsw) (hno i s c hm)
    on_send := fun i s c he => ⟨h3 i s c he, switchedBefore_of_noEnd hno i⟩
    on_recv := fun j m v fs he => ⟨h4 j m v fs he, switchedBefore_of_noEnd hno j⟩
    on_process := fun i he => ⟨h5 i he,
      fun j s hm => hno j s true hm (by simp [ServerEvent.closesAfter]),
      switchedBefore_of_noEnd hno i⟩
    on_finish := h6
    after_closeDue := by
      simp only [ServerEvent.closeDue, forall_exists_index, and_imp]
      intro i s c hm hcl
      exact absurd (Or.inl hcl) (hno i s c hm)
    after_continueDue := h8
  }

/-- The server's close, while it has not closed. -/
theorem close_step {log : List ServerEvent} (hc : ServerEvent.close ∉ log) :
    ServerStepOk ch true (fun _ => false) log .close :=
  ServerStepSpec.to_stepOk {
    after_close := fun h => absurd h hc
    after_switch := fun _ => rfl
    on_send := fun _ _ _ he => by cases he
    on_recv := fun _ _ _ _ he => by cases he
    on_process := fun _ he => by cases he
    on_finish := fun _ he => by cases he
    after_closeDue := fun _ => Or.inl rfl
    after_continueDue := fun _ _ => by simp
  }

/-! ## Rows -/

theorem mem_snoc_ne {x e : ServerEvent} {log : List ServerEvent} (h : x ∈ log ++ [e])
    (hne : x ≠ e) : x ∈ log := by
  rcases mem_snoc.mp h with h | h
  · exact h
  · exact absurd h hne

/-- A row's facts after an event about another request. -/
theorem RowOk.snoc {log : List ServerEvent} {e : ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info)
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (h2 : e ≠ .process n)
    (h3 : e ≠ .finishProcessing n) (h4 : ∀ s c, e ≠ .sendResponse n s c)
    (h5 : e ≠ .recvContent n) : RowOk ch (log ++ [e]) n info where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{ m := hr.m, v := hr.v, fs := hr.fs,
             mem := List.mem_append_left _ hr.mem, head := hr.head }⟩
  errorClose := h.errorClose
  due he := by
    rw [specDue_snoc_iff h1 h5 (fun c => h4 100 c) (fun ⟨s, c, hh, _⟩ => h4 s c hh)]
    exact h.due he
  waiting hw := by
    obtain ⟨a, b⟩ := h.waiting hw
    exact ⟨fun hx => a (mem_snoc_ne hx (Ne.symm h2)), fun hx => b (mem_snoc_ne hx (Ne.symm h3))⟩
  running hw := by
    obtain ⟨a, b⟩ := h.running hw
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (Ne.symm h3))⟩
  finished hw := by
    obtain ⟨a, b⟩ := h.finished hw
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  sent100 := by
    rw [h.sent100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (Ne.symm (h4 100 c))⟩⟩
  interims s c hc := h.interims s c (mem_snoc_ne hc (Ne.symm (h4 s c)))

/-- `HeadFacts` of a row whose request facts did not change. -/
theorem HeadFacts.mod {m : Bytes} {v : Version} {fs : List Field} {info info' : connection.Info}
    (h : HeadFacts ch m v fs info) (ha : info'.asked = info.asked)
    (ht : info'.traits = info.traits) (hex : info'.expect.expects = info.expect.expects)
    (hup : info'.upgrade = info.upgrade) (herr : info'.error = info.error)
    (hcl : info'.close = info.close)
    (hcd : info'.expect.continue_due = true → info.expect.continue_due = true)
    (hw : info.work = .Waiting → info.error.isSome = true → info'.work = .Waiting) :
    HeadFacts ch m v fs info' := by
  rcases h with hacc | href
  · exact Or.inl {
      connect := by rw [ha]; exact hacc.connect
      safe := by rw [ht]; exact hacc.safe
      modern := by rw [ht]; exact hacc.modern
      close := fun he => by rw [hcl]; exact hacc.close (by rw [← herr]; exact he)
      expects := by rw [hex]; exact hacc.expects
      upgrade := by rw [hup]; exact hacc.upgrade
    }
  · refine Or.inr {
      empty_fields := href.empty_fields
      has_error := by rw [herr]; exact href.has_error
      waiting := hw href.waiting href.has_error
      no_due := ?_
    }
    cases e : info'.expect.continue_due
    · rfl
    · have hnd := href.no_due; rw [hcd e] at hnd; exact hnd

theorem HeadFacts.left_of_none {m : Bytes} {v : Version} {fs : List Field} {info : connection.Info}
    (h : HeadFacts ch m v fs info) (he : info.error = none) :
    HeadAccepted ch m v fs info := by
  rcases h with hacc | href
  · exact hacc
  · have h2 := href.has_error; rw [he] at h2; cases h2

/-- A request with "close" closes the connection after it. -/
theorem closeRequired_of_close {v : Version} {fs : List Field}
    (h : hasConnectionOption fs (str "close")) : closeRequired ch v fs :=
  Or.inr (fun hp => hp.1 h)

/-! ## The invariant under the stop flags -/

theorem Live.flags {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) (sr sp : Bool) (h : r.stop_requests = true → sr = true) :
    Live ch { r with stop_requests := sr, stop_processing := sp } log where
  count := L.count
  first := L.first
  next := L.next
  rows := L.rows
  errors := L.errors
  unrepeatable := L.unrepeatable
  answered := L.answered
  lastClose k hk info hr hc :=
    ⟨h (L.lastClose k hk info hr hc).1, (L.lastClose k hk info hr hc).2⟩
  lastDue := L.lastDue

theorem RulesInv.flags {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (sr sp : Bool)
    (h1 : r.stop_requests = true → sr = true) (h2 : sp = true → sr = true)
    (h3 : sp = false → r.stop_processing = false) :
    RulesInv ch { r with stop_requests := sr, stop_processing := sp } log where
  pos := hI.pos
  start := hI.start
  pend := hI.pend
  live hc := (hI.live hc).flags sr sp h1
  recvLt := hI.recvLt
  unique := hI.unique
  sentRecv := hI.sentRecv
  procRecv := hI.procRecv
  finishProc := hI.finishProc
  contentRecv := hI.contentRecv
  procReq := h2
  open_ hs := hI.open_ (h3 hs)

/-! ## The parts of the invariant about the log alone -/

/-- The facts of `RulesInv` about the log alone. -/
structure Globals (log : List ServerEvent) : Prop where
  recvLt : ∀ j m v fs, ServerEvent.recvRequest j m v fs ∈ log → j < recvCount log
  unique : ∀ j m v fs m' v' fs', ServerEvent.recvRequest j m v fs ∈ log →
    ServerEvent.recvRequest j m' v' fs' ∈ log → m = m' ∧ v = v' ∧ fs = fs'
  sentRecv : ∀ j s c, ServerEvent.sendResponse j s c ∈ log → j < recvCount log
  procRecv : ∀ j, ServerEvent.process j ∈ log → j < recvCount log
  finishProc : ∀ j, ServerEvent.finishProcessing j ∈ log → ServerEvent.process j ∈ log
  contentRecv : ∀ j, ServerEvent.recvContent j ∈ log → j < recvCount log

theorem RulesInv.globals {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) : Globals log where
  recvLt := hI.recvLt
  unique := hI.unique
  sentRecv := hI.sentRecv
  procRecv := hI.procRecv
  finishProc := hI.finishProc
  contentRecv := hI.contentRecv

theorem RulesInv.ofGlobals {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (pos : 0 < P.val) (start : r.start.val < P.val) (pend : r.pending.val ≤ P.val)
    (live : ServerEvent.close ∉ log → Live ch r log) (g : Globals log)
    (procReq : r.stop_processing = true → r.stop_requests = true)
    (open_ : r.stop_processing = false → ServerEvent.close ∉ log ∧ NoEnd ch log) :
    RulesInv ch r log where
  pos := pos
  start := start
  pend := pend
  live := live
  recvLt := g.recvLt
  unique := g.unique
  sentRecv := g.sentRecv
  procRecv := g.procRecv
  finishProc := g.finishProc
  contentRecv := g.contentRecv
  procReq := procReq
  open_ := open_

theorem recvCount_quiet {e : ServerEvent} (h : ∀ j m v fs, e ≠ .recvRequest j m v fs) :
    recvCount [e] = 0 := by
  cases e with
  | recvRequest j m v fs => exact absurd rfl (h j m v fs)
  | _ => rfl

/-- The log facts after an event that is no request head. -/
theorem Globals.snoc {log : List ServerEvent} {e : ServerEvent} (g : Globals log)
    (hr : ∀ j m v fs, e ≠ .recvRequest j m v fs)
    (hs : ∀ j s c, e = .sendResponse j s c → j < recvCount log)
    (hp : ∀ j, e = .process j → j < recvCount log)
    (hf : ∀ j, e = .finishProcessing j → ServerEvent.process j ∈ log)
    (hc : ∀ j, e = .recvContent j → j < recvCount log) : Globals (log ++ [e]) := by
  have hrc : recvCount (log ++ [e]) = recvCount log := by
    rw [recvCount_append, recvCount_quiet hr]; rfl
  exact {
    recvLt := fun j m v fs hm => by
      rw [hrc]; exact g.recvLt j m v fs (mem_snoc_ne hm (Ne.symm (hr j m v fs)))
    unique := fun j m v fs m' v' fs' h1 h2 =>
      g.unique j m v fs m' v' fs' (mem_snoc_ne h1 (Ne.symm (hr j m v fs)))
        (mem_snoc_ne h2 (Ne.symm (hr j m' v' fs')))
    sentRecv := fun j s c hm => by
      rw [hrc]
      rcases mem_snoc.mp hm with hm | hm
      · exact g.sentRecv j s c hm
      · exact hs j s c hm.symm
    procRecv := fun j hm => by
      rw [hrc]
      rcases mem_snoc.mp hm with hm | hm
      · exact g.procRecv j hm
      · exact hp j hm.symm
    finishProc := fun j hm => by
      rcases mem_snoc.mp hm with hm | hm
      · exact List.mem_append_left _ (g.finishProc j hm)
      · exact List.mem_append_left _ (hf j hm.symm)
    contentRecv := fun j hm => by
      rw [hrc]
      rcases mem_snoc.mp hm with hm | hm
      · exact g.contentRecv j hm
      · exact hc j hm.symm
  }

/-! ## Pending requests -/

theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by
  have := x.hBounds; simpa using this

/-- Until processing stops, HTTP/1.1 goes on. -/
theorem RulesInv.opened {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hsp : r.stop_processing = false) :
    ServerEvent.close ∉ log ∧ NoEnd ch log ∧ Live ch r log :=
  ⟨(hI.open_ hsp).1, (hI.open_ hsp).2, hI.live (hI.open_ hsp).1⟩

/-- A received request without its final response is pending. -/
theorem pending_of {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) {j : Nat} (hr : j < recvCount log) (hna : ¬ ServerEvent.answered log j) :
    finalCount log ≤ j ∧ j - finalCount log < r.pending.val := by
  have h1 : finalCount log ≤ j := by
    by_contra h; exact hna ((L.answered j).mpr (by omega))
  have := L.count
  omega

/-- The request owed an immediate answer is the oldest pending one and the
only one. -/
theorem continueDue_oldest {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (L : Live ch r log) {i : Nat}
    (h : ServerEvent.continueDue ch log i) : i = finalCount log ∧ r.pending.val = 1 := by
  have hd := continueDue_specDue h
  have hv := ContinueDueView.of_continueDue h
  obtain ⟨hdv⟩ := hv.due
  have hi1 := hI.recvLt i hdv.m hdv.v hdv.fs hdv.mem
  obtain ⟨hge, hlt⟩ := pending_of L hi1 hdv.unanswered
  have heq : i = finalCount log := by
    by_contra hne
    have := hv.prior_answered (finalCount log) (by omega)
    exact absurd ((L.answered _).mp this) (Nat.lt_irrefl _)
  subst heq
  refine ⟨rfl, ?_⟩
  have := L.lastDue 0 (by omega) (by rw [Nat.add_zero]; exact hd)
  omega

theorem offOf_eq {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) (n : U64) (k : Nat) (hk : k < r.pending.val)
    (hn : n.val = (finalCount log + k) % 2 ^ 64) : offOf r n = k := by
  unfold offOf
  exact off_of_num _ _ _ _ L.first hn (by have := usize_lt r.pending; omega)

theorem offOf_num {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) (n : U64) : (finalCount log + offOf r n) % 2 ^ 64 = n.val := by
  unfold offOf
  exact num_of_off _ _ _ L.first (u64_lt n)

/-- Whether pending row `k` has an error to answer. -/
def errF {P : Usize} (r : connection.Rules P) (k : Nat) : Bool :=
  match rowAt r k with | some info => info.error.isSome | none => false

/-- Whether pending row `k`'s method is not idempotent. -/
def idemF {P : Usize} (r : connection.Rules P) (k : Nat) : Bool :=
  match rowAt r k with | some info => !info.traits.idempotent | none => false

theorem Live.errors' {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) : r.errors.val = cnt r.pending.val (errF r) := L.errors

theorem Live.unrepeatable' {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) : r.unrepeatable.val = cnt r.pending.val (idemF r) := L.unrepeatable

/-- Per-row correspondence for `Live.transfer`. -/
structure RowTransfer {P : Usize} (ch : Choices) (r r' : connection.Rules P)
    (log log' : List ServerEvent) (k : Nat) (info info' : connection.Info) : Prop where
  old_row : rowAt r k = some info
  new_row : rowAt r' k = some info'
  error : info'.error = info.error
  traits : info'.traits = info.traits
  close : info'.close = info.close
  row_ok : RowOk ch log' (finalCount log + k) info'

/-- `Live` after a step that keeps the pending requests and the numbers. -/
theorem Live.transfer {P : Usize} {r r' : connection.Rules P} {log log' : List ServerEvent}
    (L : Live ch r log)
    (hrc : recvCount log' = recvCount log) (hfc : finalCount log' = finalCount log)
    (hp : r'.pending = r.pending) (hf : r'.first = r.first) (hn : r'.next_number = r.next_number)
    (he : r'.errors = r.errors) (hu : r'.unrepeatable = r.unrepeatable)
    (hsr : r.stop_requests = true → r'.stop_requests = true)
    (hrows : ∀ k < r.pending.val, ∃ info info', RowTransfer ch r r' log log' k info info')
    (hans : ∀ j, ServerEvent.answered log' j ↔ ServerEvent.answered log j)
    (hdue : ∀ n, specDue ch log' n → specDue ch log n) : Live ch r' log' where
  count := by rw [hrc, hfc, hp]; exact L.count
  first := by rw [hfc, hf]; exact L.first
  next := by rw [hrc, hn]; exact L.next
  rows k hk := by
    rw [hp] at hk
    obtain ⟨info, info', htr⟩ := hrows k hk
    exact ⟨info', htr.new_row, by rw [hfc]; exact htr.row_ok⟩
  errors := by
    show r'.errors.val = cnt r'.pending.val (errF r')
    rw [he, hp, L.errors']
    apply cnt_congr
    intro k hk
    obtain ⟨info, info', htr⟩ := hrows k hk
    simp only [errF, htr.old_row, htr.new_row, htr.error]
  unrepeatable := by
    show r'.unrepeatable.val = cnt r'.pending.val (idemF r')
    rw [hu, hp, L.unrepeatable']
    apply cnt_congr
    intro k hk
    obtain ⟨info, info', htr⟩ := hrows k hk
    simp only [idemF, htr.old_row, htr.new_row, htr.traits]
  answered j := by rw [hans, hfc]; exact L.answered j
  lastClose k hk inf hr hc := by
    rw [hp] at hk ⊢
    obtain ⟨info, info', htr⟩ := hrows k hk
    rw [htr.new_row] at hr
    cases hr
    obtain ⟨a, b⟩ := L.lastClose k hk info htr.old_row (by rw [← htr.close]; exact hc)
    exact ⟨hsr a, b⟩
  lastDue k hk hd := by
    rw [hp] at hk ⊢
    rw [hfc] at hd
    exact L.lastDue k hk (hdue _ hd)

/-- A row whose content arrived: only its due 100 changed. -/
structure SameButDue (info info' : connection.Info) : Prop where
  asked : info'.asked = info.asked
  close : info'.close = info.close
  work : info'.work = info.work
  upgrade : info'.upgrade = info.upgrade
  error : info'.error = info.error
  traits : info'.traits = info.traits
  sent100 : info'.expect.sent100 = info.expect.sent100
  expects : info'.expect.expects = info.expect.expects
  continue_due : info'.expect.continue_due = false

theorem RowOk.content {log : List ServerEvent} {n : Nat} {info info' : connection.Info}
    (h : RowOk ch log n info) (hs : SameButDue info info') :
    RowOk ch (log ++ [.recvContent n]) n info' where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{
      m := hr.m, v := hr.v, fs := hr.fs
      mem := List.mem_append_left _ hr.mem
      head := hr.head.mod hs.asked hs.traits hs.expects hs.upgrade hs.error hs.close
        (fun e => by rw [hs.continue_due] at e; cases e) (fun _ _ => by rwa [hs.work])
    }⟩
  errorClose := by rw [hs.error, hs.close]; exact h.errorClose
  due _ := by
    rw [hs.continue_due]
    exact ⟨fun e => (by cases e), fun ⟨hd⟩ => absurd (by simp) hd.no_content⟩
  waiting e := by
    rw [hs.work] at e
    obtain ⟨a, b⟩ := h.waiting e
    exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
  running e := by
    rw [hs.work] at e
    obtain ⟨a, b⟩ := h.running e
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
  finished e := by
    rw [hs.work] at e
    obtain ⟨a, b⟩ := h.finished e
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  sent100 := by
    rw [hs.sent100, h.sent100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩
  interims s c hc := h.interims s c (mem_snoc_ne hc (by simp))

theorem HeadFacts.failed {m : Bytes} {v : Version} {fs : List Field} {info : connection.Info}
    (h : HeadFacts ch m v fs info) (reason : fictionet_engine_http1.Error) (status : U16) :
    HeadFacts ch m v fs (failedInfo info reason status) := by
  have hsome : (failedInfo info reason status).error.isSome = true := by
    unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
  rcases h with hacc | href
  · exact Or.inl {
      connect := hacc.connect
      safe := hacc.safe
      modern := hacc.modern
      close := fun he => by rw [he] at hsome; cases hsome
      expects := hacc.expects
      upgrade := hacc.upgrade
    }
  · exact Or.inr {
      empty_fields := href.empty_fields
      has_error := hsome
      waiting := href.waiting
      no_due := rfl
    }

theorem RowOk.failed {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (reason : fictionet_engine_http1.Error) (status : U16) :
    RowOk ch log n (failedInfo info reason status) where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{ m := hr.m, v := hr.v, fs := hr.fs,
             mem := hr.mem, head := hr.head.failed reason status }⟩
  errorClose _ := rfl
  due he := by
    have hsome : (failedInfo info reason status).error.isSome = true := by
      unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
    rw [he] at hsome; cases hsome
  waiting := h.waiting
  running := h.running
  finished := h.finished
  sent100 := h.sent100
  interims := h.interims

theorem RowOk.started {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (hw : info.work = .Waiting) (he : info.error = none) :
    RowOk ch (log ++ [.process n]) n { info with work := .Running } where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{
      m := hr.m, v := hr.v, fs := hr.fs
      mem := List.mem_append_left _ hr.mem
      head := hr.head.mod rfl rfl rfl rfl rfl rfl id (fun _ hs => by rw [he] at hs; cases hs)
    }⟩
  errorClose := h.errorClose
  due h' := by rw [specDue_snoc_iff (by simp) (by simp) (by simp) (by simp)]; exact h.due h'
  waiting h' := by cases h'
  running _ := ⟨by simp, fun hx => (h.waiting hw).2 (mem_snoc_ne hx (by simp))⟩
  finished h' := by cases h'
  sent100 := by
    show info.expect.sent100 = true ↔ _
    rw [h.sent100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩
  interims s c hc := h.interims s c (mem_snoc_ne hc (by simp))

theorem RowOk.done {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (hw : info.work = .Running) :
    RowOk ch (log ++ [.finishProcessing n]) n { info with work := .Finished } where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{
      m := hr.m, v := hr.v, fs := hr.fs
      mem := List.mem_append_left _ hr.mem
      head := hr.head.mod rfl rfl rfl rfl rfl rfl id (fun hw' _ => by rw [hw] at hw'; cases hw')
    }⟩
  errorClose := h.errorClose
  due h' := by rw [specDue_snoc_iff (by simp) (by simp) (by simp) (by simp)]; exact h.due h'
  waiting h' := by cases h'
  running h' := by cases h'
  finished _ := ⟨List.mem_append_left _ (h.running hw).1, by simp⟩
  sent100 := by
    show info.expect.sent100 = true ↔ _
    rw [h.sent100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩
  interims s c hc := h.interims s c (mem_snoc_ne hc (by simp))

theorem informational_not_successful {s : Nat} (h : isInformational s = true) :
    isSuccessful s = false := by
  simp only [isInformational, isSuccessful, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem successful_not_informational {s : Nat} (h : isSuccessful s = true) :
    isInformational s = false := by
  simp only [isInformational, isSuccessful, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem atLeast11_ne_http10 {v : Version} (h : v.atLeast11 = true) : v ≠ http10 := by
  rintro rfl; simp [http10, Version.atLeast11] at h

/-- A row's facts after an interim response to it other than 100. -/
theorem RowOk.interim {log : List ServerEvent} {n s : Nat} {c : Bool} {info : connection.Info}
    (h : RowOk ch log n info) (hs : isInformational s = true) (h101 : s ≠ 101) (h100 : s ≠ 100) :
    RowOk ch (log ++ [.sendResponse n s c]) n info := by
  have h4 : ¬ ∃ s' c', ServerEvent.sendResponse n s c = .sendResponse n s' c' ∧
      isInformational s' = false := by
    rintro ⟨s', c', hh, hi⟩
    simp only [ServerEvent.sendResponse.injEq] at hh
    rw [← hh.2.1, hs] at hi; cases hi
  exact {
    recv := by
      obtain ⟨hr⟩ := h.recv
      exact ⟨{ m := hr.m, v := hr.v, fs := hr.fs,
               mem := List.mem_append_left _ hr.mem, head := hr.head }⟩
    errorClose := h.errorClose
    due := fun he => by
      rw [specDue_snoc_iff (by simp) (by simp) (by simp [h100]) h4]
      exact h.due he
    waiting := fun hw => by
      obtain ⟨a, b⟩ := h.waiting hw
      exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
    running := fun hw => by
      obtain ⟨a, b⟩ := h.running hw
      exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
    finished := fun hw => by
      obtain ⟨a, b⟩ := h.finished hw
      exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
    sent100 := by
      rw [h.sent100]
      exact ⟨fun ⟨c', hc⟩ => ⟨c', List.mem_append_left _ hc⟩,
        fun ⟨c', hc⟩ => ⟨c', mem_snoc_ne hc (by simp [Ne.symm h100])⟩⟩
    interims := fun s' c' hc => by
      rcases mem_snoc.mp hc with hc | hc
      · exact h.interims s' c' hc
      · simp only [ServerEvent.sendResponse.injEq] at hc
        rw [hc.2.1]; exact ⟨hs, h101⟩
  }

/-- A row's facts after the 100 (Continue) to it. -/
theorem RowOk.continue {log : List ServerEvent} {n : Nat} {c : Bool} {info : connection.Info}
    (h : RowOk ch log n info) :
    RowOk ch (log ++ [.sendResponse n 100 c]) n
      { info with expect := { info.expect with sent100 := true, continue_due := false } } where
  recv := by
    obtain ⟨hr⟩ := h.recv
    exact ⟨{
      m := hr.m, v := hr.v, fs := hr.fs
      mem := List.mem_append_left _ hr.mem
      head := hr.head.mod rfl rfl rfl rfl rfl rfl (fun e => by cases e) (fun hw _ => hw)
    }⟩
  errorClose := h.errorClose
  due _ := ⟨fun e => (by cases e), fun ⟨hd⟩ => absurd (by simp) (hd.no_100 c)⟩
  waiting hw := by
    obtain ⟨a, b⟩ := h.waiting hw
    exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
  running hw := by
    obtain ⟨a, b⟩ := h.running hw
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
  finished hw := by
    obtain ⟨a, b⟩ := h.finished hw
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  sent100 := ⟨fun _ => ⟨c, by simp⟩, fun _ => rfl⟩
  interims s' c' hc := by
    rcases mem_snoc.mp hc with hc | hc
    · exact h.interims s' c' hc
    · simp only [ServerEvent.sendResponse.injEq] at hc
      rw [hc.2.1]; exact ⟨by decide, by decide⟩

end Lemmas

end Http1EngineRules
