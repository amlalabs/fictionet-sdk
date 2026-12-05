import Http1Engine.Lemmas.Rules.Code
import Http1Properties.ServerStep

/-! # The server's rule state against `ServerStepOk`

`connection::Rules` holds the RFC rule state of a connection: the requests
without a final response, in order, what each still owes, and the stop flags.
`RulesInv ch r log` says what that state is for the events `log` of
`Http1Spec.ServerEvent` so far. Each method of `Rules` that a server event
goes through is proved here: when the engine calls it as it does, the event it
stands for meets `Http1Spec.ServerStepOk` after `log` (the rule of
`ServerTraceOk`, one event at a time: `serverTraceOk_snoc`), and the state
after it is the state for `log` with the event added.

Numbers: the log numbers requests 0, 1, 2, ... as they arrive and answers them
in that order (HTTP/1.1 associates responses by order, RFC 9112 9.2); the
engine's `u64` numbers are the log's modulo 2^64.

What the engine owes each method (its hypotheses) is proved about the engine
where it calls the method. -/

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
def specDue (ch : Choices) (log : List ServerEvent) (n : Nat) : Prop :=
  (∃ m v fs k, ServerEvent.recvRequest n m v fs ∈ log ∧ v.atLeast11 = true ∧
    hasExpect100 fs ∧ Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) ∧
  ServerEvent.recvContent n ∉ log ∧
  (∀ c, ServerEvent.sendResponse n 100 c ∉ log) ∧ ¬ ServerEvent.answered log n

/-! ## What a row says -/

/-- The facts of an accepted request head the engine records (the engine proves
them from the decoder's report where it calls `receive_request`). -/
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
connection closes after it. Its log event carries no header fields (the head
has no valid field section). -/
structure Refused (info : connection.Info) : Prop where
  error : info.error.isSome = true
  work : info.work = connection.Work.Waiting
  sent100 : info.expect.sent100 = false
  close : info.close = true
  due : info.expect.continue_due = false

/-- The facts of a request head the engine records at `recvRequest`, as row
`info` keeps them: an accepted head's method, version and fields, or a head the
decoder refused (logged with no header fields). -/
def HeadFacts (ch : Choices) (m : Bytes) (v : Version) (fs : List Field)
    (info : connection.Info) : Prop :=
  ((info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT") ∧
    info.traits.safe = safeMethodKnown (fun _ => false) m ∧
    info.traits.modern = v.atLeast11 ∧
    (info.error = none → (info.close = true ↔ closeRequired ch v fs)) ∧
    (info.expect.expects = true ↔ hasExpect100 fs) ∧
    (info.upgrade = true ↔ hasConnectionOption fs (str "upgrade"))) ∨
  (fs = [] ∧ info.error.isSome = true ∧ info.work = connection.Work.Waiting ∧
    info.expect.continue_due = false)

/-- What row `info` says about pending request `n` of `log`. -/
structure RowOk (ch : Choices) (log : List ServerEvent) (n : Nat) (info : connection.Info) :
    Prop where
  recv : ∃ m v fs, ServerEvent.recvRequest n m v fs ∈ log ∧ HeadFacts ch m v fs info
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

-- `rowAt r k`, the row `k` places after the oldest pending request, is in
-- `Http1EngineRules.Code`.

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
  open_ : r.stop_processing = false → ServerEvent.close ∉ log ∧
    ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧
      (ServerEvent.closesAfter ch log i s c ∨ ServerEvent.switchesAt log i s)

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

theorem specDue_snoc_mono {log : List ServerEvent} {e : ServerEvent} {n : Nat}
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (h : specDue ch (log ++ [e]) n) :
    specDue ch log n := by
  obtain ⟨⟨m, v, fs, k, hm, h11, hx, hf, hc⟩, hnc, h100, hna⟩ := h
  refine ⟨⟨m, v, fs, k, ?_, h11, hx, hf, hc⟩, fun h => hnc (List.mem_append_left _ h),
    fun c h => h100 c (List.mem_append_left _ h), fun h => hna ((answered_snoc _ _ _).mpr (Or.inl h))⟩
  rcases mem_snoc.mp hm with hm | hm
  · exact hm
  · exact absurd hm.symm (h1 m v fs)

theorem specDue_snoc_iff {log : List ServerEvent} {e : ServerEvent} {n : Nat}
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (h2 : e ≠ .recvContent n)
    (h3 : ∀ c, e ≠ .sendResponse n 100 c)
    (h4 : ¬ ∃ s c, e = .sendResponse n s c ∧ isInformational s = false) :
    specDue ch (log ++ [e]) n ↔ specDue ch log n := by
  refine ⟨specDue_snoc_mono h1, ?_⟩
  rintro ⟨⟨m, v, fs, k, hm, h11, hx, hf, hc⟩, hnc, h100, hna⟩
  refine ⟨⟨m, v, fs, k, List.mem_append_left _ hm, h11, hx, hf, hc⟩, ?_, ?_, ?_⟩
  · intro h
    rcases mem_snoc.mp h with h | h
    · exact hnc h
    · exact h2 h.symm
  · intro c h
    rcases mem_snoc.mp h with h | h
    · exact h100 c h
    · exact h3 c h.symm
  · intro h
    rcases (answered_snoc _ _ _).mp h with h | h
    · exact hna h
    · exact h4 h

theorem continueDue_specDue {log : List ServerEvent} {i : Nat}
    (h : ServerEvent.continueDue ch log i) : specDue ch log i :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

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

/-- No response that ends HTTP/1.1 on the connection was sent. -/
def NoEnd (ch : Choices) (log : List ServerEvent) : Prop :=
  ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧
    (ServerEvent.closesAfter ch log i s c ∨ ServerEvent.switchesAt log i s)

theorem noEnd_snoc {log : List ServerEvent} {e : ServerEvent} (hno : NoEnd ch log)
    (hnew : ∀ i s c, e = .sendResponse i s c →
      ¬ (ServerEvent.closesAfter ch (log ++ [e]) i s c ∨ ServerEvent.switchesAt (log ++ [e]) i s))
    (hold : ∀ i s c, ServerEvent.sendResponse i s c ∈ log → ∀ m v fs, e ≠ .recvRequest i m v fs) :
    NoEnd ch (log ++ [e]) := by
  rintro ⟨i, s, c, hm, hc⟩
  rcases mem_snoc.mp hm with hm | hm
  · apply hno
    refine ⟨i, s, c, hm, ?_⟩
    rwa [closesAfter_snoc_iff (hold i s c hm), switchesAt_snoc_iff (hold i s c hm)] at hc
  · exact hnew i s c hm.symm hc

/-- An event that is no request, response or close keeps `NoEnd`. -/
theorem noEnd_snoc_quiet {log : List ServerEvent} {e : ServerEvent} (hno : NoEnd ch log)
    (hr : ∀ j m v fs, e ≠ .recvRequest j m v fs) (hs : ∀ j s c, e ≠ .sendResponse j s c) :
    NoEnd ch (log ++ [e]) :=
  noEnd_snoc hno (fun i s c he => absurd he (hs i s c)) (fun i _ _ _ m v fs => hr i m v fs)

theorem switchedBefore_of_noEnd {log : List ServerEvent} (hno : NoEnd ch log) (i : Nat) :
    ¬ ServerEvent.switchedBefore log i := by
  rintro ⟨j, s, c, -, hm, hsw⟩
  exact hno ⟨j, s, c, hm, Or.inr hsw⟩

/-- `ServerStepOk` for an event while HTTP/1.1 goes on: its clauses on the
close, a switch and a response that ends the connection hold. -/
theorem stepOk_open {log : List ServerEvent} {e : ServerEvent}
    (hc : ServerEvent.close ∉ log) (hno : NoEnd ch log)
    (h3 : ∀ i s c, e = .sendResponse i s c →
      (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ log) ∧
      ¬ ServerEvent.answered log i ∧
      (∀ j, j < i → ∃ s' c', ServerEvent.sendResponse j s' c' ∈ log ∧
        isInformational s' = false) ∧
      (isInformational s = true → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ log → v ≠ http10) ∧
      (s = 101 → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ log →
        countOf fs (str "Upgrade") > 0 → hasExpect100 fs →
        ∃ c', ServerEvent.sendResponse i 100 c' ∈ log))
    (h4 : ∀ j m v fs, e = .recvRequest j m v fs → j = recvCount log)
    (h5 : ∀ i, e = .process i →
      (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ log) ∧
      ServerEvent.process i ∉ log ∧ ¬ ServerEvent.answered log i ∧
      (∀ j, j < i → ¬ ServerEvent.reqCloses log j) ∧
      (∀ j, ServerEvent.processing log j →
        ∀ k m, (k = j ∨ k = i) → ServerEvent.methodOf log k m →
          safeMethodKnown (fun _ => false) m = true))
    (h6 : ∀ i, e = .finishProcessing i → ServerEvent.process i ∈ log ∧
      ServerEvent.finishProcessing i ∉ log)
    (h8 : ∀ i, ServerEvent.continueDue ch log i →
      (∃ s c, e = .sendResponse i s c ∧ (s = 100 ∨ isInformational s = false)) ∨
      e = .process i ∨ e = .finishProcessing i ∨ e = .recvContent i ∨
      (∃ j m v fs, e = .recvRequest j m v fs) ∨ e = .close ∨ e = .peerClosed) :
    ServerStepOk ch true (fun _ => false) log e := by
  refine ⟨fun h => absurd h hc, fun ⟨i, s, c, hm, hsw⟩ => absurd ⟨i, s, c, hm, Or.inr hsw⟩ hno,
    fun i s c he => ?_, fun j m v fs he => ⟨h4 j m v fs he, switchedBefore_of_noEnd hno j⟩,
    fun i he => ?_, h6, fun ⟨i, s, c, hm, hcl⟩ => absurd ⟨i, s, c, hm, Or.inl hcl⟩ hno, h8⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h3 i s c he
    exact ⟨a1, a2, a3, a4, fun _ => a2, fun h => (by cases h), a5, switchedBefore_of_noEnd hno i⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h5 i he
    exact ⟨a1, a2, a3, a4, fun j s hm => hno ⟨j, s, true, hm, Or.inl (Or.inl rfl)⟩,
      switchedBefore_of_noEnd hno i, a5⟩

/-- The server's close, while it has not closed. -/
theorem close_step {log : List ServerEvent} (hc : ServerEvent.close ∉ log) :
    ServerStepOk ch true (fun _ => false) log .close :=
  ⟨fun h => absurd h hc, fun _ => rfl, fun _ _ _ he => (by cases he),
    fun _ _ _ _ he => (by cases he), fun _ he => (by cases he), fun _ he => (by cases he),
    fun _ => Or.inl rfl, fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

/-! ## Rows -/

/-- A row's facts after an event about another request. -/
theorem RowOk.snoc {log : List ServerEvent} {e : ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info)
    (h1 : ∀ m v fs, e ≠ .recvRequest n m v fs) (h2 : e ≠ .process n)
    (h3 : e ≠ .finishProcessing n) (h4 : ∀ s c, e ≠ .sendResponse n s c)
    (h5 : e ≠ .recvContent n) : RowOk ch (log ++ [e]) n info := by
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, hdue, hwait, hrun, hfin, h100, hint⟩ := h
  have nm : ∀ x, x ∈ log ++ [e] → x ≠ e → x ∈ log := fun x hx hne => by
    rcases mem_snoc.mp hx with hx | hx
    · exact hx
    · exact absurd hx hne
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm, hf⟩, hec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [specDue_snoc_iff h1 h5 (fun c => h4 100 c) (fun ⟨s, c, hh, _⟩ => h4 s c hh)]
    exact hdue he
  · intro hw
    obtain ⟨a, b⟩ := hwait hw
    exact ⟨fun hx => a (nm _ hx (Ne.symm h2)), fun hx => b (nm _ hx (Ne.symm h3))⟩
  · intro hw
    obtain ⟨a, b⟩ := hrun hw
    exact ⟨List.mem_append_left _ a, fun hx => b (nm _ hx (Ne.symm h3))⟩
  · intro hw
    obtain ⟨a, b⟩ := hfin hw
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  · rw [h100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, nm _ hc (Ne.symm (h4 100 c))⟩⟩
  · intro s c hc
    exact hint s c (nm _ hc (Ne.symm (h4 s c)))

/-- `HeadFacts` of a row whose request facts did not change. -/
theorem HeadFacts.mod {m : Bytes} {v : Version} {fs : List Field} {info info' : connection.Info}
    (h : HeadFacts ch m v fs info) (ha : info'.asked = info.asked)
    (ht : info'.traits = info.traits) (hex : info'.expect.expects = info.expect.expects)
    (hup : info'.upgrade = info.upgrade) (herr : info'.error = info.error)
    (hcl : info'.close = info.close)
    (hcd : info'.expect.continue_due = true → info.expect.continue_due = true)
    (hw : info.work = .Waiting → info.error.isSome = true → info'.work = .Waiting) :
    HeadFacts ch m v fs info' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨by rw [ha]; exact h1, by rw [ht]; exact h2, by rw [ht]; exact h3, ?_,
      by rw [hex]; exact h5, by rw [hup]; exact h6⟩
    intro he; rw [hcl]; exact h4 (by rw [← herr]; exact he)
  · right
    refine ⟨h1, by rw [herr]; exact h2, hw h3 h2, ?_⟩
    cases e : info'.expect.continue_due
    · rfl
    · rw [hcd e] at h4; exact h4

theorem HeadFacts.left_of_none {m : Bytes} {v : Version} {fs : List Field} {info : connection.Info}
    (h : HeadFacts ch m v fs info) (he : info.error = none) :
    (info.asked = fictionet_proto_http1.http1.head.Asked.Connect ↔ m = str "CONNECT") ∧
    info.traits.safe = safeMethodKnown (fun _ => false) m ∧
    info.traits.modern = v.atLeast11 ∧
    (info.close = true ↔ closeRequired ch v fs) ∧
    (info.expect.expects = true ↔ hasExpect100 fs) ∧
    (info.upgrade = true ↔ hasConnectionOption fs (str "upgrade")) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨-, h2, -, -⟩
  · exact ⟨h1, h2, h3, h4 he, h5, h6⟩
  · rw [he] at h2; cases h2

/-- A request with "close" closes the connection after it. -/
theorem closeRequired_of_close {v : Version} {fs : List Field}
    (h : hasConnectionOption fs (str "close")) : closeRequired ch v fs :=
  Or.inr (fun hp => hp.1 h)

theorem mem_snoc_ne {x e : ServerEvent} {log : List ServerEvent} (h : x ∈ log ++ [e])
    (hne : x ≠ e) : x ∈ log := by
  rcases mem_snoc.mp h with h | h
  · exact h
  · exact absurd h hne

/-! ## The invariant under the stop flags -/

theorem Live.flags {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (L : Live ch r log) (sr sp : Bool) (h : r.stop_requests = true → sr = true) :
    Live ch { r with stop_requests := sr, stop_processing := sp } log :=
  ⟨L.count, L.first, L.next, L.rows, L.errors, L.unrepeatable, L.answered,
    fun k hk info hr hc => ⟨h (L.lastClose k hk info hr hc).1, (L.lastClose k hk info hr hc).2⟩,
    L.lastDue⟩

theorem RulesInv.flags {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (sr sp : Bool)
    (h1 : r.stop_requests = true → sr = true) (h2 : sp = true → sr = true)
    (h3 : sp = false → r.stop_processing = false) :
    RulesInv ch { r with stop_requests := sr, stop_processing := sp } log :=
  ⟨hI.pos, hI.start, hI.pend, fun hc => (hI.live hc).flags sr sp h1, hI.recvLt, hI.unique,
    hI.sentRecv, hI.procRecv, hI.finishProc, hI.contentRecv, h2, fun hs => hI.open_ (h3 hs)⟩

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
    (hI : RulesInv ch r log) : Globals log :=
  ⟨hI.recvLt, hI.unique, hI.sentRecv, hI.procRecv, hI.finishProc, hI.contentRecv⟩

theorem RulesInv.ofGlobals {P : Usize} {r : connection.Rules P} {log : List ServerEvent}
    (pos : 0 < P.val) (start : r.start.val < P.val) (pend : r.pending.val ≤ P.val)
    (live : ServerEvent.close ∉ log → Live ch r log) (g : Globals log)
    (procReq : r.stop_processing = true → r.stop_requests = true)
    (open_ : r.stop_processing = false → ServerEvent.close ∉ log ∧ NoEnd ch log) :
    RulesInv ch r log :=
  ⟨pos, start, pend, live, g.recvLt, g.unique, g.sentRecv, g.procRecv, g.finishProc,
    g.contentRecv, procReq, open_⟩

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j m v fs hm; rw [hrc]; exact g.recvLt j m v fs (mem_snoc_ne hm (Ne.symm (hr j m v fs)))
  · intro j m v fs m' v' fs' h1 h2
    exact g.unique j m v fs m' v' fs' (mem_snoc_ne h1 (Ne.symm (hr j m v fs)))
      (mem_snoc_ne h2 (Ne.symm (hr j m' v' fs')))
  · intro j s c hm; rw [hrc]
    rcases mem_snoc.mp hm with hm | hm
    · exact g.sentRecv j s c hm
    · exact hs j s c hm.symm
  · intro j hm; rw [hrc]
    rcases mem_snoc.mp hm with hm | hm
    · exact g.procRecv j hm
    · exact hp j hm.symm
  · intro j hm
    rcases mem_snoc.mp hm with hm | hm
    · exact List.mem_append_left _ (g.finishProc j hm)
    · exact List.mem_append_left _ (hf j hm.symm)
  · intro j hm; rw [hrc]
    rcases mem_snoc.mp hm with hm | hm
    · exact g.contentRecv j hm
    · exact hc j hm.symm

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
  obtain ⟨⟨m, v, fs, k, hm, -⟩, -, -, hna, hall⟩ := h
  have hi1 := hI.recvLt i m v fs hm
  obtain ⟨hge, hlt⟩ := pending_of L hi1 hna
  have heq : i = finalCount log := by
    by_contra hne
    have := hall (finalCount log) (by omega)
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

/-- `Live` after a step that keeps the pending requests and the numbers: the
caller gives each pending row's facts for the new log. -/
theorem Live.transfer {P : Usize} {r r' : connection.Rules P} {log log' : List ServerEvent}
    (L : Live ch r log)
    (hrc : recvCount log' = recvCount log) (hfc : finalCount log' = finalCount log)
    (hp : r'.pending = r.pending) (hf : r'.first = r.first) (hn : r'.next_number = r.next_number)
    (he : r'.errors = r.errors) (hu : r'.unrepeatable = r.unrepeatable)
    (hsr : r.stop_requests = true → r'.stop_requests = true)
    (hrows : ∀ k < r.pending.val, ∃ info info', rowAt r k = some info ∧
      rowAt r' k = some info' ∧ info'.error = info.error ∧ info'.traits = info.traits ∧
      info'.close = info.close ∧ RowOk ch log' (finalCount log + k) info')
    (hans : ∀ j, ServerEvent.answered log' j ↔ ServerEvent.answered log j)
    (hdue : ∀ n, specDue ch log' n → specDue ch log n) : Live ch r' log' := by
  refine ⟨by rw [hrc, hfc, hp]; exact L.count, by rw [hfc, hf]; exact L.first,
    by rw [hrc, hn]; exact L.next, ?_, ?_, ?_, fun j => by rw [hans, hfc]; exact L.answered j,
    ?_, ?_⟩
  · intro k hk
    rw [hp] at hk
    obtain ⟨info, info', -, h', -, -, -, hok⟩ := hrows k hk
    exact ⟨info', h', by rw [hfc]; exact hok⟩
  · show r'.errors.val = cnt r'.pending.val (errF r')
    rw [he, hp, L.errors']
    apply cnt_congr
    intro k hk
    obtain ⟨info, info', h, h', hee, -, -, -⟩ := hrows k hk
    simp only [errF, h, h', hee]
  · show r'.unrepeatable.val = cnt r'.pending.val (idemF r')
    rw [hu, hp, L.unrepeatable']
    apply cnt_congr
    intro k hk
    obtain ⟨info, info', h, h', -, het, -, -⟩ := hrows k hk
    simp only [idemF, h, h', het]
  · intro k hk inf hr hc
    rw [hp] at hk ⊢
    obtain ⟨info, info', h, h', -, -, hcl, -⟩ := hrows k hk
    rw [h'] at hr
    cases hr
    obtain ⟨a, b⟩ := L.lastClose k hk info h (by rw [← hcl]; exact hc)
    exact ⟨hsr a, b⟩
  · intro k hk hd
    rw [hp] at hk ⊢
    rw [hfc] at hd
    exact L.lastDue k hk (hdue _ hd)

/-- A row whose content arrived: only its due 100 changed. -/
def SameButDue (info info' : connection.Info) : Prop :=
  info'.asked = info.asked ∧ info'.close = info.close ∧ info'.work = info.work ∧
  info'.upgrade = info.upgrade ∧ info'.error = info.error ∧ info'.traits = info.traits ∧
  info'.expect.sent100 = info.expect.sent100 ∧ info'.expect.expects = info.expect.expects ∧
  info'.expect.continue_due = false

theorem RowOk.content {log : List ServerEvent} {n : Nat} {info info' : connection.Info}
    (h : RowOk ch log n info) (hs : SameButDue info info') :
    RowOk ch (log ++ [.recvContent n]) n info' := by
  obtain ⟨ha, hcl, hw, hup, herr, ht, h100', hex, hcd⟩ := hs
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, hdue, hwait, hrun, hfin, h100, hint⟩ := h
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm,
      hf.mod ha ht hex hup herr hcl (fun e => by rw [hcd] at e; cases e) (fun _ _ => by rwa [hw])⟩,
    by rw [herr, hcl]; exact hec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [hcd]
    exact ⟨fun e => (by cases e), fun hd => absurd (by simp) hd.2.1⟩
  · intro e; rw [hw] at e
    obtain ⟨a, b⟩ := hwait e
    exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro e; rw [hw] at e
    obtain ⟨a, b⟩ := hrun e
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro e; rw [hw] at e
    obtain ⟨a, b⟩ := hfin e
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  · rw [h100', h100]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
      fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩
  · intro s c hc
    exact hint s c (mem_snoc_ne hc (by simp))

theorem HeadFacts.failed {m : Bytes} {v : Version} {fs : List Field} {info : connection.Info}
    (h : HeadFacts ch m v fs info) (reason : fictionet_engine_http1.Error) (status : U16) :
    HeadFacts ch m v fs (failedInfo info reason status) := by
  have hsome : (failedInfo info reason status).error.isSome = true := by
    unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
  rcases h with ⟨h1, h2, h3, -, h5, h6⟩ | ⟨h1, -, h3, -⟩
  · left
    exact ⟨h1, h2, h3, fun he => (by rw [he] at hsome; cases hsome), h5, h6⟩
  · right
    exact ⟨h1, hsome, h3, rfl⟩

theorem RowOk.failed {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (reason : fictionet_engine_http1.Error) (status : U16) :
    RowOk ch log n (failedInfo info reason status) := by
  have hsome : (failedInfo info reason status).error.isSome = true := by
    unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
  obtain ⟨⟨m, v, fs, hm, hf⟩, -, -, hwait, hrun, hfin, h100, hint⟩ := h
  exact ⟨⟨m, v, fs, hm, hf.failed reason status⟩, fun _ => rfl,
    fun he => (by rw [he] at hsome; cases hsome), hwait, hrun, hfin, h100, hint⟩

theorem RowOk.started {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (hw : info.work = .Waiting) (he : info.error = none) :
    RowOk ch (log ++ [.process n]) n { info with work := .Running } := by
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, hdue, hwait, -, -, h100, hint⟩ := h
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm,
      hf.mod rfl rfl rfl rfl rfl rfl id (fun _ hs => by rw [he] at hs; cases hs)⟩, hec,
    fun h => by rw [specDue_snoc_iff (by simp) (by simp) (by simp) (by simp)]; exact hdue h,
    fun h => (by cases h), fun _ => ⟨by simp, fun hx => (hwait hw).2 (mem_snoc_ne hx (by simp))⟩,
    fun h => (by cases h), ?_, fun s c hc => hint s c (mem_snoc_ne hc (by simp))⟩
  show info.expect.sent100 = true ↔ _
  rw [h100]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
    fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩

theorem RowOk.done {log : List ServerEvent} {n : Nat} {info : connection.Info}
    (h : RowOk ch log n info) (hw : info.work = .Running) :
    RowOk ch (log ++ [.finishProcessing n]) n { info with work := .Finished } := by
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, hdue, -, hrun, -, h100, hint⟩ := h
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm,
      hf.mod rfl rfl rfl rfl rfl rfl id (fun hw' _ => by rw [hw] at hw'; cases hw')⟩, hec,
    fun h => by rw [specDue_snoc_iff (by simp) (by simp) (by simp) (by simp)]; exact hdue h,
    fun h => (by cases h), fun h => (by cases h),
    fun _ => ⟨List.mem_append_left _ (hrun hw).1, by simp⟩, ?_,
    fun s c hc => hint s c (mem_snoc_ne hc (by simp))⟩
  show info.expect.sent100 = true ↔ _
  rw [h100]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, List.mem_append_left _ hc⟩,
    fun ⟨c, hc⟩ => ⟨c, mem_snoc_ne hc (by simp)⟩⟩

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
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, hdue, hwait, hrun, hfin, h100', hint⟩ := h
  have h4 : ¬ ∃ s' c', ServerEvent.sendResponse n s c = .sendResponse n s' c' ∧
      isInformational s' = false := by
    rintro ⟨s', c', hh, hi⟩
    simp only [ServerEvent.sendResponse.injEq] at hh
    rw [← hh.2.1, hs] at hi; cases hi
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm, hf⟩, hec, fun he => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [specDue_snoc_iff (by simp) (by simp) (by simp [h100]) h4]
    exact hdue he
  · intro hw; obtain ⟨a, b⟩ := hwait hw
    exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro hw; obtain ⟨a, b⟩ := hrun hw
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro hw; obtain ⟨a, b⟩ := hfin hw
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  · rw [h100']
    exact ⟨fun ⟨c', hc⟩ => ⟨c', List.mem_append_left _ hc⟩,
      fun ⟨c', hc⟩ => ⟨c', mem_snoc_ne hc (by simp [Ne.symm h100])⟩⟩
  · intro s' c' hc
    rcases mem_snoc.mp hc with hc | hc
    · exact hint s' c' hc
    · simp only [ServerEvent.sendResponse.injEq] at hc
      rw [hc.2.1]; exact ⟨hs, h101⟩

/-- A row's facts after the 100 (Continue) to it. -/
theorem RowOk.continue {log : List ServerEvent} {n : Nat} {c : Bool} {info : connection.Info}
    (h : RowOk ch log n info) :
    RowOk ch (log ++ [.sendResponse n 100 c]) n
      { info with expect := { info.expect with sent100 := true, continue_due := false } } := by
  obtain ⟨⟨m, v, fs, hm, hf⟩, hec, -, hwait, hrun, hfin, -, hint⟩ := h
  refine ⟨⟨m, v, fs, List.mem_append_left _ hm,
      hf.mod rfl rfl rfl rfl rfl rfl (fun e => by cases e) (fun hw _ => hw)⟩, hec,
    fun _ => ⟨fun e => (by cases e), fun hd => absurd (by simp) (hd.2.2.1 c)⟩, ?_, ?_, ?_,
    ⟨fun _ => ⟨c, by simp⟩, fun _ => rfl⟩, ?_⟩
  · intro hw; obtain ⟨a, b⟩ := hwait hw
    exact ⟨fun hx => a (mem_snoc_ne hx (by simp)), fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro hw; obtain ⟨a, b⟩ := hrun hw
    exact ⟨List.mem_append_left _ a, fun hx => b (mem_snoc_ne hx (by simp))⟩
  · intro hw; obtain ⟨a, b⟩ := hfin hw
    exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
  · intro s' c' hc
    rcases mem_snoc.mp hc with hc | hc
    · exact hint s' c' hc
    · simp only [ServerEvent.sendResponse.injEq] at hc
      rw [hc.2.1]; exact ⟨by decide, by decide⟩

end Lemmas

/-! ## The methods -/

variable {P : Usize} (ch : Choices)

/-- The events after which processing has not stopped. -/
abbrev safe0 : Bytes → Bool := fun _ => false

/-- A new connection's rule state is the state for no events. -/
theorem new_inv (hP : 0 < P.val) (r : connection.Rules P)
    (h : connection.Rules.new P false = ok r) : RulesInv ch r [] := by
  unfold connection.Rules.new at h
  have h := ok_eq_ok.mp h
  subst h
  refine ⟨hP, by simpa using hP, by simp, fun _ => ⟨rfl, by simp [finalCount],
    by simp [recvCount], fun k hk => ?_, by simp, by simp, fun j => ?_, fun k hk => ?_,
    fun k hk => ?_⟩,
    fun _ _ _ _ h => (by simp at h), fun _ _ _ _ _ _ _ h => (by simp at h),
    fun _ _ _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h),
    fun _ h => (by simp at h), fun h => (by cases h), fun _ => ⟨by simp, by simp⟩⟩
  · simp at hk
  · simp [ServerEvent.answered, finalCount]
  · simp at hk
  · simp at hk

/-- `recvRequest`: a request head the engine accepted or refused. The engine
calls it while reading is on and no row is full, after the body of every
earlier request ended (so none waits for 100). -/
theorem receive_request_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) {info : connection.Info} {m : Bytes} {v : Version}
    {fs : List Field} (hA : Accepted ch m v fs info ∨ (Refused info ∧ fs = []))
    (hnodue : ∀ k < r.pending.val, ¬ specDue ch log (finalCount log + k))
    (p : Option U64 × connection.Rules P)
    (h : connection.Rules.receive_request r info = ok p) :
    (p.1 = none ∧ p.2 = r) ∨
    (p.1 = some r.next_number ∧
      ServerStepOk ch true safe0 log (.recvRequest (recvCount log) m v fs) ∧
      RulesInv ch p.2 (log ++ [.recvRequest (recvCount log) m v fs])) := by
  have hpP := hI.pend
  rcases receive_request_ok r info p hI.start hpP h with ⟨h1, h2⟩ |
    ⟨hsr, hnum, r1, hins, hrows, hstart, hpend, hfirst, hnext, herrs, hunrep, hstopreq,
      hstopproc⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  have hsp : r.stop_processing = false := by
    cases e : r.stop_processing
    · rfl
    · rw [hI.procReq e] at hsr; cases hsr
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hroom := hins.room
  have hrowp : ∀ k, rowAt p.2 k = rowAt r1 k := fun k => by unfold rowAt; rw [hrows, hstart]
  have hnew : rowAt p.2 r.pending.val = some info := by rw [hrowp, hins.rows _ hroom]; simp
  have hold : ∀ k < r.pending.val, rowAt p.2 k = rowAt r k := fun k hk => by
    rw [hrowp, hins.rows _ (by omega)]; simp [show k ≠ r.pending.val by omega]
  have hpend' : p.2.pending.val = r.pending.val + 1 := by rw [hpend]; exact hins.pending
  refine ⟨hnum, stepOk_open hc hno (fun _ _ _ he => (by cases he))
    (fun j _ _ _ he => by cases he; rfl) (fun _ he => (by cases he)) (fun _ he => (by cases he))
    (fun i hd => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))))), ?_⟩
  -- facts about the new request number
  have nrecv : ∀ m' v' fs', ServerEvent.recvRequest (recvCount log) m' v' fs' ∉ log :=
    fun m' v' fs' hx => Nat.lt_irrefl _ (hI.recvLt _ _ _ _ hx)
  have nsend : ∀ s c, ServerEvent.sendResponse (recvCount log) s c ∉ log :=
    fun s c hx => Nat.lt_irrefl _ (hI.sentRecv _ _ _ hx)
  have nproc : ServerEvent.process (recvCount log) ∉ log :=
    fun hx => Nat.lt_irrefl _ (hI.procRecv _ hx)
  have ncont : ServerEvent.recvContent (recvCount log) ∉ log :=
    fun hx => Nat.lt_irrefl _ (hI.contentRecv _ hx)
  have hrc : recvCount (log ++ [.recvRequest (recvCount log) m v fs]) = recvCount log + 1 := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.recvRequest (recvCount log) m v fs]) = finalCount log := by
    rw [finalCount_append]; rfl
  have hne : ∀ x, x ∈ log ++ [.recvRequest (recvCount log) m v fs] →
      (∀ m' v' fs', x ≠ .recvRequest (recvCount log) m' v' fs') → x ∈ log := by
    intro x hx hn
    rcases mem_snoc.mp hx with hx | hx
    · exact hx
    · exact absurd hx (hn m v fs)
  have hg : Globals (log ++ [.recvRequest (recvCount log) m v fs]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j m' v' fs' hm; rw [hrc]
      rcases mem_snoc.mp hm with hm | hm
      · have := hI.recvLt _ _ _ _ hm; omega
      · simp only [ServerEvent.recvRequest.injEq] at hm; omega
    · intro j m1 v1 fs1 m2 v2 fs2 ha hb
      rcases mem_snoc.mp ha with ha | ha <;> rcases mem_snoc.mp hb with hb | hb
      · exact hI.unique _ _ _ _ _ _ _ ha hb
      · simp only [ServerEvent.recvRequest.injEq] at hb
        obtain ⟨rfl, -⟩ := hb; exact absurd ha (nrecv _ _ _)
      · simp only [ServerEvent.recvRequest.injEq] at ha
        obtain ⟨rfl, -⟩ := ha; exact absurd hb (nrecv _ _ _)
      · simp only [ServerEvent.recvRequest.injEq] at ha hb
        exact ⟨ha.2.1.trans hb.2.1.symm, ha.2.2.1.trans hb.2.2.1.symm,
          ha.2.2.2.trans hb.2.2.2.symm⟩
    · intro j s c hm; rw [hrc]
      have := hI.sentRecv _ _ _ (hne _ hm (by simp)); omega
    · intro j hm; rw [hrc]
      have := hI.procRecv _ (hne _ hm (by simp)); omega
    · intro j hm; exact List.mem_append_left _ (hI.finishProc _ (hne _ hm (by simp)))
    · intro j hm; rw [hrc]
      have := hI.contentRecv _ (hne _ hm (by simp)); omega
  refine RulesInv.ofGlobals hI.pos (by rw [hstart, hins.start]; exact hI.start)
    (by rw [hpend']; omega) (fun _ => ?_) hg
    (fun h => by rw [hstopproc, hsp] at h; cases h)
    (fun _ => ⟨fun hx => hc (hne _ hx (by simp)),
      noEnd_snoc hno (fun _ _ _ he => (by cases he))
        (fun i s c hm m' v' fs' he => by
          cases he; exact absurd hm (nsend _ _))⟩)
  -- the new row
  have hrow : RowOk ch (log ++ [.recvRequest (recvCount log) m v fs]) (recvCount log) info := by
    have hspec : specDue ch (log ++ [.recvRequest (recvCount log) m v fs]) (recvCount log) ↔
        (v.atLeast11 = true ∧ hasExpect100 fs ∧
          ∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) := by
      constructor
      · rintro ⟨⟨m', v', fs', k, hm, h11, hx, hf, hcf⟩, -⟩
        rcases mem_snoc.mp hm with hm | hm
        · exact absurd hm (nrecv _ _ _)
        · simp only [ServerEvent.recvRequest.injEq] at hm
          obtain ⟨-, -, rfl, rfl⟩ := hm
          exact ⟨h11, hx, k, hf, hcf⟩
      · rintro ⟨h11, hx, k, hf, hcf⟩
        refine ⟨⟨m, v, fs, k, by simp, h11, hx, hf, hcf⟩, fun hx => ncont (hne _ hx (by simp)),
          fun c hx => nsend _ _ (hne _ hx (by simp)), ?_⟩
        rintro ⟨s, c, hx, -⟩
        exact nsend _ _ (hne _ hx (by simp))
    have hwait : ServerEvent.process (recvCount log) ∉ log ++ [.recvRequest (recvCount log) m v fs] ∧
        ServerEvent.finishProcessing (recvCount log) ∉
          log ++ [.recvRequest (recvCount log) m v fs] :=
      ⟨fun hx => nproc (hne _ hx (by simp)),
        fun hx => nproc (hI.finishProc _ (hne _ hx (by simp)))⟩
    have hsent : ∀ s c, ServerEvent.sendResponse (recvCount log) s c ∉
        log ++ [.recvRequest (recvCount log) m v fs] :=
      fun s c hx => nsend _ _ (hne _ hx (by simp))
    rcases hA with a | ⟨b, rfl⟩
    · refine ⟨⟨m, v, fs, by simp, Or.inl ⟨a.connect, a.safe, a.modern, fun _ => a.close, a.expects,
        a.upgrade⟩⟩, fun h => (by rw [a.error] at h; cases h), fun _ => a.due.trans hspec.symm,
        fun _ => hwait, fun h => (by rw [a.work] at h; cases h),
        fun h => (by rw [a.work] at h; cases h),
        ⟨fun h => (by rw [a.sent100] at h; cases h), fun ⟨c, hx⟩ => absurd hx (hsent 100 c)⟩,
        fun s c hx => absurd hx (hsent s c)⟩
    · refine ⟨⟨m, v, [], by simp, Or.inr ⟨rfl, b.error, b.work, b.due⟩⟩, fun _ => b.close,
        fun h => (by have := b.error; rw [h] at this; cases this), fun _ => hwait,
        fun h => (by rw [b.work] at h; cases h), fun h => (by rw [b.work] at h; cases h),
        ⟨fun h => (by rw [b.sent100] at h; cases h), fun ⟨c, hx⟩ => absurd hx (hsent 100 c)⟩,
        fun s c hx => absurd hx (hsent s c)⟩
  have hNk : ∀ k < r.pending.val, ∀ m' v' fs',
      ServerEvent.recvRequest (recvCount log) m v fs ≠
        .recvRequest (finalCount log + k) m' v' fs' := by
    intro k hk m' v' fs' he
    simp only [ServerEvent.recvRequest.injEq] at he
    omega
  refine ⟨?_, ?_, ?_, fun k hk => ?_, ?_, ?_, fun j => ?_, fun k hk inf hinf hcl => ?_,
    fun k hk hd => ?_⟩
  · rw [hrc, hfc, hpend']; omega
  · rw [hfc, hfirst, hins.first]; exact L.first
  · rw [hrc, hnext, hins.next, L.next]; omega
  · rw [hpend'] at hk
    by_cases e : k = r.pending.val
    · subst e
      refine ⟨info, hnew, ?_⟩
      rw [hfc, show finalCount log + r.pending.val = recvCount log by omega]
      exact hrow
    · obtain ⟨infok, hk0, hokk⟩ := L.rows k (by omega)
      refine ⟨infok, by rw [hold k (by omega)]; exact hk0, ?_⟩
      rw [hfc]
      exact hokk.snoc (fun m' v' fs' he => hNk k (by omega) m' v' fs' he) (by simp) (by simp)
        (by simp) (by simp)
  · show p.2.errors.val = cnt p.2.pending.val (errF p.2)
    rw [hpend', cnt_succ_last, herrs, hins.errors, L.errors']
    have h1 : errF p.2 r.pending.val = info.error.isSome := by simp [errF, hnew]
    rw [h1, cnt_congr r.pending.val (errF p.2) (errF r)
      (fun k hk => by simp only [errF, hold k hk])]
  · show p.2.unrepeatable.val = cnt p.2.pending.val (idemF p.2)
    rw [hpend', cnt_succ_last, hunrep, hins.unrepeatable, L.unrepeatable']
    have h1 : idemF p.2 r.pending.val = !info.traits.idempotent := by simp [idemF, hnew]
    rw [h1, cnt_congr r.pending.val (idemF p.2) (idemF r)
      (fun k hk => by simp only [idemF, hold k hk])]
    cases info.traits.idempotent <;> simp
  · rw [hfc, answered_snoc, L.answered]; simp
  · rw [hpend'] at hk ⊢
    by_cases e : k = r.pending.val
    · subst e
      rw [hnew] at hinf; cases hinf
      exact ⟨by rw [hstopreq]; exact hcl, rfl⟩
    · rw [hold k (by omega)] at hinf
      have := (L.lastClose k (by omega) inf hinf hcl).1
      rw [hsr] at this; cases this
  · rw [hpend'] at hk ⊢
    by_cases e : k = r.pending.val
    · rw [e]
    · rw [hfc] at hd
      exact absurd (specDue_snoc_mono (fun m' v' fs' he => hNk k (by omega) m' v' fs' he) hd)
        (hnodue k (by omega))

/-- `recvContent` of the newest request, for `content` and `content_end`: the
new state differs only in the newest row's due 100. -/
theorem content_core {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (hp : r'.pending = r.pending) (hst : r'.start = r.start) (hf : r'.first = r.first)
    (hn : r'.next_number = r.next_number) (he : r'.errors = r.errors)
    (hu : r'.unrepeatable = r.unrepeatable) (hsr : r'.stop_requests = r.stop_requests)
    (hsp : r'.stop_processing = r.stop_processing)
    (hrows : ∀ k < r.pending.val, k + 1 ≠ r.pending.val → rowAt r' k = rowAt r k)
    (hlast : 0 < r.pending.val → ∃ info info', rowAt r (r.pending.val - 1) = some info ∧
      rowAt r' (r.pending.val - 1) = some info' ∧ SameButDue info info') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨hc, hno, L⟩ := hI.opened hopen
  have hcount := L.count
  refine ⟨stepOk_open hc hno (fun _ _ _ he => (by cases he)) (fun _ _ _ _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he)) (fun i hd => ?_), ?_⟩
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    right; right; right; left
    congr 1; omega
  have hrc : recvCount (log ++ [.recvContent (recvCount log - 1)]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.recvContent (recvCount log - 1)]) = finalCount log := by
    rw [finalCount_append]; rfl
  refine RulesInv.ofGlobals hI.pos (by rw [hst]; exact hI.start) (by rw [hp]; exact hI.pend)
    (fun _ => ?_) (hI.globals.snoc (by simp) (fun _ _ _ he => (by cases he))
      (fun _ he => (by cases he)) (fun _ he => (by cases he))
      (fun j he => (by cases he; omega)))
    (by rw [hsp, hsr]; exact hI.procReq) (fun h => ?_)
  · refine Live.transfer L hrc hfc hp hf hn he hu (fun h => by rw [hsr]; exact h)
      (fun k hk => ?_) (fun j => by rw [answered_snoc]; simp)
      (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨info0, h0, hok⟩ := L.rows k hk
    by_cases hk1 : k + 1 = r.pending.val
    · obtain ⟨info, info', h1, h2, hs⟩ := hlast (by omega)
      have ek : k = r.pending.val - 1 := by omega
      subst ek
      rw [h1] at h0
      cases h0
      have e : recvCount log - 1 = finalCount log + (r.pending.val - 1) := by omega
      exact ⟨info0, info', h1, h2, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.1,
        by rw [e]; exact hok.content hs⟩
    · exact ⟨info0, info0, h0, by rw [hrows k hk hk1]; exact h0, rfl, rfl, rfl,
        hok.snoc (by simp) (by simp) (by simp) (by simp) (by simp; omega)⟩
  · rw [hsp] at h
    exact ⟨fun hx => hc (mem_snoc_ne hx (by simp)), noEnd_snoc_quiet hno (by simp) (by simp)⟩

/-- `recvContent`: content of the request being read, the newest. The engine
reads content only while processing has not stopped. -/
theorem content_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_ok r n r' hI.start hI.pend h with ⟨hr, hge⟩ | ⟨hoff, info, rows', hrow, rfl, hrowAt⟩
  · rw [hr]
    have hp0 : r.pending.val = 0 := by
      by_contra hne
      have := offOf_eq L n (r.pending.val - 1) (by omega) (by rw [hn]; congr 1; omega)
      omega
    exact content_core ch hI hopen hrecv rfl rfl rfl rfl rfl rfl rfl rfl (fun k hk _ => rfl)
      (fun h => by omega)
  · have hoe : offOf r n = r.pending.val - 1 :=
      offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
    apply content_core ch (r' := { r with rows := rows' }) hI hopen hrecv rfl rfl rfl rfl rfl rfl
      rfl rfl
    · intro k hk hk1
      rw [hrowAt k (by omega)]
      simp [show k ≠ offOf r n by omega]
    · intro hpos
      refine ⟨info, { info with expect := { info.expect with continue_due := false } },
        by rw [← hoe]; exact hrow, by rw [hrowAt _ (by omega)]; simp [hoe],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `recvContent` at the end of the content of the request being read. -/
theorem content_end_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64)
    (r' : connection.Rules P) (h : connection.Rules.content_end r n = ok r') :
    ServerStepOk ch true safe0 log (.recvContent (recvCount log - 1)) ∧
      RulesInv ch r' (log ++ [.recvContent (recvCount log - 1)]) := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_end_ok r n r' hI.start hI.pend h with ⟨hr, hge⟩ | ⟨hoff, info, rows', hrow, rfl, hrowAt⟩
  · rw [hr]
    have hp0 : r.pending.val = 0 := by
      by_contra hne
      have := offOf_eq L n (r.pending.val - 1) (by omega) (by rw [hn]; congr 1; omega)
      omega
    exact content_core ch hI hopen hrecv rfl rfl rfl rfl rfl rfl rfl rfl (fun k hk _ => rfl)
      (fun h => by omega)
  · have hoe : offOf r n = r.pending.val - 1 :=
      offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
    apply content_core ch (r' := { r with rows := rows' }) hI hopen hrecv rfl rfl rfl rfl rfl rfl
      rfl rfl
    · intro k hk hk1
      rw [hrowAt k (by omega)]
      simp [show k ≠ offOf r n by omega]
    · intro hpos
      refine ⟨info, { info with received := true, expect := { info.expect with continue_due := false } },
        by rw [← hoe]; exact hrow, by rw [hrowAt _ (by omega)]; simp [hoe],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The content of the request being read cannot be read to its end: it is
answered with an error later; no event now. -/
theorem content_failed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false) (hrecv : 0 < recvCount log)
    (n : U64) (hn : n.val = (recvCount log - 1) % 2 ^ 64) (reason : fictionet_engine_http1.Error) (status : U16)
    (r' : connection.Rules P) (h : connection.Rules.content_failed r n reason status = ok r') :
    RulesInv ch r' log := by
  obtain ⟨-, -, L⟩ := hI.opened hopen
  have hcount := L.count
  have hpP := hI.pend
  rcases content_failed_ok r n reason status r' hI.start hI.pend h with
    ⟨hr, -⟩ | ⟨hoff, info, rows', e', hrow, hr, he', hrowAt⟩
  · rw [hr]
    exact hI.flags true r.stop_processing (fun _ => rfl) (fun _ => rfl) id
  have hoe : offOf r n = r.pending.val - 1 :=
    offOf_eq L n _ (by omega) (by rw [hn]; congr 1; omega)
  subst hr
  refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_) hI.globals (fun _ => rfl)
    (fun h => hI.open_ h)
  have hr' : ∀ k < r.pending.val, k ≠ offOf r n →
      rowAt { r with rows := rows', errors := e', stop_requests := true } k = rowAt r k := by
    intro k hk hne; rw [hrowAt k (by omega)]; simp [hne]
  have hro : rowAt { r with rows := rows', errors := e', stop_requests := true } (offOf r n) =
      some (failedInfo info reason status) := by
    rw [hrowAt _ (by omega)]; simp
  refine ⟨L.count, L.first, L.next, fun k hk => ?_, ?_, ?_, L.answered, ?_, L.lastDue⟩
  · obtain ⟨info0, h0, hok⟩ := L.rows k hk
    by_cases e : k = offOf r n
    · subst e
      rw [hrow] at h0; cases h0
      exact ⟨_, hro, hok.failed reason status⟩
    · exact ⟨info0, by rw [hr' k hk e]; exact h0, hok⟩
  · show e'.val = cnt r.pending.val (errF _)
    have hu := cnt_update r.pending.val (errF r)
      (errF { r with rows := rows', errors := e', stop_requests := true }) (offOf r n) hoff
      (fun k hk hne => by simp only [errF, hr' k hk hne])
    have h1 : errF r (offOf r n) = info.error.isSome := by simp [errF, hrow]
    have h2 : errF { r with rows := rows', errors := e', stop_requests := true } (offOf r n) =
        true := by
      simp only [errF, hro]; unfold failedInfo; split <;> simp_all [Option.isSome_iff_ne_none]
    rw [h1, h2, ← L.errors'] at hu
    rw [he']
    cases hh : info.error <;> simp [hh] at hu ⊢ <;> omega
  · show r.unrepeatable.val = cnt r.pending.val (idemF _)
    rw [L.unrepeatable']
    apply cnt_congr
    intro k hk
    by_cases e : k = offOf r n
    · subst e; simp [idemF, hrow, hro, failedInfo]
    · simp only [idemF, hr' k hk e]
  · intro k hk inf hinf hc
    refine ⟨rfl, ?_⟩
    show k + 1 = r.pending.val
    by_cases e : k = offOf r n
    · omega
    · rw [hr' k hk e] at hinf
      exact (L.lastClose k hk inf hinf hc).2

/-- Reading stops: no event. -/
theorem end_requests_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.end_requests r = ok r') : RulesInv ch r' log := by
  unfold connection.Rules.end_requests at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true r.stop_processing (fun _ => rfl) (fun _ => rfl) id

/-- `process`: the server starts on request `n`. -/
theorem process_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.process r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ ∃ k, k % 2 ^ 64 = n.val ∧ finalCount log ≤ k ∧ k < recvCount log ∧
      ServerStepOk ch true safe0 log (.process k) ∧
      RulesInv ch p.2 (log ++ [.process k])) := by
  rcases process_ok r n p hI.start hI.pend h with
    ⟨h1, h2⟩ | ⟨h1, hsp, hoff, info, rows', hrow, hwait, herr, hsafe, hp2, hrowAt⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows _ hoff
  rw [hrow] at h0
  cases h0
  refine ⟨h1, finalCount log + offOf r n, offOf_num L n, by omega, by omega, ?_, ?_⟩
  · refine stepOk_open hc hno (fun _ _ _ he => (by cases he)) (fun _ _ _ _ he => (by cases he))
      (fun i he => ?_) (fun _ he => (by cases he)) (fun i hd => ?_)
    · cases he
      obtain ⟨m, v, fs, hm, hf⟩ := hok.recv
      refine ⟨⟨m, v, fs, hm⟩, (hok.waiting hwait).1,
        fun ha => by have := (L.answered _).mp ha; omega, fun j hj hcl => ?_,
        fun j hpj k' m' hk' hmeth => ?_⟩
      · obtain ⟨mj, vj, fsj, hmj, hclj⟩ := hcl
        by_cases hjF : j < finalCount log
        · obtain ⟨s, c, hs, hfin⟩ := (L.answered j).mpr hjF
          exact hno ⟨j, s, c, hs, Or.inl (Or.inr ⟨hfin, Or.inl ⟨mj, vj, fsj, hmj, hclj⟩⟩)⟩
        · obtain ⟨infoj, hj0, hokj⟩ := L.rows (j - finalCount log) (by omega)
          have e : finalCount log + (j - finalCount log) = j := by omega
          rw [e] at hokj
          obtain ⟨m2, v2, fs2, hm2, hf2⟩ := hokj.recv
          obtain ⟨rfl, rfl, rfl⟩ := hI.unique j _ _ _ _ _ _ hmj hm2
          have hclose : infoj.close = true := by
            cases herrj : infoj.error with
            | none => exact ((hf2.left_of_none herrj).2.2.2.1).mpr (closeRequired_of_close hclj)
            | some _ => exact hokj.errorClose (by simp [herrj])
          have := (L.lastClose _ (by omega) infoj hj0 hclose).2
          omega
      · obtain ⟨hpj1, hpj2, hpj3⟩ := hpj
        have hjr := hI.procRecv j hpj1
        obtain ⟨hge, hlt⟩ := pending_of L hjr hpj3
        obtain ⟨infoj, hj0, hokj⟩ := L.rows _ hlt
        have e : finalCount log + (j - finalCount log) = j := by omega
        rw [e] at hokj
        have hrun : infoj.work = .Running := by
          cases hwj : infoj.work
          · exact absurd hpj1 (hokj.waiting hwj).1
          · rfl
          · exact absurd (hokj.finished hwj).2 hpj2
        obtain ⟨hsj, hsi⟩ := hsafe _ hlt infoj hj0 hrun
        obtain ⟨vx, fsx, hmx⟩ := hmeth
        rcases hk' with rfl | rfl
        · obtain ⟨m2, v2, fs2, hm2, hf2⟩ := hokj.recv
          obtain ⟨rfl, -, -⟩ := hI.unique _ _ _ _ _ _ _ hmx hm2
          rcases hf2 with ⟨-, h2, -⟩ | ⟨-, -, hw2, -⟩
          · have e2 : safeMethodKnown safe0 m' = infoj.traits.safe := h2.symm
            rw [e2]; exact hsj
          · rw [hw2] at hrun; cases hrun
        · obtain ⟨rfl, -, -⟩ := hI.unique _ _ _ _ _ _ _ hmx hm
          have e2 : safeMethodKnown safe0 m' = info.traits.safe :=
            (hf.left_of_none herr).2.1.symm
          rw [e2]; exact hsi
    · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
      right; left; congr 1; omega
  · rw [hp2] at hrowAt ⊢
    have hrc : recvCount (log ++ [.process (finalCount log + offOf r n)]) = recvCount log := by
      rw [recvCount_append]; rfl
    have hfc : finalCount (log ++ [.process (finalCount log + offOf r n)]) = finalCount log := by
      rw [finalCount_append]; rfl
    refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_)
      (hI.globals.snoc (by simp) (fun _ _ _ he => (by cases he))
        (fun j he => (by cases he; omega)) (fun _ he => (by cases he))
        (fun _ he => (by cases he)))
      hI.procReq (fun _ => ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc_quiet hno (by simp) (by simp)⟩)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl id (fun k hk => ?_)
      (fun j => by rw [answered_snoc]; simp) (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = offOf r n
    · subst e
      rw [hrow] at hk0; cases hk0
      exact ⟨info, { info with work := .Running }, hrow, by rw [hrowAt _ (by omega)]; simp,
        rfl, rfl, rfl, hokk.started hwait herr⟩
    · refine ⟨infok, infok, hk0, by rw [hrowAt _ (by omega)]; simp [e]; exact hk0, rfl, rfl, rfl,
        hokk.snoc (by simp) (by simp; omega) (by simp) (by simp) (by simp)⟩

/-- `finishProcessing`: the server finished processing request `n`. -/
theorem processed_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (n : U64) (p : Bool × connection.Rules P)
    (h : connection.Rules.processed r n = ok p) :
    (p.1 = false ∧ p.2 = r) ∨
    (p.1 = true ∧ ∃ k, k % 2 ^ 64 = n.val ∧ finalCount log ≤ k ∧ k < recvCount log ∧
      ServerStepOk ch true safe0 log (.finishProcessing k) ∧
      RulesInv ch p.2 (log ++ [.finishProcessing k])) := by
  rcases processed_ok r n p hI.start hI.pend h with
    ⟨h1, h2⟩ | ⟨h1, hsp, hoff, info, rows', hrow, hrun, hp2, hrowAt⟩
  · exact Or.inl ⟨h1, h2⟩
  right
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows _ hoff
  rw [hrow] at h0
  cases h0
  refine ⟨h1, finalCount log + offOf r n, offOf_num L n, by omega, by omega, ?_, ?_⟩
  · refine stepOk_open hc hno (fun _ _ _ he => (by cases he)) (fun _ _ _ _ he => (by cases he))
      (fun _ he => (by cases he)) (fun i he => ?_) (fun i hd => ?_)
    · cases he
      exact hok.running hrun
    · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
      right; right; left; congr 1; omega
  · rw [hp2] at hrowAt ⊢
    have hrc : recvCount (log ++ [.finishProcessing (finalCount log + offOf r n)]) =
        recvCount log := by
      rw [recvCount_append]; rfl
    have hfc : finalCount (log ++ [.finishProcessing (finalCount log + offOf r n)]) =
        finalCount log := by
      rw [finalCount_append]; rfl
    refine RulesInv.ofGlobals hI.pos hI.start hI.pend (fun _ => ?_)
      (hI.globals.snoc (by simp) (fun _ _ _ he => (by cases he))
        (fun _ he => (by cases he)) (fun j he => (by cases he; exact (hok.running hrun).1))
        (fun _ he => (by cases he)))
      hI.procReq (fun _ => ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc_quiet hno (by simp) (by simp)⟩)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl id (fun k hk => ?_)
      (fun j => by rw [answered_snoc]; simp) (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = offOf r n
    · subst e
      rw [hrow] at hk0; cases hk0
      exact ⟨info, { info with work := .Finished }, hrow, by rw [hrowAt _ (by omega)]; simp,
        rfl, rfl, rfl, hokk.done hrun⟩
    · refine ⟨infok, infok, hk0, by rw [hrowAt _ (by omega)]; simp [e]; exact hk0, rfl, rfl, rfl,
        hokk.snoc (by simp) (by simp) (by simp; omega) (by simp) (by simp)⟩

/-- `sendResponse` of an interim response (not 101) to the oldest request, after
`interim_allowed`. One other than 100 goes only when the request is not owed
its 100 (the engine sends the 100 first). -/
theorem interim_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (closes : Bool)
    (hallowed : connection.Rules.interim_allowed r closes = ok true)
    (s : U16) (h1xx : isInformational s.val = true) (h101 : s.val ≠ 101)
    (hfirst : s.val ≠ 100 → ∀ info, rowAt r 0 = some info → info.expect.continue_due = false)
    (r' : connection.Rules P) (h : connection.Rules.interim_sent r s closes = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val closes) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val closes]) := by
  obtain ⟨info, ⟨hsp, hrow0, hpn, hst, herr⟩, hmod, -⟩ := interim_allowed_ok r closes hallowed
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, hf0⟩ := hok.recv
  have hleft := hf0.left_of_none herr
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he)) (fun i hd => ?_), ?_⟩
  · cases he
    refine ⟨⟨m0, v0, fs0, hm0⟩, fun ha => by have := (L.answered _).mp ha; omega,
      fun j hj => (L.answered j).mpr hj, fun _ m v fs hm => ?_, fun h => absurd h h101⟩
    obtain ⟨-, rfl, -⟩ := hI.unique _ _ _ _ _ _ _ hm hm0
    exact atLeast11_ne_http10 (by rw [← hleft.2.2.1]; exact hmod)
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    subst hi
    left
    by_cases h100 : s.val = 100
    · exact ⟨s.val, closes, rfl, Or.inl h100⟩
    · exfalso
      have hcd := hfirst h100 info hrow0
      have := (hok.due herr).mpr (continueDue_specDue hd)
      rw [hcd] at this; cases this
  have hrc : recvCount (log ++ [.sendResponse (finalCount log) s.val closes]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.sendResponse (finalCount log) s.val closes]) =
      finalCount log := by
    rw [finalCount_append, finalCount_interim h1xx]; rfl
  have hg := hI.globals.snoc (log := log) (e := .sendResponse (finalCount log) s.val closes)
    (by simp) (fun j _ _ he => by cases he; omega) (fun _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he))
  have hans : ∀ j, ServerEvent.answered (log ++ [.sendResponse (finalCount log) s.val closes]) j ↔
      ServerEvent.answered log j := by
    intro j; rw [answered_snoc]
    constructor
    · rintro (h | ⟨s', c', hh, hi⟩)
      · exact h
      · simp only [ServerEvent.sendResponse.injEq] at hh; rw [← hh.2.1, h1xx] at hi; cases hi
    · exact Or.inl
  have hopen : ∀ (r'' : connection.Rules P), r''.stop_processing = (r.stop_processing || closes) →
      r''.stop_processing = false →
      ServerEvent.close ∉ log ++ [.sendResponse (finalCount log) s.val closes] ∧
      NoEnd ch (log ++ [.sendResponse (finalCount log) s.val closes]) := by
    intro r'' e1 e2
    rw [e1, hsp] at e2
    simp only [Bool.false_or] at e2
    subst e2
    refine ⟨fun hx => hc (mem_snoc_ne hx (by simp)), noEnd_snoc hno ?_ (fun _ _ _ _ _ _ _ => by simp)⟩
    intro i s' c he
    simp only [ServerEvent.sendResponse.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rintro (hcl | hsw)
    · rcases hcl with hcl | ⟨hi, -⟩
      · cases hcl
      · rw [h1xx] at hi; cases hi
    · rcases hsw with hsw | ⟨hsw, -⟩
      · exact h101 hsw
      · rw [informational_not_successful h1xx] at hsw; cases hsw
  rcases interim_sent_ok r s closes r' hst (by omega) h with
    ⟨h100, hr'⟩ | ⟨h100, info1, rows', hrow1, hr', hrowAt⟩
  · subst hr'
    refine RulesInv.ofGlobals hI.pos hst hpP (fun _ => ?_) hg
      (fun hs => by simp only [hsp, Bool.false_or] at hs; simp [hs])
      (hopen _ rfl)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl (fun h => by simp [h]) (fun k hk => ?_)
      hans (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    refine ⟨infok, infok, hk0, hk0, rfl, rfl, rfl, ?_⟩
    by_cases e : k = 0
    · subst e
      rw [Nat.add_zero] at hokk ⊢
      exact hokk.interim h1xx h101 h100
    · exact hokk.snoc (by simp) (by simp) (by simp) (by simp; omega) (by simp)
  · subst hr'
    rw [hrow0] at hrow1
    cases hrow1
    refine RulesInv.ofGlobals hI.pos hst hpP (fun _ => ?_) hg
      (fun hs => by simp only [hsp, Bool.false_or] at hs; simp [hs])
      (hopen _ rfl)
    refine Live.transfer L hrc hfc rfl rfl rfl rfl rfl (fun h => by simp [h]) (fun k hk => ?_)
      hans (fun n hd => specDue_snoc_mono (by simp) hd)
    obtain ⟨infok, hk0, hokk⟩ := L.rows k hk
    by_cases e : k = 0
    · subst e
      rw [hrow0] at hk0
      cases hk0
      rw [Nat.add_zero] at hokk ⊢
      refine ⟨info, { info with expect := { info.expect with sent100 := true, continue_due := false } },
        hrow0, by rw [hrowAt 0 (by omega)]; simp, rfl, rfl, rfl, ?_⟩
      rw [h100]
      exact hokk.continue
    · refine ⟨infok, infok, hk0, by rw [hrowAt k (by omega)]; simp [e]; exact hk0, rfl, rfl, rfl,
        hokk.snoc (by simp) (by simp) (by simp) (by simp; omega) (by simp)⟩

/-- A final response to the oldest request, for `final_sent` after
`final_allowed` and for an error response: the oldest row leaves. -/
theorem final_core {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hsp : r.stop_processing = false) {info : connection.Info}
    (hrow0 : rowAt r 0 = some info) (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (s : Nat) (cl : Bool) (hfinal : isInformational s = false)
    (h : connection.Rules.final_sent r cl = ok r')
    (hend : cl = false →
      ¬ (ServerEvent.closesAfter ch (log ++ [.sendResponse (finalCount log) s cl])
          (finalCount log) s cl ∨
        ServerEvent.switchesAt (log ++ [.sendResponse (finalCount log) s cl]) (finalCount log) s)) :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s cl) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s cl]) := by
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, -⟩ := hok.recv
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he)) (fun i hd => ?_), ?_⟩
  · cases he
    refine ⟨⟨m0, v0, fs0, hm0⟩, fun ha => by have := (L.answered _).mp ha; omega,
      fun j hj => (L.answered j).mpr hj, fun hi => (by rw [hfinal] at hi; cases hi),
      fun h101 => (by rw [h101] at hfinal; cases hfinal)⟩
  · obtain ⟨hi, hp1⟩ := continueDue_oldest hI L hd
    subst hi
    exact Or.inl ⟨s, cl, rfl, Or.inr hfinal⟩
  obtain ⟨r1, hrm, hr'⟩ := final_sent_ok r cl r' h
  rcases remove_oldest_ok r r1 hrm with ⟨-, hn | hn⟩ | ⟨info1, hR⟩
  · omega
  · omega
  have e1 : info = info1 := by have := hR.row; rw [hrow0] at this; exact Option.some.inj this
  subst e1
  subst hr'
  have hrc : recvCount (log ++ [.sendResponse (finalCount log) s cl]) = recvCount log := by
    rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.sendResponse (finalCount log) s cl]) = finalCount log + 1 := by
    rw [finalCount_append, finalCount_final hfinal]
  have hrow' : ∀ k, rowAt { r1 with stop_requests := r1.stop_requests || cl, stop_processing := r1.stop_processing || cl } k = rowAt r (k + 1) :=
    fun k => rowAt_removed hR k
  refine RulesInv.ofGlobals hI.pos (by rw [show _ = _ from hR.start]; exact Nat.mod_lt _ hI.pos)
    (by show r1.pending.val ≤ P.val; rw [hR.pending]; omega) (fun _ => ?_)
    (hI.globals.snoc (by simp) (fun j _ _ he => by cases he; omega) (fun _ he => (by cases he))
      (fun _ he => (by cases he)) (fun _ he => (by cases he)))
    (fun hs => by
      show (r1.stop_requests || cl) = true
      have : (r1.stop_processing || cl) = true := hs
      rw [hR.stopProc, hsp, Bool.false_or] at this
      simp [this])
    (fun hs => by
      have : (r1.stop_processing || cl) = false := hs
      rw [hR.stopProc, hsp, Bool.false_or] at this
      exact ⟨fun hx => hc (mem_snoc_ne hx (by simp)),
        noEnd_snoc hno (fun i s' c he => by
          simp only [ServerEvent.sendResponse.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact hend this) (fun _ _ _ _ _ _ _ => by simp)⟩)
  have hpend' : r1.pending.val = r.pending.val - 1 := hR.pending
  refine ⟨?_, ?_, ?_, fun k hk => ?_, ?_, ?_, fun j => ?_, fun k hk inf hinf hcl => ?_,
    fun k hk hd => ?_⟩
  · show recvCount _ = finalCount _ + r1.pending.val
    rw [hrc, hfc, hpend']; omega
  · show r1.first.val = _
    rw [hR.first, hfc, L.first]; omega
  · show r1.next_number.val = _
    rw [hR.next, hrc]; exact L.next
  · change k < r1.pending.val at hk
    obtain ⟨infok, hk0, hokk⟩ := L.rows (k + 1) (by omega)
    refine ⟨infok, by rw [hrow']; exact hk0, ?_⟩
    rw [hfc, show finalCount log + 1 + k = finalCount log + (k + 1) by omega]
    exact hokk.snoc (by simp) (by simp) (by simp) (by simp) (by simp)
  · show r1.errors.val = cnt r1.pending.val (errF _)
    have hsplit := cnt_succ_first (r.pending.val - 1) (errF r)
    rw [show r.pending.val - 1 + 1 = r.pending.val by omega, ← L.errors'] at hsplit
    have h0 : errF r 0 = info.error.isSome := by simp [errF, hrow0]
    rw [h0] at hsplit
    rw [hR.errors, hpend']
    have hc : cnt (r.pending.val - 1) (errF { r1 with stop_requests := r1.stop_requests || cl, stop_processing := r1.stop_processing || cl }) =
        cnt (r.pending.val - 1) (fun k => errF r (k + 1)) :=
      cnt_congr _ _ _ (fun k _ => by simp only [errF, hrow'])
    rw [hc]
    cases hh : info.error.isSome <;> simp [hh] at hsplit ⊢ <;> (try split_ifs) <;> omega
  · show r1.unrepeatable.val = cnt r1.pending.val (idemF _)
    have hsplit := cnt_succ_first (r.pending.val - 1) (idemF r)
    rw [show r.pending.val - 1 + 1 = r.pending.val by omega, ← L.unrepeatable'] at hsplit
    have h0 : idemF r 0 = !info.traits.idempotent := by simp [idemF, hrow0]
    rw [h0] at hsplit
    rw [hR.unrepeatable, hpend']
    have hc : cnt (r.pending.val - 1) (idemF { r1 with stop_requests := r1.stop_requests || cl, stop_processing := r1.stop_processing || cl }) =
        cnt (r.pending.val - 1) (fun k => idemF r (k + 1)) :=
      cnt_congr _ _ _ (fun k _ => by simp only [idemF, hrow'])
    rw [hc]
    cases hh : info.traits.idempotent <;> simp [hh] at hsplit ⊢ <;> (try split_ifs) <;> omega
  · rw [answered_snoc, hfc, L.answered]
    constructor
    · rintro (h | ⟨s', c', hh, -⟩)
      · omega
      · simp only [ServerEvent.sendResponse.injEq] at hh; omega
    · intro hj
      by_cases e : j < finalCount log
      · exact Or.inl e
      · exact Or.inr ⟨s, cl, by simp; omega, hfinal⟩
  · change k < r1.pending.val at hk
    rw [hrow'] at hinf
    obtain ⟨a, b⟩ := L.lastClose (k + 1) (by omega) inf hinf hcl
    refine ⟨by show (r1.stop_requests || cl) = true; rw [hR.stopReq, a]; rfl, ?_⟩
    show k + 1 = r1.pending.val
    omega
  · change k < r1.pending.val at hk
    show k + 1 = r1.pending.val
    rw [hfc, show finalCount log + 1 + k = finalCount log + (k + 1) by omega] at hd
    have := L.lastDue (k + 1) (by omega) (specDue_snoc_mono (by simp) hd)
    omega

/-- `sendResponse` of a final response to the oldest request, after
`final_allowed`: not 1xx, not a 2xx to CONNECT (that is a tunnel), and with
"close" when the request needs it. -/
theorem final_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (cl : Bool)
    (hallowed : connection.Rules.final_allowed r cl = ok true)
    (s : U16) (hfinal : isInformational s.val = false)
    (htunnel : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect → isSuccessful s.val = false)
    (hclose : ∀ info, rowAt r 0 = some info → info.close = true → cl = true)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r cl = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val cl) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val cl]) := by
  obtain ⟨info, ⟨hsp, hrow0, hpn, hst, herr⟩, -⟩ := final_allowed_ok r cl hallowed
  obtain ⟨-, -, L⟩ := hI.opened hsp
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, hf0⟩ := hok.recv
  have hleft := hf0.left_of_none herr
  refine final_core ch hI hsp hrow0 hpn hst s.val cl hfinal h (fun hcl => ?_)
  subst hcl
  have hnc : info.close = false := by
    cases e : info.close
    · rfl
    · exact absurd (hclose info hrow0 e) (by simp)
  rintro (hca | hsw)
  · rcases hca with hca | ⟨-, ⟨m, v, fs, hm, hcl⟩ | ⟨m, v, fs, hm, hcl⟩⟩
    · cases hca
    · obtain ⟨-, rfl, rfl⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hm0
      have := hleft.2.2.2.1.mpr (closeRequired_of_close hcl)
      rw [hnc] at this; cases this
    · obtain ⟨-, rfl, rfl⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hm0
      have := hleft.2.2.2.1.mpr hcl
      rw [hnc] at this; cases this
  · rcases hsw with h101 | ⟨hsucc, v, fs, hm⟩
    · rw [h101] at hfinal; cases hfinal
    · obtain ⟨rfl, -, -⟩ := hI.unique _ _ _ _ _ _ _ (mem_snoc_ne hm (by simp)) hm0
      have := htunnel info hrow0 (hleft.1.mpr rfl)
      rw [hsucc] at this; cases this

/-- `sendResponse` of the error response the oldest request is owed, with
"close". The engine sends it while processing has not stopped. -/
theorem error_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hopen : r.stop_processing = false)
    (reason : fictionet_engine_http1.Error) (s : U16)
    (herr : ∃ info, rowAt r 0 = some info ∧ info.error = some (reason, s))
    (hpend : 0 < r.pending.val) (hfinal : isInformational s.val = false)
    (r' : connection.Rules P) (h : connection.Rules.final_sent r true = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val true) ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val true]) := by
  obtain ⟨info, hrow0, herr⟩ := herr
  exact final_core ch hI hopen hrow0 (by omega) hI.start s.val true hfinal h
    (fun h => by cases h)

/-- The state after a response that ends HTTP/1.1 on the connection and the
close after it. -/
theorem switch_inv {r r' : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hpn : r.pending.val ≠ 0) (hst : r.start.val < P.val)
    (hF : finalCount log < recvCount log) (h : connection.Rules.switched r = ok r')
    (s : Nat) (c : Bool) :
    RulesInv ch r' (log ++ [.sendResponse (finalCount log) s c, .close]) := by
  obtain ⟨r1, hrm, rfl⟩ := switched_ok r r' h
  rcases remove_oldest_ok r r1 hrm with ⟨-, hn | hn⟩ | ⟨info1, hR⟩
  · omega
  · omega
  have hg := (hI.globals.snoc (log := log) (e := .sendResponse (finalCount log) s c) (by simp)
    (fun j _ _ he => by cases he; omega) (fun _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he))).snoc (e := .close) (by simp)
    (fun _ _ _ he => (by cases he)) (fun _ he => (by cases he)) (fun _ he => (by cases he))
    (fun _ he => (by cases he))
  rw [List.append_assoc] at hg
  have hpP := hI.pend
  exact RulesInv.ofGlobals hI.pos (by show r1.start.val < P.val; rw [hR.start]; exact Nat.mod_lt _ hI.pos)
    (by show r1.pending.val ≤ P.val; rw [hR.pending]; omega) (fun hc => absurd (by simp) hc) hg
    (fun _ => rfl) (fun h => by cases h)

/-- A 101 to the oldest request, after `upgrade_allowed`, then the end of
HTTP/1.1 on the connection (`close`, RFC 9110 7.8). -/
theorem upgrade_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.upgrade_allowed r = ok true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) 101 false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) 101 false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) 101 false, .close]) := by
  obtain ⟨info, ⟨hsp, hrow0, hpn, hst, herr⟩, hmod, -, hexp, -⟩ := upgrade_allowed_ok r hallowed
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, hf0⟩ := hok.recv
  have hleft := hf0.left_of_none herr
  have h100 : hasExpect100 fs0 → ∃ c, ServerEvent.sendResponse (finalCount log) 100 c ∈ log :=
    fun hx => hok.sent100.mp (hexp (hleft.2.2.2.2.1.mpr hx))
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he)) (fun i hd => ?_), close_step ?_,
    switch_inv ch hI hpn hst (by omega) h 101 false⟩
  · cases he
    refine ⟨⟨m0, v0, fs0, hm0⟩, fun ha => by have := (L.answered _).mp ha; omega,
      fun j hj => (L.answered j).mpr hj, fun _ m v fs hm => ?_, fun _ m v fs hm _ hx => ?_⟩
    · obtain ⟨-, rfl, -⟩ := hI.unique _ _ _ _ _ _ _ hm hm0
      exact atLeast11_ne_http10 (by rw [← hleft.2.2.1]; exact hmod)
    · obtain ⟨-, -, rfl⟩ := hI.unique _ _ _ _ _ _ _ hm hm0
      exact h100 hx
  · obtain ⟨hi, -⟩ := continueDue_oldest hI L hd
    subst hi
    exfalso
    obtain ⟨⟨m, v, fs, k, hm, -, hx, -⟩, -, hn100, -⟩ := hd
    obtain ⟨-, -, rfl⟩ := hI.unique _ _ _ _ _ _ _ hm hm0
    obtain ⟨c, hc100⟩ := h100 hx
    exact hn100 c hc100
  · intro hx
    exact hc (mem_snoc_ne hx (by simp))

-- The proof does not need `hconnect`: any 2xx after `tunnel_allowed` meets the rules.
set_option linter.unusedVariables false in
/-- A 2xx to the oldest request, a CONNECT, after `tunnel_allowed`, then the
end of HTTP/1.1 on the connection (`close`, RFC 9110 9.3.6). -/
theorem tunnel_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hallowed : connection.Rules.tunnel_allowed r = ok true)
    (hconnect : ∀ info, rowAt r 0 = some info →
      info.asked = fictionet_proto_http1.http1.head.Asked.Connect)
    (s : U16) (h2xx : isSuccessful s.val = true)
    (r' : connection.Rules P) (h : connection.Rules.switched r = ok r') :
    ServerStepOk ch true safe0 log (.sendResponse (finalCount log) s.val false) ∧
      ServerStepOk ch true safe0 (log ++ [.sendResponse (finalCount log) s.val false]) .close ∧
      RulesInv ch r' (log ++ [.sendResponse (finalCount log) s.val false, .close]) := by
  obtain ⟨info, ⟨hsp, hrow0, hpn, hst, herr⟩, -⟩ := tunnel_allowed_ok r hallowed
  obtain ⟨hc, hno, L⟩ := hI.opened hsp
  have hcount := L.count
  have hpP := hI.pend
  obtain ⟨info0, h0, hok⟩ := L.rows 0 (by omega)
  rw [hrow0] at h0
  cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨m0, v0, fs0, hm0, -⟩ := hok.recv
  have hfin := successful_not_informational h2xx
  refine ⟨stepOk_open hc hno (fun i s' c he => ?_) (fun _ _ _ _ he => (by cases he))
    (fun _ he => (by cases he)) (fun _ he => (by cases he)) (fun i hd => ?_), close_step ?_,
    switch_inv ch hI hpn hst (by omega) h s.val false⟩
  · cases he
    refine ⟨⟨m0, v0, fs0, hm0⟩, fun ha => by have := (L.answered _).mp ha; omega,
      fun j hj => (L.answered j).mpr hj, fun hi => (by rw [hfin] at hi; cases hi),
      fun h101 => (by rw [h101] at hfin; cases hfin)⟩
  · obtain ⟨hi, -⟩ := continueDue_oldest hI L hd
    subst hi
    exact Or.inl ⟨s.val, false, rfl, Or.inr hfin⟩
  · intro hx
    exact hc (mem_snoc_ne hx (by simp))

/-- The server half-closes, or HTTP ends: no event (the close is logged when
the stream is told). -/
theorem half_close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.half_close r = ok r') : RulesInv ch r' log := by
  unfold connection.Rules.half_close at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true true (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)

theorem close_spec {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (r' : connection.Rules P)
    (h : connection.Rules.close r = ok r') : RulesInv ch r' log := by
  unfold connection.Rules.close at h
  have h := ok_eq_ok.mp h
  subst h
  exact hI.flags true true (fun _ => rfl) (fun _ => rfl) (fun h => by cases h)

/-- The `close` event, when the stream is told to finish or close: processing
has stopped, and HTTP/1.1 had not ended before. -/
theorem close_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log) (hstop : r.stop_processing = true)
    (hnot : ServerEvent.close ∉ log) :
    ServerStepOk ch true safe0 log .close ∧ RulesInv ch r (log ++ [.close]) := by
  refine ⟨close_step hnot, ?_⟩
  have hrc : recvCount (log ++ [.close]) = recvCount log := by rw [recvCount_append]; rfl
  refine ⟨hI.pos, hI.start, hI.pend, fun hc => absurd (by simp) hc, ?_, ?_, ?_, ?_, ?_, ?_,
    hI.procReq, fun hs => by rw [hstop] at hs; cases hs⟩
  · intro j m v fs hm; rw [hrc]; exact hI.recvLt j m v fs (mem_snoc_ne hm (by simp))
  · intro j m v fs m' v' fs' h1 h2
    exact hI.unique j m v fs m' v' fs' (mem_snoc_ne h1 (by simp)) (mem_snoc_ne h2 (by simp))
  · intro j s c hm; rw [hrc]; exact hI.sentRecv j s c (mem_snoc_ne hm (by simp))
  · intro j hm; rw [hrc]; exact hI.procRecv j (mem_snoc_ne hm (by simp))
  · intro j hm; exact List.mem_append_left _ (hI.finishProc j (mem_snoc_ne hm (by simp)))
  · intro j hm; rw [hrc]; exact hI.contentRecv j (mem_snoc_ne hm (by simp))

/-- The `peerClosed` event: the client closed the connection, or it failed.
It comes once after a close, and never after a switch (the connection is
handed over then). -/
theorem peer_event {r : connection.Rules P} {log : List ServerEvent}
    (hI : RulesInv ch r log)
    (honce : ServerEvent.close ∈ log → ServerEvent.peerClosed ∉ log)
    (hnoswitch : ¬ ∃ i s c, ServerEvent.sendResponse i s c ∈ log ∧ ServerEvent.switchesAt log i s) :
    ServerStepOk ch true safe0 log .peerClosed ∧ RulesInv ch r (log ++ [.peerClosed]) := by
  refine ⟨⟨fun h => ⟨rfl, honce h⟩, fun h => absurd h hnoswitch, fun _ _ _ he => (by cases he),
    fun _ _ _ _ he => (by cases he), fun _ he => (by cases he), fun _ he => (by cases he),
    fun _ => Or.inr rfl,
    fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, ?_⟩
  have hrc : recvCount (log ++ [.peerClosed]) = recvCount log := by rw [recvCount_append]; rfl
  have hfc : finalCount (log ++ [.peerClosed]) = finalCount log := by
    rw [finalCount_append]; rfl
  refine ⟨hI.pos, hI.start, hI.pend, fun hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.procReq,
    fun hs => ⟨fun h => (hI.open_ hs).1 (mem_snoc_ne h (by simp)),
      noEnd_snoc_quiet (ch := ch) (hI.open_ hs).2 (by simp) (by simp)⟩⟩
  · have L := hI.live (fun h => hc (List.mem_append_left _ h))
    refine ⟨by rw [hrc, hfc]; exact L.count, by rw [hfc]; exact L.first, by rw [hrc]; exact L.next,
      fun k hk => ?_, L.errors, L.unrepeatable, fun j => ?_, L.lastClose, fun k hk hd => ?_⟩
    · obtain ⟨info, hr, hok⟩ := L.rows k hk
      exact ⟨info, hr, by rw [hfc]; exact hok.snoc (by simp) (by simp) (by simp) (by simp) (by simp)⟩
    · rw [answered_snoc, hfc, ← L.answered j]; simp
    · rw [hfc] at hd; exact L.lastDue k hk (specDue_snoc_mono (by simp) hd)
  · intro j m v fs hm; rw [hrc]; exact hI.recvLt j m v fs (mem_snoc_ne hm (by simp))
  · intro j m v fs m' v' fs' h1 h2
    exact hI.unique j m v fs m' v' fs' (mem_snoc_ne h1 (by simp)) (mem_snoc_ne h2 (by simp))
  · intro j s c hm; rw [hrc]; exact hI.sentRecv j s c (mem_snoc_ne hm (by simp))
  · intro j hm; rw [hrc]; exact hI.procRecv j (mem_snoc_ne hm (by simp))
  · intro j hm; exact List.mem_append_left _ (hI.finishProc j (mem_snoc_ne hm (by simp)))
  · intro j hm; rw [hrc]; exact hI.contentRecv j (mem_snoc_ne hm (by simp))

/-! ## Axioms -/

#print axioms new_inv
#print axioms receive_request_spec
#print axioms content_spec
#print axioms content_end_spec
#print axioms content_failed_spec
#print axioms end_requests_spec
#print axioms process_spec
#print axioms processed_spec
#print axioms interim_spec
#print axioms final_spec
#print axioms error_spec
#print axioms upgrade_spec
#print axioms tunnel_spec
#print axioms half_close_spec
#print axioms close_spec
#print axioms close_event
#print axioms peer_event

end Http1EngineRules
