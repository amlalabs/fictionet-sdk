import TlsRunKeys
import TlsHistory

/-! # The receive frames of a run

`Tls.ConnectionRunOk` reads a connection as a list of `Tls.ReceiveFrame`s
(RFC 8446 sections 4 and 5): each frame is one record this endpoint read,
with the records and handshake messages it sent since the previous read.
This file builds that list from a labeled run, `LabeledRun.frames`.

Frames rule (Fable, tls-a1-alerts-tick-decision-fable-20261118.md): one
frame per record step that delivered or dropped its record, and the frames
stop at the first record step that did neither. A record step that fails
the connection (a rejected record, a peer's fatal alert) is not a frame
here; terminal frames follow the split's decision 5.

The sent side follows the wire, not the sealing. A step seals records
(`LabeledRun.sealed`) and may hold some of them (`Emit.held`); they leave
in order, as later steps emit them (RFC 8446 section 5.3: the sequence
number is implicit, so records leave in the order they were sealed). A
frame's `sentRecords` are the records that left since the previous read,
and its `sentMessages` the own messages whose last byte left with them
(sections 4.4.4 and 5.1). A client also notes what it received that decides
its keys (`Tls.SendEv.recvServerHello` and the others), right after the
read, before any later record leaves.

The chunking of a handshake send is not visible on the wire (padding hides
the plaintext length), so `LabeledRun.chunks` takes it from the step: a
chunking with each chunk's own `SendRecord` whose wires are the wires the
step emitted or held (`StepChunks`). -/

namespace TlsEngine

noncomputable section

open Classical

/-! ## Handshake sends, chunk by chunk -/

/-- `SendChunks` with its chunks named: chunk `i` is sealed into wire
record `i`. -/
inductive SendChunksAs (w : Codec) (k : Crypto) (cfg : Config) :
    State → List Bytes → State → List Bytes → Prop where
  | done (c : State) : SendChunksAs w k cfg c [] c []
  | more (c d e : State) (chunk wire : Bytes) (chunks wires : List Bytes) :
      chunk ≠ [] → SendRecord w k cfg c 22 chunk d wire →
      SendChunksAs w k cfg d chunks e wires →
      SendChunksAs w k cfg c (chunk :: chunks) e (wire :: wires)

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem SendChunks.named {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) :
    ∃ chunks wires, chunks.flatten = bytes ∧ effects = wires.map Effect.wire ∧
      SendChunksAs w k cfg c chunks d wires := by
  induction sent with
  | done c => exact ⟨[], [], rfl, rfl, .done c⟩
  | more c d e chunk rest wire effects ne sr _ ih =>
    obtain ⟨chunks, wires, flat, eff, named⟩ := ih
    exact ⟨chunk :: chunks, wire :: wires, by simp [flat], by simp [eff],
      .more c d e chunk wire chunks wires ne sr named⟩

/-- The wire records among effects, in order. -/
def wiresOf (effects : List Effect) : List Bytes :=
  effects.filterMap fun e => match e with
    | .wire bytes => some bytes
    | _ => none

/-- The handshake bytes an input sends (section 4: each message's encoding,
in order). -/
def sentBytes (w : Codec) : Input → Bytes
  | .send m => w.encode m
  | .sendFlight ms => ms.flatMap w.encode
  | _ => []

/-- The own handshake events an input sends. -/
def sentEvents (cfg : Config) : Input → List Tls.HandshakeEvent
  | .send m => [messageEvent cfg.side m]
  | .sendFlight ms => ms.map (messageEvent cfg.side)
  | _ => []

/-! ## The records a step seals -/

/-- One record a step sealed: the protocol's sender event for it, and the
own handshake messages whose last byte it carries (RFC 8446 sections 4.4.4
and 5.1: a fragmented message is sent when its last byte is). -/
structure SealedRec where
  ev : Tls.SendEv
  done : List Tls.HandshakeEvent

/-- Section 5.1: the records of a handshake send. A chunk covers the stream
from `start` to `start + chunk.length`; its record carries the messages
overlapping that interval (`Tls.overlappingKinds`) and completes the
messages that end in it. -/
def handshakeRecs (key : Tls.TrafficKey) (es : List Tls.HandshakeEvent) :
    Nat → List (Bytes × Bytes) → List SealedRec
  | _, [] => []
  | start, (chunk, wire) :: rest =>
    let stop := start + chunk.length
    let msgs := Tls.historyMessages es
    ⟨.record key (.handshake (Tls.overlappingKinds msgs start stop)) wire,
      ((List.range es.length).filter fun i =>
        decide (start < Tls.handshakeOffset msgs (i + 1) ∧
          Tls.handshakeOffset msgs (i + 1) ≤ stop)).filterMap fun i => es[i]?⟩ ::
      handshakeRecs key es stop rest

section Run

variable (r : LabeledRun w k cfg)

/-- The handshake messages an input sends. -/
def sentBodies : Input → List Body
  | .send m => [m]
  | .sendFlight ms => ms
  | _ => []

/-- A chunking of step `m`'s handshake bytes: each chunk sealed in its own
record (`SendChunksAs`), and those records, then the compatibility
change_cipher_spec, are exactly the wires the step emitted or held. -/
def LabeledRun.StepChunks (m : Nat) (cw : List (Bytes × Bytes)) : Prop :=
  ∃ d, (cw.map Prod.fst).flatten = sentBytes w (r.inputs m) ∧
    SendChunksAs w k cfg (r.states m) (cw.map Prod.fst) d (cw.map Prod.snd) ∧
    cw.map Prod.snd ++
        wiresOf (compatibilityEffects w cfg (r.states m) (sentBodies (r.inputs m))) =
      wiresOf (r.effects m ++ (r.states (m + 1)).outgoing)

/-- The chunks of step `m`, with the record each is sealed in. -/
def LabeledRun.chunks (m : Nat) : List (Bytes × Bytes) :=
  if h : ∃ cw, r.StepChunks m cw then Classical.choose h else []

/-- Sections 2, 4.6.3 and 7.3: the protocol name of the own key a record
of this content type is sealed under at step `m`. -/
def LabeledRun.ownName (m : Nat) (kind : UInt8) : Tls.TrafficKey :=
  trafficName (recordTraffic cfg (r.states m) kind) (r.ownUpdates m)

/-- Appendix D.4: the compatibility change_cipher_spec records of a send. -/
def compatRecs (w : Codec) (cfg : Config) (c : State) (ms : List Body) : List SealedRec :=
  (wiresOf (compatibilityEffects w cfg c ms)).map fun wire => ⟨.record .plaintext .ccs wire, []⟩

/-- The records step `m` sealed, in order, for a chunking `cw` of its
handshake bytes: the chunks of a handshake send and then its compatibility
change_cipher_spec (`Step.send`, `Step.sendFlight`), application data
(`Step.application`, `Step.earlyApplication`), a closure alert
(`Step.close`, `Step.cancel`), or a change_cipher_spec
(`Step.changeCipherSpec`). Steps that fail the connection end the frames
and seal nothing here. -/
def LabeledRun.sealedWith (m : Nat) (cw : List (Bytes × Bytes)) : List SealedRec :=
  match r.inputs m with
  | .send msg =>
    handshakeRecs (r.ownName m 22) (sentEvents cfg (.send msg)) 0 cw ++
      compatRecs w cfg (r.states m) [msg]
  | .sendFlight ms =>
    handshakeRecs (r.ownName m 22) (sentEvents cfg (.sendFlight ms)) 0 cw ++
      compatRecs w cfg (r.states m) ms
  | .application _ | .earlyApplication _ =>
    (wiresOf (r.effects m)).map fun wire => ⟨.record (r.ownName m 23) .appData wire, []⟩
  | .close | .cancel =>
    (wiresOf (r.effects m)).map fun wire => ⟨.record (r.ownName m 21) .alert wire, []⟩
  | .changeCipherSpec =>
    (wiresOf (r.effects m)).map fun wire => ⟨.record .plaintext .ccs wire, []⟩
  | _ => []

/-- The records step `m` sealed, with the chunking the step took
(`LabeledRun.chunks`). -/
def LabeledRun.sealed (m : Nat) : List SealedRec := r.sealedWith m (r.chunks m)

end Run

/-! ## The records a step reads -/

/-- RFC 8446 sections 4.2.2 and 4.2.10: the engine's receive policy, its
configured bound on skipped early data and no stateless retry mode
(`EngineEnvironment.statelessServer`). -/
def receivePolicy (cfg : Config) : Tls.ReceivePolicy :=
  { maxSkippedEarlyBytes := cfg.earlySkipLimit, statelessServer := false }

/-- The first conjunct of `Tls.AcceptedReceiveRunOk` in every environment
that agrees with the engine. -/
theorem EngineEnvironment.receivePolicy {env : Tls.HandshakeEnvironment}
    (agrees : EngineEnvironment w k cfg env) :
    (receivePolicy cfg).statelessServer = env.statelessServer :=
  agrees.statelessServer.symm

/-- Section 4.2.10: the engine skips undecryptable early data at this state,
for a record of `bytes` ciphertext octets, within its configured bound. -/
def SkipsEarly (cfg : Config) (c : State) (bytes : Nat) : Prop :=
  cfg.side = .server ∧ c.earlyOffered = true ∧ c.earlyAccepted = false ∧
  c.clientFinished = false ∧ c.earlySkipEnded = false ∧
  (c.phase = .retryHello ∨ c.serverHello.isSome) ∧
  c.earlySkipped + bytes ≤ cfg.earlySkipLimit

/-- RFC 8446 sections 5.1 to 5.3 and 4.2.10: what one record read delivered
or dropped, and whether it was deprotected. The four cases are the
`ReceiveRecordL` constructors that neither abort nor fail: an allowed
change_cipher_spec, an unprotected record, a deprotected record, and
skipped early data. -/
def ReadOutcome (w : Codec) (k : Crypto) (cfg : Config) (c : State) (r : TLSPlaintext)
    (d : State) (effects : List Effect) (obs : List Obs) (deprotected : Bool)
    (outcome : Tls.RecordOutcome) : Prop :=
  (r.ctype = 20 ∧ Good (recordChecks cfg c r) ∧ d = c ∧ effects = [] ∧ obs = [] ∧
    deprotected = false ∧ outcome = .drop) ∨
  (r.ctype ≠ 20 ∧ Good (recordChecks cfg c r) ∧ (readTraffic cfg c).epoch = .plaintext ∧
    DeliverL w k cfg c r.ctype r.fragment d effects obs ∧
    deprotected = false ∧ outcome = .deliver r.ctype r.fragment) ∨
  (∃ info clear kind content, Good (recordChecks cfg c r) ∧ r.ctype = 23 ∧
    k.suite c.suite = some info ∧ (readTraffic cfg c).epoch ≠ .plaintext ∧
    (readTraffic cfg c).sequence < 2 ^ 64 ∧
    k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
      (nonce w k c (readTraffic cfg c) info)
      (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear ∧
    clear.length ≤ 16385 ∧ splitInner clear = some (kind, content) ∧
    DeliverL w k cfg (bumpRead cfg { c with earlySkipEnded := true }) kind content d effects obs ∧
    deprotected = true ∧ outcome = .deliver kind content) ∨
  (Skippable cfg c r ∧ r.fragment.length ≤ 16640 ∧
    (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
      k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) ∧
    c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit ∧
    d = { c with earlySkipped := c.earlySkipped + r.fragment.length } ∧ effects = [] ∧
    obs = [] ∧ deprotected = false ∧ outcome = .drop)

theorem ReadOutcome.receive {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} {deprotected : Bool} {outcome : Tls.RecordOutcome}
    (h : ReadOutcome w k cfg c r d effects obs deprotected outcome) :
    ReceiveRecordL w k cfg c r d effects obs := by
  rcases h with ⟨ccs, good, rfl, rfl, rfl, _, _⟩ | ⟨notCcs, good, plain, deliver, _, _⟩ |
    ⟨info, clear, kind, content, good, outer, suite, prot, seq, opened, len, split, deliver, _, _⟩ |
    ⟨skippable, len, fails, room, rfl, rfl, rfl, _, _⟩
  · exact .ccs _ r ccs good
  · exact .plain c d r effects obs notCcs good plain deliver
  · exact .encrypted c d r info clear content kind effects obs good outer suite prot seq opened len
      split deliver
  · exact .skip c r skippable len fails room

section Run

variable (r : LabeledRun w k cfg)

/-- Step `m` read one record and delivered or dropped it, with the
connection still up after it. -/
def LabeledRun.FrameAt (m : Nat) (x : Bool × Tls.RecordOutcome) : Prop :=
  ∃ wire record, r.inputs m = .record wire ∧ (r.states m).failed = false ∧
    (r.states m).readClosed = false ∧ ReadsRecords cfg (r.states m) ∧
    decodeRecord wire = .ok record ∧ (r.states (m + 1)).failed = false ∧
    ReadOutcome w k cfg (r.states m) record (r.states (m + 1)) (r.effects m) (r.labels m) x.1 x.2

/-- Whether step `m`'s record was deprotected, and what it delivered or
dropped; `none` when step `m` is not such a read. -/
def LabeledRun.frameRead (m : Nat) : Option (Bool × Tls.RecordOutcome) :=
  if h : ∃ x, r.FrameAt m x then some (Classical.choose h) else none

/-- Section 5 and 4.2.10: the receive context of a record read at step `m`,
as the engine's state holds it: the name and sequence number of the read
key (`readTraffic`), the change_cipher_spec window, a pending handshake
fragment, and the two early-data skipping windows. The engine has no
stateless retry mode. -/
def LabeledRun.readCtx (m : Nat) (wire : Bytes) : Tls.RecordCtx :=
  let c := r.states m
  let t := readTraffic cfg c
  let skipping := SkipsEarly cfg c (wire.length - 5)
  { readKey := trafficName t (r.peerUpdates m)
    readSeq := t.sequence
    ccsWindow := decide (ccsWindow cfg c)
    statelessServerStart := false
    handshakePending := decide (c.incomingFragment ≠ [])
    skippingEarlyFailures := decide (skipping ∧ c.serverHello.isSome)
    skippingEarlyCiphertext := decide (skipping ∧ c.serverHello = none) }

end Run

/-- Section 4.2.10 and 4.5: what a client records of a received server
decision that fixes its keys, in the order received. A server receives
none of these, so its list is empty. -/
def notices (received : List Tls.HandshakeEvent) : List Tls.SendEv :=
  received.filterMap fun e => match e.fromServer, e.body with
    | true, .serverHello sh => some (if sh.IsRetry then .recvRetry else .recvServerHello)
    | true, .encryptedExtensions ee =>
      some (.recvEncryptedExtensions (decide (Tls.HasExt ee Tls.ExtType.earlyData)))
    | _, _ => none

/-! ## The frames -/

/-- The frames built so far, the records and own messages that left since
the last read, the sealed records still held, and whether the frames have
stopped. -/
structure FrameAcc where
  frames : List Tls.ReceiveFrame := []
  records : List Tls.SendEv := []
  messages : List Tls.HandshakeEvent := []
  held : List SealedRec := []
  stopped : Bool := false

section Run

variable (r : LabeledRun w k cfg)

/-- The frame step `m` adds, if it reads a record that it delivers or
drops: the records and messages that left since the previous read, the
record, its outcome, the peer messages it completed and the handshake
bytes left pending. -/
def LabeledRun.frameOf (m : Nat) (acc : FrameAcc) (wire : Bytes) (x : Bool × Tls.RecordOutcome) :
    Tls.ReceiveFrame :=
  ⟨acc.records, acc.messages, ⟨r.readCtx m wire, wire, x.1⟩, x.2, obsEvents (r.labels m),
    (r.states (m + 1)).incomingFragment⟩

/-- One step of the frame construction. A delivered or dropped record
closes a frame; any other record step stops the frames. Another step adds
the records that left to the frame being built: the held records first,
then what the step sealed, as many as the step emitted wires. A step that
fails the connection stops the frames. -/
def LabeledRun.advance (m : Nat) (acc : FrameAcc) : FrameAcc :=
  if acc.stopped then acc else
  match r.inputs m with
  | .record wire =>
    match r.frameRead m with
    | some x =>
      { acc with
        frames := acc.frames ++ [r.frameOf m acc wire x]
        records := notices (obsEvents (r.labels m))
        messages := [] }
    | none => { acc with stopped := true }
  | _ =>
    if (r.states (m + 1)).failed then { acc with stopped := true } else
    let all := acc.held ++ r.sealed m
    let left := all.take (wiresOf (r.effects m)).length
    { acc with
      records := acc.records ++ left.map SealedRec.ev
      messages := acc.messages ++ left.flatMap SealedRec.done
      held := all.drop (wiresOf (r.effects m)).length }

/-- The frame construction after the first `n` steps. -/
def LabeledRun.frameAcc (r : LabeledRun w k cfg) : Nat → FrameAcc
  | 0 => {}
  | n + 1 => r.advance n (r.frameAcc n)

/-- RFC 8446 sections 4 and 5: the receive frames of the first `n` steps. -/
def LabeledRun.frames (n : Nat) : List Tls.ReceiveFrame := (r.frameAcc n).frames

end Run

/-! ## Totality

A record step has a frame exactly when the endpoint was reading and the
step left the connection up (`LabeledRun.frameRead_isSome_iff`). The
frames grow by one at such a step until they stop, and stop at the first
record step without a frame or the first other step that fails the
connection (`LabeledRun.frames_succ`, `LabeledRun.stopped_iff`). -/

/-- A record step from a reading endpoint that leaves the connection up
delivered or dropped its record: every such `StepL` derivation is one of
the four cases of `ReadOutcome`. -/
theorem StepL.readOutcome {c d : State} {wire : Bytes} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c (.record wire) d effects obs) (failed : c.failed = false)
    (closed : c.readClosed = false) (up : d.failed = false) :
    ReadsRecords cfg c ∧ ∃ record, decodeRecord wire = .ok record ∧
      ∃ deprotected outcome, ReadOutcome w k cfg c record d effects obs deprotected outcome := by
  cases h with
  | receive _ _ record _ _ _ _ reads dec rr =>
    refine ⟨reads, record, dec, ?_⟩
    cases rr with
    | ccs _ ccs good => exact ⟨false, .drop, Or.inl ⟨ccs, good, rfl, rfl, rfl, rfl, rfl⟩⟩
    | plain _ _ _ _ notCcs good plain deliver =>
      exact ⟨false, _, Or.inr (Or.inl ⟨notCcs, good, plain, deliver, rfl, rfl⟩)⟩
    | encrypted _ _ info clear content kind _ _ good outer suite prot seq opened len split
        deliver =>
      exact ⟨true, _, Or.inr (Or.inr (Or.inl ⟨info, clear, kind, content, good, outer, suite, prot,
        seq, opened, len, split, deliver, rfl, rfl⟩))⟩
    | skip _ skippable len fails room =>
      exact ⟨false, .drop, Or.inr (Or.inr (Or.inr ⟨skippable, len, fails, room, rfl, rfl, rfl, rfl,
        rfl⟩))⟩
    | badHeader | badMac | badInner | skipExceeded | exhausted =>
      rename_i abort
      rw [abort.erased] at up
      simp [TlsEngine.erase] at up
  | malformedRecord =>
    rename_i abort
    rw [abort.erased] at up
    simp [TlsEngine.erase] at up
  | ignored _ off =>
    rcases off with h | h
    · rw [h] at failed
      cases failed
    · rw [h] at closed
      cases closed

section Run

variable (r : LabeledRun w k cfg)

theorem LabeledRun.frameRead_spec {m : Nat} {x : Bool × Tls.RecordOutcome}
    (h : r.frameRead m = some x) : r.FrameAt m x := by
  unfold LabeledRun.frameRead at h
  split at h
  · rename_i ex
    cases h
    exact Classical.choose_spec ex
  · cases h

/-- Totality of the reads: a record step has a frame exactly when the
endpoint was reading (not failed, read side open) and the step left the
connection up. -/
theorem LabeledRun.frameRead_isSome_iff {m : Nat} {wire : Bytes} (input : r.inputs m = .record wire) :
    (r.frameRead m).isSome ↔
      (r.states m).failed = false ∧ (r.states m).readClosed = false ∧
        (r.states (m + 1)).failed = false := by
  constructor
  · intro some_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨_, _, _, failed, closed, _, _, up, _⟩ := r.frameRead_spec hx
    exact ⟨failed, closed, up⟩
  · rintro ⟨failed, closed, up⟩
    have step := r.labeled m
    rw [input] at step
    obtain ⟨reads, record, dec, deprotected, outcome, read⟩ := step.readOutcome failed closed up
    have ex : ∃ x, r.FrameAt m x :=
      ⟨(deprotected, outcome), wire, record, input, failed, closed, reads, dec, up, read⟩
    simp [LabeledRun.frameRead, ex]

/-- Every frame step is an actual record receive of the run (`StepL.receive`
with a `ReceiveRecordL` that delivered or dropped). -/
theorem LabeledRun.FrameAt.receive {m : Nat} {x : Bool × Tls.RecordOutcome} (h : r.FrameAt m x) :
    ∃ wire record, r.inputs m = .record wire ∧ decodeRecord wire = .ok record ∧
      ReceiveRecordL w k cfg (r.states m) record (r.states (m + 1)) (r.effects m) (r.labels m) := by
  obtain ⟨wire, record, input, _, _, _, dec, _, read⟩ := h
  exact ⟨wire, record, input, dec, read.receive⟩

theorem LabeledRun.frameAcc_succ (n : Nat) : r.frameAcc (n + 1) = r.advance n (r.frameAcc n) := rfl

/-- How the frames grow: by one frame at a record step that has one while
the frames have not stopped, and not otherwise. -/
theorem LabeledRun.frames_succ (n : Nat) :
    ((r.frameAcc n).stopped = false → ∀ wire x, r.inputs n = .record wire →
      r.frameRead n = some x →
      r.frames (n + 1) = r.frames n ++ [r.frameOf n (r.frameAcc n) wire x]) ∧
    (((r.frameAcc n).stopped = true ∨ (∀ wire, r.inputs n ≠ .record wire) ∨
      r.frameRead n = none) → r.frames (n + 1) = r.frames n) := by
  unfold LabeledRun.frames
  rw [r.frameAcc_succ]
  constructor
  · intro open_ wire x input read
    simp [LabeledRun.advance, open_, input, read]
  · intro h
    unfold LabeledRun.advance
    split
    · rfl
    · rename_i open_
      rcases h with h | h | h
      · exact absurd h open_
      · split
        · rename_i wire input
          exact absurd input (h wire)
        · split <;> rfl
      · split
        · simp only [h]
        · split <;> rfl

/-- Where the frames stop: at the first record step without a frame, or
the first other step that fails the connection. -/
theorem LabeledRun.stopped_iff (n : Nat) :
    (r.frameAcc n).stopped = true ↔
      ∃ m, m < n ∧ (r.frameAcc m).stopped = false ∧
        ((∃ wire, r.inputs m = .record wire ∧ r.frameRead m = none) ∨
         ((∀ wire, r.inputs m ≠ .record wire) ∧ (r.states (m + 1)).failed = true)) := by
  induction n with
  | zero => simp [LabeledRun.frameAcc]
  | succ n ih =>
    rw [r.frameAcc_succ]
    by_cases s : (r.frameAcc n).stopped = true
    · have advance : r.advance n (r.frameAcc n) = r.frameAcc n := by
        simp [LabeledRun.advance, s]
      rw [advance]
      constructor
      · intro h
        obtain ⟨m, lt, rest⟩ := ih.mp h
        exact ⟨m, by omega, rest⟩
      · intro _
        exact s
    · have open_ : (r.frameAcc n).stopped = false := by simpa using s
      constructor
      · intro h
        refine ⟨n, by omega, open_, ?_⟩
        unfold LabeledRun.advance at h
        simp only [open_, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i wire input
          refine Or.inl ⟨wire, input, ?_⟩
          split at h
          · simp at h
          · assumption
        · rename_i notRecord
          refine Or.inr ⟨fun wire input => notRecord wire input, ?_⟩
          split at h
          · assumption
          · simp at h
      · rintro ⟨m, lt, mOpen, hm⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
        · exact absurd (ih.mpr ⟨m, lt, mOpen, hm⟩) s
        · unfold LabeledRun.advance
          simp only [open_, Bool.false_eq_true, ↓reduceIte]
          rcases hm with ⟨wire, input, none_⟩ | ⟨notRecord, failed⟩
          · simp only [input, none_]
          · split
            · rename_i wire input
              exact absurd input (notRecord wire)
            · simp [failed]

/-- Frames once built stay: the frames of a shorter prefix are a prefix. -/
theorem LabeledRun.frames_prefix {n n' : Nat} (le : n ≤ n') : r.frames n <+: r.frames n' := by
  induction n', le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n' _ ih =>
    refine ih.trans ?_
    by_cases s : (r.frameAcc n').stopped = true
    · rw [(r.frames_succ n').2 (Or.inl s)]
    · have open_ : (r.frameAcc n').stopped = false := by simpa using s
      cases input : r.inputs n' with
      | record wire =>
        cases read : r.frameRead n' with
        | none =>
          rw [(r.frames_succ n').2 (Or.inr (Or.inr read))]
        | some x =>
          rw [(r.frames_succ n').1 open_ wire x input read]
          exact List.prefix_append _ _
      | _ =>
        rw [(r.frames_succ n').2 (Or.inr (Or.inl (fun wire h => by rw [input] at h; cases h)))]

/-- The record inputs of the first `n` steps, in order. -/
def LabeledRun.inputRecords (n : Nat) : List Bytes :=
  (List.range n).filterMap fun m => match r.inputs m with
    | .record wire => some wire
    | _ => none

/-- The first `n` steps keep the connection up, and each record among them
arrives while the endpoint reads. -/
def LabeledRun.Reading (n : Nat) : Prop :=
  ∀ m, m < n → (r.states (m + 1)).failed = false ∧
    ∀ wire, r.inputs m = .record wire → (r.states m).failed = false ∧ (r.states m).readClosed = false

theorem LabeledRun.Reading.mono {r : LabeledRun w k cfg} {n n' : Nat} (h : r.Reading n')
    (le : n ≤ n') : r.Reading n := fun m lt => h m (by omega)

/-- The frames do not stop while the run keeps reading. -/
theorem LabeledRun.Reading.open_ {r : LabeledRun w k cfg} {n : Nat} (h : r.Reading n) :
    (r.frameAcc n).stopped = false := by
  cases s : (r.frameAcc n).stopped with
  | false => rfl
  | true =>
    obtain ⟨m, lt, _, stop⟩ := (r.stopped_iff n).mp s
    obtain ⟨up, reads⟩ := h m lt
    rcases stop with ⟨wire, input, none_⟩ | ⟨_, failed⟩
    · obtain ⟨failed, closed⟩ := reads wire input
      have some_ := (r.frameRead_isSome_iff input).mpr ⟨failed, closed, up⟩
      rw [none_] at some_
      cases some_
    · rw [up] at failed
      cases failed

/-- The record inputs of the first `n` steps with the receive context the
engine read each one in. -/
def LabeledRun.inputReads (n : Nat) : List (Tls.RecordCtx × Bytes) :=
  (List.range n).filterMap fun m => match r.inputs m with
    | .record wire => some (r.readCtx m wire, wire)
    | _ => none

/-- While the run keeps reading, the frames are exactly its record inputs,
one each, in order, each with the context the engine read it in: nothing
is dropped and nothing is added. -/
theorem LabeledRun.frames_reads {n : Nat} (h : r.Reading n) :
    (r.frames n).map (fun f => (f.record.ctx, f.record.wire)) = r.inputReads n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have before := h.mono (Nat.le_succ n)
    have records : r.inputReads (n + 1) = r.inputReads n ++
        (match r.inputs n with | .record wire => [(r.readCtx n wire, wire)] | _ => []) := by
      unfold LabeledRun.inputReads
      rw [List.range_succ, List.filterMap_append]
      congr 1
      cases hn : r.inputs n <;> simp [hn]
    rw [records, ← ih before]
    obtain ⟨up, reads⟩ := h n (by omega)
    cases input : r.inputs n with
    | record wire =>
      obtain ⟨failed, closed⟩ := reads wire input
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        ((r.frameRead_isSome_iff input).mpr ⟨failed, closed, up⟩)
      rw [(r.frames_succ n).1 before.open_ wire x input hx]
      simp [LabeledRun.frameOf]
    | _ =>
      rw [(r.frames_succ n).2 (Or.inr (Or.inl (fun wire h' => by rw [input] at h'; cases h')))]
      simp

/-- `frames_reads` on the wires alone. -/
theorem LabeledRun.frames_wires {n : Nat} (h : r.Reading n) :
    (r.frames n).map (fun f => f.record.wire) = r.inputRecords n := by
  have reads := congrArg (List.map Prod.snd) (r.frames_reads h)
  simp only [List.map_map] at reads
  rw [show (Prod.snd ∘ fun f : Tls.ReceiveFrame => (f.record.ctx, f.record.wire)) =
    fun f => f.record.wire from rfl] at reads
  rw [reads]
  unfold LabeledRun.inputReads LabeledRun.inputRecords
  rw [List.map_filterMap]
  congr 1
  funext m
  cases r.inputs m <;> rfl

end Run

#print axioms LabeledRun.frames_reads
#print axioms LabeledRun.frames_wires
#print axioms StepL.readOutcome
#print axioms LabeledRun.frameRead_isSome_iff
#print axioms LabeledRun.frames_succ
#print axioms LabeledRun.stopped_iff
#print axioms LabeledRun.frames_prefix

end

end TlsEngine
