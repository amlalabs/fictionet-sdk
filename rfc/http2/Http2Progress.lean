import Http2Connection
import Http2Wire
import Http2Run

set_option autoImplicit false

/-!
# Never stuck (RFC 9113 §3.4, §4.3, §5.4, §6.5.3, §6.7, §6.8)

The rules of `Http2Connection` describe a machine, and "some step is allowed"
is true of every open state only because `Conn.Step.close` is always allowed
(§5.4.1: "An endpoint can end a connection at any time"). That says nothing.
The useful statements, proved here for every state an endpoint can reach:

* Whatever frame arrives, the endpoint has an allowed response to it, with the
  frames that response must send (`recv_never_stuck`). Whatever 24 octets
  arrive where the client magic belongs, and whatever partial frame ends the
  input, it has an allowed step too (`magic_never_stuck`, `eof_never_stuck`).
* Every reply it owes can be sent: a sequence of frames, each allowed by
  `SendValid` when it is sent, after which no SETTINGS acknowledgement and no
  PING reply is owed (`replies_can_be_sent`).
-/

namespace Http2.Properties.Progress

open Http2

/-! ## A response to every frame -/

theorem mem_afterStreamReported_of_conn {env : Env} {c : Conn} {s : Nat} {pre : List Violation}
    {v : Violation} (hv : v ∈ pre) (hs : v.scope = .connection) :
    v ∈ afterStreamReported env c s pre := by
  unfold afterStreamReported
  split
  · refine List.mem_filterMap.mpr ⟨v, hv, ?_⟩
    simp [hs]
  · exact hv

theorem mem_afterPeerReset_of_conn {c : Conn} {s : Nat} {pre : List Violation} {v : Violation}
    (hv : v ∈ pre) (hs : v.scope = .connection) : v ∈ afterPeerReset c s pre := by
  unfold afterPeerReset
  split
  · exact List.mem_map.mpr ⟨v, hv, by simp [hs]⟩
  · exact hv

/-- A connection-scope violation is never dropped or made optional. -/
theorem mem_reported_of_conn {env : Env} {c : Conn} {s : Nat} {pre : List Violation}
    {v : Violation} (hv : v ∈ pre) (hs : v.scope = .connection) :
    v ∈ afterPeerReset c s (afterStreamReported env c s pre) :=
  mem_afterPeerReset_of_conn (mem_afterStreamReported_of_conn hv hs) hs

/-- On a stream this endpoint has not reset, no violation is dropped. -/
theorem reported_ne_nil {env : Env} {c : Conn} {s : Nat} {pre : List Violation}
    (hr : c.resetSent s = false) (hne : pre ≠ []) :
    afterPeerReset c s (afterStreamReported env c s pre) ≠ [] := by
  have : afterStreamReported env c s pre = pre := by
    unfold Conn.resetSent at hr
    unfold afterStreamReported
    cases hst : c.streamState s with
    | closed b r saw => cases r <;> simp_all
    | _ => rfl
  rw [this]
  unfold afterPeerReset
  split
  · simpa using hne
  · exact hne

/-- `receiveViolationsAt` is the reported form of a list that starts with the
frame-level violations. -/
theorem receiveViolationsAt_eq (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) : ∃ rest, receiveViolationsAt env c h p view =
      afterPeerReset c h.streamId (afterStreamReported env c h.streamId
        (frameLevelViolations c h p (some view) ++ rest)) := by
  unfold receiveViolationsAt
  simp only [List.append_assoc]
  exact ⟨_, rfl⟩

/-- A payload that does not decode breaks a required structural rule. -/
theorem structural_of_decode_none {h : FrameHeader} {p : Bytes} (hd : decodeFrame h p = none) :
    ∃ v ∈ structuralViolations h p, v.mandatory = true := by
  unfold decodeFrame structurallyValid at hd
  split at hd
  · simp at hd
  · next hn => simpa using hn

/-- §5.4, §5.4.2, §6.8: whatever frame arrives, some response is allowed: it is
accepted or discarded, or every possible settings snapshot shows a violation,
which a connection error of type PROTOCOL_ERROR may report (§5.4: "a generic
error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can always be used in
place of more specific error codes"). -/
theorem response_exists (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (hne : c.localViews ≠ []) :
    ∃ r, ReceiveAllowed env c h p r ∧
      (r = .connectionError .protocolError ∨ r = .discard ∨ ∃ f, r = .accept f) := by
  by_cases hall : ∀ view ∈ c.localViews, receiveViolationsAt env c h p view ≠ []
  · refine ⟨.connectionError .protocolError, ⟨hne, fun view hv => ?_⟩, Or.inl rfl⟩
    obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil _ (hall view hv)
    exact ⟨v, hv', by simp [substitutes]⟩
  · simp only [Classical.not_forall, Classical.not_not] at hall
    obtain ⟨view, hview, hnil⟩ := hall
    obtain ⟨rest, hrest⟩ := receiveViolationsAt_eq env c h p view
    -- No connection-scope violation of the frame level is required.
    have hfl : ∀ v ∈ frameLevelViolations c h p (some view),
        v.mandatory = true → v.scope ≠ .connection := by
      intro v hv _ hs
      have := mem_reported_of_conn (env := env) (c := c) (s := h.streamId)
        (List.mem_append_left rest hv) hs
      rw [← hrest, hnil] at this
      simp at this
    by_cases hd : c.discardable h.streamId = true ∨ c.resetSent h.streamId = true
    · exact ⟨.discard, ⟨view, hview, hd, hfl⟩, Or.inr (Or.inl rfl)⟩
    · simp only [not_or, Bool.not_eq_true] at hd
      cases hdec : decodeFrame h p with
      | none =>
        exfalso
        obtain ⟨v, hv, -⟩ := structural_of_decode_none hdec
        have hpre : frameLevelViolations c h p (some view) ++ rest ≠ [] := by
          intro he
          have : v ∈ frameLevelViolations c h p (some view) ++ rest := by
            apply List.mem_append_left
            unfold frameLevelViolations
            simp [hv]
          rw [he] at this
          simp at this
        exact reported_ne_nil (env := env) hd.2 hpre (hrest ▸ hnil)
      | some f =>
        refine ⟨.accept f, ⟨view, hview, hd.1, ?_, hdec⟩, Or.inr (Or.inr ⟨f, rfl⟩)⟩
        intro v hv
        rw [hnil] at hv
        simp at hv

/-! ## What sending a frame changes -/

macro "asimp" : tactic => `(tactic| (
  simp only [Frame.fragment, Frame.endsBlock, apply_ite Conn.sendBlock, apply_ite Conn.settingsToAck,
    apply_ite Conn.encoder, apply_ite Conn.prefaceSent, apply_ite Conn.localPending,
    apply_ite Conn.localObserved, apply_ite Conn.lastGoawaySent, apply_ite Conn.closed,
    apply_ite Conn.pendingPingAcks, apply_ite Conn.peerSettings, apply_ite Conn.recvBlockTarget,
    apply_ite Conn.applicationStreams, apply_ite Conn.lastPeerStreamProcessed, ite_self] <;>
    (repeat' split) <;>
    simp_all [Frame.fragment, Frame.endsBlock, Frame.streamId, Frame.frameType]))

theorem afterSend_prefaceSent (c : Conn) (f : Frame) : (c.afterSend f).prefaceSent = true := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_localObserved (c : Conn) (f : Frame) :
    (c.afterSend f).localObserved = c.localObserved := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_localPending (c : Conn) (f : Frame) :
    c.localPending.length ≤ (c.afterSend f).localPending.length := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_peerSettings (c : Conn) (f : Frame) :
    (c.afterSend f).peerSettings = c.peerSettings := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_streams (c : Conn) (f : Frame) :
    (c.afterSend f).streams = c.streams.onSend f := by
  unfold Conn.afterSend Conn.markProcessed
  simp only [apply_ite Conn.streams, ite_self]
  split <;> (try split) <;> (try split) <;> rfl

theorem afterSend_recvBlockTarget (c : Conn) (f : Frame) :
    (c.afterSend f).recvBlockTarget = c.recvBlockTarget := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_applicationStreams (c : Conn) (f : Frame) :
    ∀ s ∈ (c.afterSend f).applicationStreams, s ∈ c.applicationStreams := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_pendingPingAcks (c : Conn) (f : Frame) :
    ∀ d ∈ (c.afterSend f).pendingPingAcks, d ∈ c.pendingPingAcks := by
  unfold Conn.afterSend Conn.markProcessed
  cases f <;> asimp
  all_goals exact fun d hd => List.mem_of_mem_erase hd

theorem afterSend_closed (c : Conn) (f : Frame) (hc : c.closed = true) :
    (c.afterSend f).closed = true := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_closed_of_not_goaway (c : Conn) (f : Frame) (hf : f.frameType ≠ .goaway) :
    (c.afterSend f).closed = c.closed := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_sendBlock_none (c : Conn) (f : Frame) (hf : f.fragment = none) :
    (c.afterSend f).sendBlock = c.sendBlock := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_sendBlock_some (c : Conn) (f : Frame) (frag : Bytes) (hf : f.fragment = some frag) :
    (c.afterSend f).sendBlock =
      if f.endsBlock then none else some (f.streamId, c.sendPrefix f ++ frag) := by
  unfold Conn.afterSend Conn.markProcessed Conn.sendPrefix; cases f <;> asimp

theorem afterSend_encoder (c : Conn) (f : Frame) (he : f.endsBlock = false)
    (hs : f.frameType ≠ .settings) : (c.afterSend f).encoder = c.encoder := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_lastGoawaySent (c : Conn) (f : Frame) (hf : f.frameType ≠ .goaway) :
    (c.afterSend f).lastGoawaySent = c.lastGoawaySent := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_lastGoawaySent_goaway (c : Conn) (last : Nat) (code : ErrorCode) (dbg : Bytes) :
    (c.afterSend (.goaway last code dbg)).lastGoawaySent = some last := by
  unfold Conn.afterSend Conn.markProcessed; asimp

theorem afterSend_lastPeerStreamProcessed (c : Conn) (f : Frame) :
    (c.afterSend f).lastPeerStreamProcessed =
      if c.role.peer.initiates f.streamId && (f.frameType == .headers || f.frameType == .data) then
        (if c.role.peer.initiates f.streamId then max c.lastPeerStreamProcessed f.streamId
         else c.lastPeerStreamProcessed)
      else c.lastPeerStreamProcessed := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_settingsToAck_ack (c : Conn) (ps : List Setting) :
    (c.afterSend (.settings true ps)).settingsToAck = c.settingsToAck.tail := by
  unfold Conn.afterSend Conn.markProcessed; asimp

theorem afterSend_settingsToAck (c : Conn) (f : Frame) (hf : ∀ ps, f ≠ .settings true ps) :
    (c.afterSend f).settingsToAck = c.settingsToAck := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

theorem afterSend_pendingPingAcks_ack (c : Conn) (d : Bytes) :
    (c.afterSend (.ping true d)).pendingPingAcks = c.pendingPingAcks.erase d := by
  unfold Conn.afterSend Conn.markProcessed; asimp

theorem afterSend_pendingPingAcks_eq (c : Conn) (f : Frame) (hf : ∀ d, f ≠ .ping true d) :
    (c.afterSend f).pendingPingAcks = c.pendingPingAcks := by
  unfold Conn.afterSend Conn.markProcessed; cases f <;> asimp

/-- The general send rules a frame allowed by `sendViolations` obeys. -/
theorem sendViolations_nil {c : Conn} {f : Frame} (h : sendViolations c f = []) :
    c.closed = false ∧ f.payload.length ≤ c.peerSettings.maxFrameSize ∧
    f.streamId ≤ maxStreamId ∧
    (∀ b blk, c.sendBlock = some (b, blk) → f.frameType = .continuation ∧ f.streamId = b) ∧
    (c.sendBlock = none → f.frameType ≠ .continuation) ∧
    ((f.frameType = .headers ∨ f.frameType = .pushPromise ∨ f.frameType = .continuation) →
      f.streamId ≠ 0) ∧
    (c.discardable f.streamId = true → f.frameType ≠ .headers ∧ f.frameType ≠ .data) ∧
    (∀ last code dbg, f = .goaway last code dbg → goawayLastViolations c last = []) ∧
    ((f.frameType = .data ∨ f.frameType = .rstStream) → f.streamId ≠ 0) ∧
    (∀ a eh pad pr frag, f = .pushPromise a eh pad pr frag → pr ≠ 0) := by
  unfold sendViolations at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, -⟩, h8⟩, -⟩, -⟩, h11⟩ := h
  refine ⟨by simpa using h1, by simp at h2; omega, by simp at h3; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b blk hb
    rw [hb] at h4
    simp at h4
    exact ⟨h4.1, h4.2⟩
  · intro hb
    rw [hb] at h4
    simpa using h4
  · intro ht
    rcases ht with ht | ht | ht <;> rw [ht] at h5 <;> simpa using h5
  · intro hd
    rw [hd] at h8
    simp at h8
    exact ⟨h8.1, h8.2⟩
  · intro last code dbg hf
    subst hf
    simp at h11
    exact h11.1
  · intro ht
    rcases ht with ht | ht <;> rw [ht] at h5 <;> simpa using h5
  · intro a eh pad pr frag hf
    subst hf
    simp only [List.append_eq_nil_iff] at h11
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h⟩ := h11
    intro h0
    subst h0
    simp [Role.initiates] at h

/-! ## Stream 0 -/

theorem Streams.set_used_zero {ss : Streams} {s : Nat} {st : StreamState} (hs : s ≠ 0) :
    (ss.set s st).used 0 = ss.used 0 := by
  simp only [Streams.set]
  have : (0 == s) = false := by simp; omega
  simp [this]

theorem Streams.bump_used (ss : Streams) (s : Nat) : (ss.bump s).used = ss.used := by
  unfold Streams.bump; split <;> rfl

theorem Streams.state_zero {ss : Streams} (h : ss.used 0 = none) : ss.state 0 = .idle := by
  simp [Streams.state, h]

theorem used0_set {ss : Streams} {s : Nat} {st : StreamState} (h0 : ss.used 0 = none)
    (hs : s ≠ 0) : (ss.set s st).used 0 = none := by
  rw [Streams.set_used_zero hs]; exact h0

theorem used0_bump_set {ss : Streams} {s : Nat} {st : StreamState} (h0 : ss.used 0 = none)
    (hs : s ≠ 0) : ((ss.bump s).set s st).used 0 = none := by
  rw [Streams.set_used_zero hs, Streams.bump_used]; exact h0

/-- Sending keeps stream 0 idle when no frame names it as a stream to open,
reset or reserve. -/
theorem onSend_used0 (ss : Streams) (f : Frame) (h0 : ss.used 0 = none)
    (hs : (f.frameType = .headers ∨ f.frameType = .data ∨ f.frameType = .rstStream) →
      f.streamId ≠ 0)
    (hp : ∀ a eh pad pr frag, f = .pushPromise a eh pad pr frag → pr ≠ 0) :
    (ss.onSend f).used 0 = none := by
  cases f with
  | headers s es eh pad pri frag =>
    have h := hs (Or.inl rfl)
    simp only [Frame.streamId] at h
    cases es <;> simp only [Streams.onSend, Bool.false_eq_true, ↓reduceIte] <;> split <;>
      first | exact h0 | exact used0_set h0 h | exact used0_bump_set h0 h
  | data s es pad d =>
    have h := hs (Or.inr (Or.inl rfl))
    simp only [Frame.streamId] at h
    cases es
    · exact h0
    · simp only [Streams.onSend, ↓reduceIte]
      split <;> first | exact h0 | exact used0_set h0 h
  | rstStream s code =>
    have h := hs (Or.inr (Or.inr rfl))
    exact used0_set h0 h
  | pushPromise a eh pad pr frag => exact used0_bump_set h0 (hp a eh pad pr frag rfl)
  | _ => exact h0

/-- Receiving keeps stream 0 idle when the frame does not open, reset or
reserve stream 0. -/
theorem onRecv_used0 (ss : Streams) (f : Frame) (h0 : ss.used 0 = none)
    (h1 : ∀ s es eh pad pri frag, f = .headers s es eh pad pri frag → s ≠ 0)
    (h2 : ∀ a eh pad pr frag, f = .pushPromise a eh pad pr frag → pr ≠ 0)
    (h3 : ∀ s code, f = .rstStream s code → s ≠ 0) :
    (ss.onRecv f).used 0 = none := by
  cases f with
  | headers s es eh pad pri frag =>
    have h := h1 s es eh pad pri frag rfl
    cases es <;> simp only [Streams.onRecv, Bool.false_eq_true, ↓reduceIte] <;> split <;>
      first | exact h0 | exact used0_set h0 h | exact used0_bump_set h0 h
  | data s es pad d =>
    cases es
    · exact h0
    · simp only [Streams.onRecv, ↓reduceIte]
      by_cases hs : s = 0
      · subst hs
        rw [Streams.state_zero h0]
        exact h0
      · split <;> first | exact h0 | exact used0_set h0 hs
  | rstStream s code =>
    have h := h3 s code rfl
    simp only [Streams.onRecv]
    split
    · exact h0
    · exact used0_set h0 h
  | pushPromise a eh pad pr frag => exact used0_bump_set h0 (h2 a eh pad pr frag rfl)
  | _ => exact h0

theorem markPeerSaw_used0 (ss : Streams) (s : Nat) (h0 : ss.used 0 = none) :
    (ss.markPeerSaw s).used 0 = none := by
  by_cases hs : s = 0
  · subst hs
    simp only [Streams.markPeerSaw, Streams.state_zero h0]
    exact h0
  · unfold Streams.markPeerSaw
    split
    · exact used0_set h0 hs
    · exact h0

/-! ## The invariant of reachable open states -/

/-- What holds in every open state an endpoint can reach (`good_of_reachable`):
its view of the peer's settings snapshots is not empty (§6.5.3); its own field
block in progress is on a stream it may use and can still be finished by an
encoder (§4.3, RFC 7541 §2); the peer's SETTINGS_MAX_FRAME_SIZE is a value
§6.5.2 allows; the streams it processed and the Last-Stream-ID it sent are
31-bit values with the processed ones at or below the cutoff (§6.8); and the
PING data it owes replies for is 8 octets (§6.7); and stream 0, which is for
the connection as a whole (RFC 9113 §5.1.1: "the stream identifier of zero
cannot be used to establish a new stream"), never leaves the idle state. -/
structure Good (c : Conn) : Prop where
  views : c.localObserved ≤ c.localPending.length
  preface : c.prefaceSent = false → c.sendBlock = none
  block : ∀ b blk, c.sendBlock = some (b, blk) → b ≠ 0 ∧ b ≤ maxStreamId ∧
    ∃ suffix hs x', Hpack.EncoderAllowed c.encoder hs (blk ++ suffix) x'
  frameSize : minMaxFrameSize ≤ c.peerSettings.maxFrameSize
  processed : c.lastPeerStreamProcessed ≤ maxStreamId
  goaway : ∀ last, c.lastGoawaySent = some last →
    c.lastPeerStreamProcessed ≤ last ∧ last ≤ maxStreamId
  app : ∀ s ∈ c.applicationStreams, s ≤ maxStreamId
  target : ∀ s, c.recvBlockTarget = some s → s ≤ maxStreamId
  pings : ∀ d ∈ c.pendingPingAcks, d.length = 8
  zero : c.streams.used 0 = none

theorem goawayLastViolations_nil {c : Conn} {last : Nat} (h : goawayLastViolations c last = []) :
    last ≤ maxStreamId ∧ (∀ prev, c.lastGoawaySent = some prev → last ≤ prev) ∧
      c.lastPeerStreamProcessed ≤ last := by
  unfold goawayLastViolations at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by simp at h1; omega, fun prev hp => ?_, by simp at h3; omega⟩
  rw [hp] at h2
  simp at h2
  omega

theorem fragment_streamType {f : Frame} {frag : Bytes} (h : f.fragment = some frag) :
    f.frameType = .headers ∨ f.frameType = .pushPromise ∨ f.frameType = .continuation := by
  cases f <;> simp_all [Frame.fragment, Frame.frameType]

theorem continuation_fragment {f : Frame} (h : f.frameType = .continuation) :
    ∃ frag, f.fragment = some frag := by
  cases f <;> simp_all [Frame.fragment, Frame.frameType]

theorem fragment_not_settings {f : Frame} {frag : Bytes} (h : f.fragment = some frag) :
    f.frameType ≠ .settings := by
  cases f <;> simp_all [Frame.fragment, Frame.frameType]

/-- Sending a frame `SendValid` allows keeps the invariant. -/
theorem good_afterSend {c : Conn} {f : Frame} (hg : Good c) (hv : SendValid c f) :
    Good (c.afterSend f) := by
  obtain ⟨hcl, -, hrange, hblk, hnone, hzero, hdisc, hgo, hdr, hpp⟩ := sendViolations_nil hv.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterSend_localObserved]
    exact Nat.le_trans hg.views (afterSend_localPending c f)
  · intro h
    rw [afterSend_prefaceSent] at h
    exact absurd h (by decide)
  · intro b blk hb
    cases hfr : f.fragment with
    | none =>
      rw [afterSend_sendBlock_none c f hfr] at hb
      obtain ⟨hct, -⟩ := hblk _ _ hb
      obtain ⟨frag, hfrag⟩ := continuation_fragment hct
      rw [hfr] at hfrag
      exact absurd hfrag (by simp)
    | some frag =>
      rw [afterSend_sendBlock_some c f frag hfr] at hb
      cases he : f.endsBlock with
      | true => rw [he] at hb; simp at hb
      | false =>
        rw [he] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨hzero (fragment_streamType hfr), hrange, ?_⟩
        rw [afterSend_encoder c f he (fragment_not_settings hfr)]
        have hc := hv.2
        unfold SendCompressionValid at hc
        rw [hfr] at hc
        simpa [he] using hc
  · rw [afterSend_peerSettings]; exact hg.frameSize
  · rw [afterSend_lastPeerStreamProcessed]
    have := hg.processed
    split
    · split <;> omega
    · exact this
  · intro last hl
    by_cases hga : f.frameType = .goaway
    · cases f with
      | goaway l code dbg =>
        rw [afterSend_lastGoawaySent_goaway] at hl
        obtain rfl := Option.some.inj hl
        obtain ⟨h1, -, h3⟩ := goawayLastViolations_nil (hgo _ _ _ rfl)
        rw [afterSend_lastPeerStreamProcessed]
        simp only [Frame.streamId, Frame.frameType]
        simp [h3, h1]
      | _ => simp [Frame.frameType] at hga
    · rw [afterSend_lastGoawaySent c f hga] at hl
      obtain ⟨hp, hlm⟩ := hg.goaway last hl
      refine ⟨?_, hlm⟩
      rw [afterSend_lastPeerStreamProcessed]
      split
      · next hcond =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨hpi, hhd⟩ := hcond
        have hnd : c.discardable f.streamId = false := by
          cases hd : c.discardable f.streamId with
          | false => rfl
          | true =>
            obtain ⟨h1, h2⟩ := hdisc hd
            rcases hhd with h | h <;> simp_all
        unfold Conn.discardable at hnd
        rw [hl] at hnd
        simp only [hpi, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at hnd
        simp only [hpi, ↓reduceIte]
        omega
      · exact hp
  · intro s hs
    exact hg.app s (afterSend_applicationStreams c f s hs)
  · intro s hs
    rw [afterSend_recvBlockTarget] at hs
    exact hg.target s hs
  · intro d hd
    exact hg.pings d (afterSend_pendingPingAcks c f d hd)
  · rw [afterSend_streams]
    apply onSend_used0 _ _ hg.zero _ hpp
    intro ht
    rcases ht with ht | ht | ht
    · exact hzero (Or.inl ht)
    · exact hdr (Or.inl ht)
    · exact hdr (Or.inr ht)

/-- A RST_STREAM sent outside a field block keeps the invariant (the RST_STREAM
of a stream error, which `ResponseFrames` sends once the endpoint is ready). -/
theorem good_afterSend_rst {c : Conn} {s : Nat} {code : ErrorCode} (hg : Good c)
    (hb : c.sendBlock = none) (hs0 : s ≠ 0) : Good (c.afterSend (.rstStream s code)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterSend_localObserved]
    exact Nat.le_trans hg.views (afterSend_localPending c _)
  · intro h
    rw [afterSend_prefaceSent] at h
    exact absurd h (by decide)
  · intro b blk h
    rw [afterSend_sendBlock_none c _ rfl, hb] at h
    simp at h
  · rw [afterSend_peerSettings]; exact hg.frameSize
  · rw [afterSend_lastPeerStreamProcessed]; simpa [Frame.frameType] using hg.processed
  · intro last hl
    rw [afterSend_lastGoawaySent c _ (by simp [Frame.frameType])] at hl
    rw [afterSend_lastPeerStreamProcessed]
    simpa [Frame.frameType] using hg.goaway last hl
  · intro s hs
    exact hg.app s (afterSend_applicationStreams c _ s hs)
  · intro s hs
    rw [afterSend_recvBlockTarget] at hs
    exact hg.target s hs
  · intro d hd
    exact hg.pings d (afterSend_pendingPingAcks c _ d hd)
  · rw [afterSend_streams]
    exact onSend_used0 _ _ hg.zero (fun _ => hs0) (fun _ _ _ _ _ h => by cases h)

theorem good_sendAll {c : Conn} {out : List Frame} (hg : Good c) (hv : SendsValid c out) :
    Good (c.sendAll out) := by
  induction out generalizing c with
  | nil => exact hg
  | cons f fs ih => exact ih (good_afterSend hg hv.1) hv.2

/-! ## What receiving a frame changes -/

/-- What a decoded frame carries: the stream identifiers of its header, a
31-bit promised stream, and 8 octets of PING data. -/
theorem decode_facts {h : FrameHeader} {p : Bytes} {f : Frame} (hd : decodeFrame h p = some f) :
    (∀ s es pad d, f = .data s es pad d → s = h.streamId) ∧
    (∀ s es eh pad pri frag, f = .headers s es eh pad pri frag → s = h.streamId) ∧
    (∀ a eh pad pr frag, f = .pushPromise a eh pad pr frag → pr < 2 ^ 31) ∧
    (∀ a d, f = .ping a d → d.length = 8) ∧
    (∀ s eh frag, f = .continuation s eh frag → s = h.streamId) := by
  unfold decodeFrame at hd
  split at hd
  · next hv =>
    obtain rfl := Option.some.inj hd
    unfold decodeBody
    unfold structurallyValid structuralViolations at hv
    cases ht : FrameType.ofNat h.type <;> simp only [ht] at hv ⊢ <;>
      (try split) <;> (try split) <;> simp_all
    · intro a
      constructor <;> intro pad pr frag _ _ _ hpr _ <;> rw [← hpr] <;> exact Nat.mod_lt _ (by decide)
    · exact Classical.byContradiction fun hne => absurd (hv hne) (by simp [Violation.conn])
  · simp at hd


theorem foldl_proj {β : Type} (proj : Conn → β) (g : Conn → Setting → Conn)
    (hg : ∀ acc p, proj (g acc p) = proj acc) : ∀ (ps : List Setting) (c : Conn),
    proj (ps.foldl g c) = proj c
  | [], _ => rfl
  | p :: ps, c => by rw [List.foldl_cons, foldl_proj proj g hg ps, hg]

theorem foldl_peerSettings (g : Conn → Setting → Conn)
    (hg : ∀ acc p, (g acc p).peerSettings = acc.peerSettings.apply p) : ∀ (ps : List Setting) (c : Conn),
    (ps.foldl g c).peerSettings = ps.foldl Settings.apply c.peerSettings
  | [], _ => rfl
  | p :: ps, c => by rw [List.foldl_cons, foldl_peerSettings g hg ps, hg, List.foldl_cons]

macro "recvCommon_proj" : tactic => `(tactic| (unfold Conn.recvCommon; (repeat' split) <;> rfl))

theorem recvCommon_sendBlock (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).sendBlock = c.sendBlock := by recvCommon_proj
theorem recvCommon_encoder (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).encoder = c.encoder := by recvCommon_proj
theorem recvCommon_prefaceSent (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).prefaceSent = c.prefaceSent := by recvCommon_proj
theorem recvCommon_lastGoawaySent (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).lastGoawaySent = c.lastGoawaySent := by recvCommon_proj
theorem recvCommon_lastPeerStreamProcessed (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).lastPeerStreamProcessed = c.lastPeerStreamProcessed := by recvCommon_proj
theorem recvCommon_localObserved (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).localObserved = c.localObserved := by recvCommon_proj
theorem recvCommon_localPending (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).localPending = c.localPending := by recvCommon_proj
theorem recvCommon_peerSettings (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).peerSettings = c.peerSettings := by recvCommon_proj
theorem recvCommon_applicationStreams (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).applicationStreams = c.applicationStreams := by recvCommon_proj
theorem recvCommon_pendingPingAcks (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).pendingPingAcks = c.pendingPingAcks := by recvCommon_proj
theorem recvCommon_closed (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).closed = c.closed := by recvCommon_proj

theorem recvCommon_target {c : Conn} {h : FrameHeader} {p : Bytes}
    (ht : ∀ s, c.recvBlockTarget = some s → s ≤ maxStreamId) (hid : h.streamId ≤ maxStreamId) :
    ∀ s, (c.recvCommon h (decodeFrame h p)).recvBlockTarget = some s → s ≤ maxStreamId := by
  intro s hs
  cases hd : decodeFrame h p with
  | none => simp only [Conn.recvCommon, hd] at hs; exact ht s hs
  | some f =>
    obtain ⟨-, hh, hpp, -, -⟩ := decode_facts hd
    cases f with
    | headers s' es eh pad pri frag =>
      cases eh <;> simp [Conn.recvCommon, hd, Frame.fragment, Frame.endsBlock] at hs
      rw [← hs, hh _ _ _ _ _ _ rfl]; exact hid
    | pushPromise a eh pad pr frag =>
      cases eh <;> simp [Conn.recvCommon, hd, Frame.fragment, Frame.endsBlock] at hs
      rw [← hs]; have := hpp _ _ _ _ _ rfl; unfold maxStreamId; omega
    | continuation s' eh frag =>
      cases eh <;> simp [Conn.recvCommon, hd, Frame.fragment, Frame.endsBlock] at hs
      exact ht s hs
    | _ => simp only [Conn.recvCommon, hd, Frame.fragment] at hs; exact ht s hs

macro "aproj" c:ident P:term : tactic => `(tactic| (
  unfold Conn.applyAccepted
  split <;> (repeat' split) <;> first
    | rfl
    | (cases ($c).localPending <;> rfl)
    | (dsimp only
       rw [foldl_proj $P]
       intro acc p
       try dsimp only
       split <;> rfl)))

theorem applyAccepted_sendBlock (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).sendBlock = c.sendBlock := by aproj c Conn.sendBlock
theorem applyAccepted_encoder (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).encoder = c.encoder := by aproj c Conn.encoder
theorem applyAccepted_prefaceSent (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).prefaceSent = c.prefaceSent := by aproj c Conn.prefaceSent
theorem applyAccepted_lastGoawaySent (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).lastGoawaySent = c.lastGoawaySent := by aproj c Conn.lastGoawaySent
theorem applyAccepted_lastPeerStreamProcessed (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).lastPeerStreamProcessed = c.lastPeerStreamProcessed := by
  aproj c Conn.lastPeerStreamProcessed
theorem applyAccepted_applicationStreams (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).applicationStreams = c.applicationStreams := by
  aproj c Conn.applicationStreams
theorem applyAccepted_recvBlockTarget (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).recvBlockTarget = c.recvBlockTarget := by aproj c Conn.recvBlockTarget
theorem applyAccepted_closed (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).closed = c.closed := by aproj c Conn.closed

theorem applyAccepted_peerSettings (c : Conn) (f : Frame) (n : Nat)
    (hf : ∀ ps, f ≠ .settings false ps) : (c.applyAccepted f n).peerSettings = c.peerSettings := by
  unfold Conn.applyAccepted
  split <;> (repeat' split) <;> first
    | rfl
    | (cases c.localPending <;> rfl)
    | (exfalso; exact hf _ rfl)

theorem applyAccepted_peerSettings_settings (c : Conn) (ps : List Setting) (n : Nat) :
    (c.applyAccepted (.settings false ps) n).peerSettings =
      ps.foldl Settings.apply c.peerSettings := by
  unfold Conn.applyAccepted
  dsimp only
  rw [foldl_peerSettings]
  intro acc p
  try dsimp only
  split <;> rfl

theorem applyAccepted_pendingPingAcks (c : Conn) (f : Frame) (n : Nat) :
    ∀ d ∈ (c.applyAccepted f n).pendingPingAcks, d ∈ c.pendingPingAcks ∨ f = .ping false d := by
  intro d hd
  unfold Conn.applyAccepted at hd
  revert hd
  split <;> (repeat' split) <;> first
    | exact fun hd => Or.inl hd
    | (cases c.localPending <;> exact fun hd => Or.inl hd)
    | (simp only [List.mem_append, List.mem_singleton]
       rintro (hd | rfl)
       · exact Or.inl hd
       · exact Or.inr rfl)
    | (dsimp only
       rw [foldl_proj Conn.pendingPingAcks]
       · exact fun hd => Or.inl hd
       · intro acc p
         try dsimp only
         split <;> rfl)

theorem applyAccepted_views (c : Conn) (f : Frame) (n : Nat)
    (hv : c.localObserved ≤ c.localPending.length) :
    (c.applyAccepted f n).localObserved ≤ (c.applyAccepted f n).localPending.length := by
  unfold Conn.applyAccepted
  split <;> (repeat' split) <;> first
    | exact hv
    | (dsimp only
       rw [foldl_proj Conn.localObserved, foldl_proj Conn.localPending]
       · exact hv
       all_goals
         intro acc p
         try dsimp only
         split <;> rfl)
    | (rename_i ps rest hlp
       simp only [hlp, List.length_cons] at hv ⊢
       omega)
    | (cases hlp : c.localPending with
       | nil => rw [hlp] at hv; simp only [List.length_nil] at hv ⊢; omega
       | cons ps rest =>
         simp only [hlp, List.length_cons] at hv ⊢
         omega)

macro "rproj" : tactic => `(tactic| (
  unfold Conn.afterRecv
  cases ‹Response› <;> dsimp only <;> (repeat' split) <;>
    simp only [recvCommon_sendBlock, recvCommon_encoder, recvCommon_prefaceSent,
      recvCommon_lastGoawaySent, recvCommon_lastPeerStreamProcessed, recvCommon_peerSettings,
      recvCommon_closed, applyAccepted_sendBlock, applyAccepted_encoder,
      applyAccepted_prefaceSent, applyAccepted_lastGoawaySent,
      applyAccepted_lastPeerStreamProcessed]))

theorem afterRecv_sendBlock (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).sendBlock = c.sendBlock := by rproj
theorem afterRecv_encoder (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).encoder = c.encoder := by rproj
theorem afterRecv_prefaceSent (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).prefaceSent = c.prefaceSent := by rproj
theorem afterRecv_lastGoawaySent (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).lastGoawaySent = c.lastGoawaySent := by rproj
theorem afterRecv_lastPeerStreamProcessed (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).lastPeerStreamProcessed = c.lastPeerStreamProcessed := by rproj

theorem afterRecv_closed_error (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response)
    (hr : (∃ code, r = .connectionError code) ∨ ∃ s a b, r = .streamAndConnectionError s a b) :
    (c.afterRecv h p r).closed = true := by
  rcases hr with ⟨code, rfl⟩ | ⟨s, a, b, rfl⟩ <;> rfl

theorem afterRecv_views (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response)
    (hv : c.localObserved ≤ c.localPending.length) :
    (c.afterRecv h p r).localObserved ≤ (c.afterRecv h p r).localPending.length := by
  unfold Conn.afterRecv
  cases r <;> dsimp only
  case accept f =>
    have := applyAccepted_views (c.recvCommon h (decodeFrame h p)) f p.length
      (by rw [recvCommon_localObserved, recvCommon_localPending]; exact hv)
    split
    · split
      · exact this
      · exact this
    · exact this
  case streamError s code =>
    rw [recvCommon_localObserved, recvCommon_localPending]; exact hv
  case discard =>
    split <;> (try split) <;> (simp only [recvCommon_localObserved, recvCommon_localPending]; exact hv)
  all_goals exact hv

theorem settingsViews_length (a : Settings) : ∀ ps : List (List Setting),
    (settingsViews a ps).length = ps.length + 1
  | [] => rfl
  | ps :: rest => by simp [settingsViews, settingsViews_length _ rest]

theorem localViews_length (c : Conn) :
    c.localViews.length = c.localPending.length + 1 - c.localObserved := by
  simp [Conn.localViews, settingsViews_length]

theorem localViews_ne_nil {c : Conn} (hv : c.localObserved ≤ c.localPending.length) :
    c.localViews ≠ [] := by
  intro he
  have := localViews_length c
  rw [he] at this
  simp at this
  omega

/-- The settings snapshot a frame is matched against stays one the peer may
hold: some snapshot is compatible with every response `ReceiveAllowed` lets
through. -/
theorem observe_views {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {r : Response}
    (hv : c.localObserved ≤ c.localPending.length) (hra : ReceiveAllowed env c h p r) :
    (c.observeSettings env h p r).localObserved ≤ (c.observeSettings env h p r).localPending.length := by
  unfold Conn.observeSettings
  dsimp only
  have key : ∀ (q : Settings → Bool), (∃ view ∈ c.localViews, q view = true) →
      c.localObserved + c.localViews.findIdx q ≤ c.localPending.length := by
    intro q hq
    have := List.findIdx_lt_length_of_exists hq
    rw [localViews_length] at this
    omega
  apply key
  cases r with
  | accept f =>
    obtain ⟨view, hview, -, hall, -⟩ := hra
    exact ⟨view, hview, by simpa using hall⟩
  | discard =>
    obtain ⟨view, hview, -, hall⟩ := hra
    refine ⟨view, hview, ?_⟩
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp,
      beq_eq_false_iff_ne, ne_eq]
    exact hall
  | _ =>
    obtain ⟨hne, -⟩ := hra
    obtain ⟨view, hview⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨view, hview, rfl⟩

/-- An accepted SETTINGS frame carries SETTINGS_MAX_FRAME_SIZE values §6.5.2
allows: a value outside the range is a required connection error, which
acceptance excludes. -/
theorem settings_value_ok {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {view : Settings}
    {ps : List Setting} (hdec : decodeFrame h p = some (.settings false ps))
    (hok : ∀ v ∈ receiveViolationsAt env c h p view, v.mandatory = false) :
    ∀ q ∈ ps, SettingId.ofNat q.id = .maxFrameSize → minMaxFrameSize ≤ q.value := by
  intro q hq hid
  refine Classical.byContradiction fun hlt => ?_
  have hmem : Violation.conn .maxFrameSizeValue .protocolError ∈ receiveViolationsAt env c h p view := by
    unfold receiveViolationsAt
    simp only [hdec]
    apply mem_reported_of_conn _ rfl
    simp only [List.mem_append]
    left; left; right
    unfold settingsViolations
    simp only [List.mem_append, List.mem_flatMap]
    left
    refine ⟨q, hq, ?_⟩
    unfold settingValueViolations
    simp only [hid]
    have : q.value < minMaxFrameSize := Nat.lt_of_not_le hlt
    simp [this]
  exact absurd (hok _ hmem) (by simp [Violation.conn])

theorem foldl_apply_frameSize : ∀ (ps : List Setting) (st : Settings),
    minMaxFrameSize ≤ st.maxFrameSize →
    (∀ q ∈ ps, SettingId.ofNat q.id = .maxFrameSize → minMaxFrameSize ≤ q.value) →
    minMaxFrameSize ≤ (ps.foldl Settings.apply st).maxFrameSize
  | [], _, hs, _ => hs
  | q :: ps, st, hs, hq => by
    rw [List.foldl_cons]
    apply foldl_apply_frameSize ps _ _ (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    unfold Settings.apply
    split <;> (try exact hs)
    next hid => exact hq q (List.mem_cons_self ..) hid

theorem applicationStream_bound {c : Conn} {h : FrameHeader} {p : Bytes} {f : Frame}
    (hd : decodeFrame h p = some f) (ht : ∀ s, c.recvBlockTarget = some s → s ≤ maxStreamId)
    (hid : h.streamId ≤ maxStreamId) : ∀ s, c.applicationStream f = some s → s ≤ maxStreamId := by
  obtain ⟨hdt, hh, hpp, -, -⟩ := decode_facts hd
  intro s hs
  unfold Conn.applicationStream at hs
  cases f with
  | data s' es pad d =>
    simp only [Option.some.injEq] at hs
    rw [← hs, hdt _ _ _ _ rfl]; exact hid
  | headers s' es eh pad pri frag =>
    simp only [Frame.fragment] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      rw [← hs, hh _ _ _ _ _ _ rfl]; exact hid
    · simp at hs
  | pushPromise a eh pad pr frag =>
    simp only [Frame.fragment] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      rw [← hs]; have := hpp _ _ _ _ _ rfl; unfold maxStreamId; omega
    · simp at hs
  | continuation s' eh frag =>
    simp only [Frame.fragment] at hs
    split at hs
    · exact ht s hs
    · simp at hs
  | _ => simp [Frame.fragment] at hs

theorem afterRecv_accept_proj {β : Type} (proj : Conn → β)
    (hp : ∀ (d : Conn) (l : List Nat), proj { d with applicationStreams := l } = proj d)
    (c : Conn) (h : FrameHeader) (p : Bytes) (f : Frame) :
    proj (c.afterRecv h p (.accept f)) =
      proj ((c.recvCommon h (decodeFrame h p)).applyAccepted f p.length) := by
  unfold Conn.afterRecv
  dsimp only
  split
  · split
    · exact hp _ _
    · rfl
  · rfl

theorem afterRecv_other_proj {β : Type} (proj : Conn → β)
    (hp : ∀ (d : Conn) (ss : Streams), proj { d with streams := ss } = proj d)
    (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response)
    (hr : r = .discard ∨ ∃ s code, r = .streamError s code) :
    proj (c.afterRecv h p r) = proj (c.recvCommon h (decodeFrame h p)) := by
  rcases hr with rfl | ⟨s, code, rfl⟩
  · unfold Conn.afterRecv
    dsimp only
    split
    · split
      · exact hp _ _
      · rfl
    · split
      · exact hp _ _
      · rfl
    · rfl
  · exact hp _ _

theorem afterRecv_accept_applicationStreams (c : Conn) (h : FrameHeader) (p : Bytes) (f : Frame) :
    ∀ s ∈ (c.afterRecv h p (.accept f)).applicationStreams,
      s ∈ c.applicationStreams ∨ c.applicationStream f = some s := by
  intro s hs
  unfold Conn.afterRecv at hs
  dsimp only at hs
  revert hs
  split
  · next s' hs' =>
    split
    · simp only [List.mem_cons, applyAccepted_applicationStreams, recvCommon_applicationStreams]
      rintro (rfl | hs)
      · exact Or.inr hs'
      · exact Or.inl hs
    · simp only [applyAccepted_applicationStreams, recvCommon_applicationStreams]
      exact Or.inl
  · simp only [applyAccepted_applicationStreams, recvCommon_applicationStreams]
    exact Or.inl

/-! ## Frames that would open, reset or reserve stream 0 -/

theorem decode_frameType {h : FrameHeader} {p : Bytes} {f : Frame} (hd : decodeFrame h p = some f) :
    f.frameType = FrameType.ofNat h.type ∧ (∀ s code, f = .rstStream s code → s = h.streamId) := by
  unfold decodeFrame at hd
  split at hd
  · obtain rfl := Option.some.inj hd
    unfold decodeBody
    cases ht : FrameType.ofNat h.type <;> dsimp only <;> (try split) <;> simp [Frame.frameType]
  · simp at hd

theorem recvCommon_streams (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).streams = c.streams := by recvCommon_proj

theorem applyAccepted_streams (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).streams = c.streams.onRecv f := by
  unfold Conn.applyAccepted
  split <;> (repeat' split) <;> first
    | rfl
    | (cases c.localPending <;> rfl)
    | (dsimp only
       rw [foldl_proj Conn.streams]
       intro acc p
       try dsimp only
       split <;> rfl)

/-- §5.1.1, §6.2, §6.4, §6.6: a decoded frame that would open, reset or
reserve stream 0 breaks a required connection-level rule in every settings
snapshot: HEADERS and RST_STREAM on stream 0 (`streamIdViolations`), and
PUSH_PROMISE promising stream 0 (`pushViolations`). -/
theorem targets_zero_violation (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) {f : Frame} (hd : decodeFrame h p = some f)
    (ht : (∃ es eh pad pri frag, f = .headers 0 es eh pad pri frag) ∨
      (∃ a eh pad frag, f = .pushPromise a eh pad 0 frag) ∨ (∃ code, f = .rstStream 0 code)) :
    ∃ v ∈ receiveViolationsAt env c h p view, v.scope = .connection ∧ v.mandatory = true := by
  obtain ⟨-, hh, -, -, -⟩ := decode_facts hd
  obtain ⟨hty, hrs⟩ := decode_frameType hd
  rcases ht with ⟨es, eh, pad, pri, frag, rfl⟩ | ⟨a, eh, pad, frag, rfl⟩ | ⟨code, rfl⟩
  · have h0 := hh _ _ _ _ _ _ rfl
    refine ⟨Violation.conn .streamIdZero .protocolError, ?_, rfl, rfl⟩
    obtain ⟨rest, hrest⟩ := receiveViolationsAt_eq env c h p view
    rw [hrest]
    apply mem_reported_of_conn _ rfl
    apply List.mem_append_left
    unfold frameLevelViolations streamIdViolations
    simp only [Frame.frameType] at hty
    simp [← hty, ← h0]
  · refine ⟨Violation.conn .pushIllegalPromisedId .protocolError, ?_, rfl, rfl⟩
    unfold receiveViolationsAt
    simp only [hd]
    apply mem_reported_of_conn _ rfl
    simp only [List.mem_append]
    left; left; right
    unfold pushViolations
    simp [Role.initiates]
  · have h0 := hrs _ _ rfl
    refine ⟨Violation.conn .streamIdZero .protocolError, ?_, rfl, rfl⟩
    obtain ⟨rest, hrest⟩ := receiveViolationsAt_eq env c h p view
    rw [hrest]
    apply mem_reported_of_conn _ rfl
    apply List.mem_append_left
    unfold frameLevelViolations streamIdViolations
    simp only [Frame.frameType] at hty
    simp [← hty, ← h0]

/-- A frame `f` the receiver decoded whose own transition keeps stream 0 idle,
unless it breaks a required connection-level rule. -/
theorem onRecv_used0_or {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {view : Settings}
    {f : Frame} {ss : Streams} (h0 : ss.used 0 = none) (hd : decodeFrame h p = some f)
    (hno : ∀ v ∈ receiveViolationsAt env c h p view, v.mandatory = true → v.scope ≠ .connection) :
    (ss.onRecv f).used 0 = none := by
  have key : ∀ (ht : (∃ es eh pad pri frag, f = .headers 0 es eh pad pri frag) ∨
      (∃ a eh pad frag, f = .pushPromise a eh pad 0 frag) ∨ (∃ code, f = .rstStream 0 code)),
      False := fun ht => by
    obtain ⟨v, hv, hs, hm⟩ := targets_zero_violation env c h p view hd ht
    exact hno v hv hm hs
  apply onRecv_used0 ss f h0
  · intro s es eh pad pri frag hf h0'
    subst h0'
    exact key (Or.inl ⟨es, eh, pad, pri, frag, hf⟩)
  · intro a eh pad pr frag hf h0'
    subst h0'
    exact key (Or.inr (Or.inl ⟨a, eh, pad, frag, hf⟩))
  · intro s code hf h0'
    subst h0'
    exact key (Or.inr (Or.inr ⟨code, hf⟩))

/-- After a frame answered with a stream error, stream 0 is still idle. -/
theorem streamError_used0 {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {s : Nat}
    {code : ErrorCode} (hra : ReceiveAllowed env c h p (.streamError s code)) (ss : Streams) (hss : ss.used 0 = none) :
    (streamsAfterFrame ss (decodeFrame h p)).used 0 = none := by
  obtain ⟨hne, hall⟩ := hra
  obtain ⟨view, hview⟩ := List.exists_mem_of_ne_nil _ hne
  cases hd : decodeFrame h p with
  | none => exact hss
  | some f => exact onRecv_used0_or (view := view) hss hd (hall view hview).1

/-- A frame accepted, discarded, or answered with a stream error keeps the
invariant. -/
theorem good_recv {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {r : Response}
    (hg : Good c) (hid : h.streamId ≤ maxStreamId) (hra : ReceiveAllowed env c h p r)
    (hnc : (∃ f, r = .accept f) ∨ r = .discard ∨ ∃ s code, r = .streamError s code) :
    Good ((c.observeSettings env h p r).afterRecv h p r) := by
  have htarget : ∀ s, ((c.observeSettings env h p r).recvCommon h (decodeFrame h p)).recvBlockTarget =
      some s → s ≤ maxStreamId := recvCommon_target hg.target hid
  refine ⟨afterRecv_views _ h p r (observe_views hg.views hra), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [afterRecv_prefaceSent, afterRecv_sendBlock]; exact hg.preface
  · rw [afterRecv_sendBlock, afterRecv_encoder]; exact hg.block
  · rcases hnc with ⟨f, rfl⟩ | hother
    · rw [afterRecv_accept_proj Conn.peerSettings (fun _ _ => rfl)]
      by_cases hs : ∃ ps, f = .settings false ps
      · obtain ⟨ps, rfl⟩ := hs
        rw [applyAccepted_peerSettings_settings, recvCommon_peerSettings]
        obtain ⟨view, -, -, hall, hdec⟩ := hra
        exact foldl_apply_frameSize ps _ hg.frameSize (settings_value_ok hdec hall)
      · rw [applyAccepted_peerSettings _ _ _ (fun ps he => hs ⟨ps, he⟩), recvCommon_peerSettings]
        exact hg.frameSize
    · rw [afterRecv_other_proj Conn.peerSettings (fun _ _ => rfl) _ h p r hother,
        recvCommon_peerSettings]
      exact hg.frameSize
  · rw [afterRecv_lastPeerStreamProcessed]; exact hg.processed
  · rw [afterRecv_lastGoawaySent, afterRecv_lastPeerStreamProcessed]; exact hg.goaway
  · rcases hnc with ⟨f, rfl⟩ | hother
    · intro s hs
      rcases afterRecv_accept_applicationStreams _ h p f s hs with hs | hs
      · exact hg.app s hs
      · obtain ⟨view, -, -, -, hdec⟩ := hra
        exact applicationStream_bound hdec hg.target hid s hs
    · intro s hs
      rw [afterRecv_other_proj Conn.applicationStreams (fun _ _ => rfl) _ h p r hother,
        recvCommon_applicationStreams] at hs
      exact hg.app s hs
  · rcases hnc with ⟨f, rfl⟩ | hother
    · rw [afterRecv_accept_proj Conn.recvBlockTarget (fun _ _ => rfl), applyAccepted_recvBlockTarget]
      exact htarget
    · rw [afterRecv_other_proj Conn.recvBlockTarget (fun _ _ => rfl) _ h p r hother]
      exact htarget
  · rcases hnc with ⟨f, rfl⟩ | hother
    · rw [afterRecv_accept_proj Conn.pendingPingAcks (fun _ _ => rfl)]
      intro d hd
      rcases applyAccepted_pendingPingAcks _ f p.length d hd with hd | rfl
      · rw [recvCommon_pendingPingAcks] at hd
        exact hg.pings d hd
      · obtain ⟨view, -, -, -, hdec⟩ := hra
        exact (decode_facts hdec).2.2.2.1 _ _ rfl
    · rw [afterRecv_other_proj Conn.pendingPingAcks (fun _ _ => rfl) _ h p r hother,
        recvCommon_pendingPingAcks]
      exact hg.pings
  · rcases hnc with ⟨f, rfl⟩ | rfl | ⟨s, code, rfl⟩
    · rw [afterRecv_accept_proj Conn.streams (fun _ _ => rfl), applyAccepted_streams,
        recvCommon_streams]
      obtain ⟨view, -, -, hall, hdec⟩ := hra
      exact onRecv_used0_or (view := view) hg.zero hdec (fun v hv hm => by
        rw [hall v hv] at hm; exact absurd hm (by decide))
    · unfold Conn.afterRecv
      dsimp only
      split
      · split
        · show ((Conn.recvCommon _ h (decodeFrame h p)).streams.bump _).used 0 = none
          rw [Streams.bump_used, recvCommon_streams]; exact hg.zero
        · rw [recvCommon_streams]; exact hg.zero
      · split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          refine used0_bump_set ?_ ?_
          · rw [recvCommon_streams]; exact hg.zero
          · intro h0
            have := hcond.1.2
            rw [h0] at this
            simp [Role.initiates] at this
        · rw [recvCommon_streams]; exact hg.zero
      · rw [recvCommon_streams]; exact hg.zero
    · show (streamsAfterFrame ((c.observeSettings env h p (.streamError s code)).recvCommon h
        (decodeFrame h p)).streams (decodeFrame h p)).used 0 = none
      rw [recvCommon_streams]
      exact streamError_used0 hra c.streams hg.zero

theorem sendAll_closed {c : Conn} (hc : c.closed = true) (out : List Frame) :
    (c.sendAll out).closed = true := by
  induction out generalizing c with
  | nil => exact hc
  | cons f fs ih => exact ih (afterSend_closed c f hc)

theorem sendAll_append (c : Conn) (a b : List Frame) : c.sendAll (a ++ b) = (c.sendAll a).sendAll b :=
  List.foldl_append

/-- For a stream error every settings snapshot is compatible, so the
observation changes nothing. -/
theorem observe_streamError {env : Env} {c : Conn} {h : FrameHeader} {p : Bytes} {s : Nat}
    {code : ErrorCode} (hne : c.localViews ≠ []) :
    c.observeSettings env h p (.streamError s code) = c := by
  unfold Conn.observeSettings
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  simp only [hx, List.findIdx_cons, ite_true, Nat.add_zero]

/-- The invariant holds in every open reachable state. -/
def Inv (c : Conn) : Prop := c.closed = false → Good c

theorem inv_of_closed {c : Conn} (hc : c.closed = true) : Inv c := fun h => by
  rw [hc] at h; exact absurd h (by decide)

theorem inv_init (r : Role) (L : Hpack.Limits) : Inv (Conn.init r L) := fun _ => by
  refine ⟨Nat.le_refl _, fun _ => rfl, fun b blk h => ?_, Nat.le_refl _, ?_, fun last h => ?_,
    fun s h => ?_, fun s h => ?_, fun d h => ?_, rfl⟩
  all_goals simp [Conn.init] at *
  all_goals decide

theorem inv_step {env : Env} {c c' : Conn} {e : Event} (hi : Inv c) (hs : Conn.Step env c e c') :
    Inv c' := by
  cases hs with
  | magicValid hc _ =>
    have hg := hi hc
    exact fun _ => ⟨hg.views, hg.preface, hg.block, hg.frameSize, hg.processed, hg.goaway, hg.app,
      hg.target, hg.pings, hg.zero⟩
  | magicInvalid => exact inv_of_closed (sendAll_closed rfl _)
  | @recv frame h p r out hc _ hp _ hra hrf =>
    have hg := hi hc
    have hid : h.streamId ≤ maxStreamId := by
      unfold parseHeader at hp
      split at hp
      · simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rw [← hp.1]
        simp only [maxStreamId]
        exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))
      · simp at hp
    cases r with
    | accept f =>
      obtain rfl : out = [] := hrf
      exact fun _ => good_recv hg hid hra (Or.inl ⟨f, rfl⟩)
    | discard =>
      obtain rfl : out = [] := hrf
      exact fun _ => good_recv hg hid hra (Or.inr (Or.inl rfl))
    | streamError s code =>
      obtain ⟨pre, rfl, -, hpre, hready, -⟩ := hrf
      have hne := hra.1
      rw [observe_streamError hne, sendAll_append]
      have hg1 : Good (c.afterRecv h p (.streamError s code)) := by
        have := good_recv (r := .streamError s code) hg hid hra (Or.inr (Or.inr ⟨s, code, rfl⟩))
        rwa [observe_streamError hne] at this
      have hg2 := good_sendAll hg1 hpre
      have hb : ((c.afterRecv h p (.streamError s code)).sendAll pre).sendBlock = none := by
        unfold Conn.readyToRespond at hready
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hready
        exact hready.1.2
      have hs0 : s ≠ 0 := by
        intro h0
        subst h0
        obtain ⟨view, hview⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨-, -, hst, -, -⟩ := (hra.2 view hview).2
        exact hst (Streams.state_zero (streamError_used0 hra c.streams hg.zero))
      exact fun _ => good_afterSend_rst hg2 hb hs0
    | connectionError code =>
      exact inv_of_closed (sendAll_closed (afterRecv_closed_error _ h p _ (Or.inl ⟨code, rfl⟩)) _)
    | streamAndConnectionError s a b =>
      exact inv_of_closed
        (sendAll_closed (afterRecv_closed_error _ h p _ (Or.inr ⟨s, a, b, rfl⟩)) _)
  | send hv =>
    exact fun _ => good_afterSend (hi (sendViolations_nil hv.1).1) hv
  | peerSaw s hc =>
    have hg := hi hc
    exact fun _ => ⟨hg.views, hg.preface, hg.block, hg.frameSize, hg.processed, hg.goaway, hg.app,
      hg.target, hg.pings, markPeerSaw_used0 _ s hg.zero⟩
  | process s hc hs hd =>
    have hg := hi hc
    refine fun _ => ⟨hg.views, hg.preface, hg.block, hg.frameSize, ?_, ?_, hg.app, hg.target,
      hg.pings, hg.zero⟩
    · show (if c.role.peer.initiates s then max c.lastPeerStreamProcessed s
        else c.lastPeerStreamProcessed) ≤ maxStreamId
      have := hg.app s hs
      have := hg.processed
      split <;> omega
    · intro last hl
      obtain ⟨h1, h2⟩ := hg.goaway last hl
      refine ⟨?_, h2⟩
      show (if c.role.peer.initiates s then max c.lastPeerStreamProcessed s
        else c.lastPeerStreamProcessed) ≤ last
      unfold Conn.discardable at hd
      change c.lastGoawaySent = some last at hl
      rw [hl] at hd
      split
      · next hpi =>
        simp only [hpi, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at hd
        omega
      · exact h1
  | eof => exact inv_of_closed rfl
  | eofSettings => exact inv_of_closed (sendAll_closed rfl _)
  | close => exact inv_of_closed rfl

theorem inv_of_reachable {c : Conn} (hr : Conn.Reachable c) : Inv c := by
  induction hr with
  | init r L => exact inv_init r L
  | step env e _ hs ih => exact inv_step ih hs

/-- Every open reachable state meets the invariant. -/
theorem good_of_reachable {c : Conn} (hr : Conn.Reachable c) (hc : c.closed = false) : Good c :=
  inv_of_reachable hr hc

/-! ## Getting ready to send an error frame or a reply -/

theorem minMaxFrameSize_ge : 8 ≤ minMaxFrameSize := by decide

theorem sendAll_cons (c : Conn) (f : Frame) (fs : List Frame) :
    c.sendAll (f :: fs) = (c.afterSend f).sendAll fs := rfl

theorem sendAll_nil (c : Conn) : c.sendAll [] = c := rfl

theorem sendsValid_append : ∀ {c : Conn} {a : List Frame} {b : List Frame},
    SendsValid c a → SendsValid (c.sendAll a) b → SendsValid c (a ++ b)
  | _, [], _, _, hb => hb
  | _, _ :: _, _, ⟨hf, ha⟩, hb => ⟨hf, sendsValid_append ha hb⟩

theorem sendAll_prefaceSent : ∀ {c : Conn} (out : List Frame), c.prefaceSent = true →
    (c.sendAll out).prefaceSent = true
  | _, [], h => h
  | c, f :: fs, _ => sendAll_prefaceSent fs (afterSend_prefaceSent c f)

/-- §3.4: the preface SETTINGS (empty) may go first. -/
theorem sendValid_preface {c : Conn} (hg : Good c) (hc : c.closed = false)
    (hp : c.prefaceSent = false) : SendValid c (.settings false []) := by
  have hb := hg.preface hp
  refine ⟨?_, by simp [SendCompressionValid, Frame.fragment]⟩
  simp [sendViolations, hc, hb, hp, Frame.payload, Frame.frameType, Frame.streamId, maxStreamId]

/-- §4.3: one more octet of this endpoint's field block, in a CONTINUATION
frame without END_HEADERS. -/
theorem sendValid_cont {c : Conn} {b : Nat} {blk : Bytes} {x : UInt8} {rest : Bytes}
    {hs : List Hpack.Input} {x' : Hpack.Ctx} (hg : Good c) (hc : c.closed = false)
    (hb : c.sendBlock = some (b, blk))
    (he : Hpack.EncoderAllowed c.encoder hs (blk ++ x :: rest) x') :
    SendValid c (.continuation b false [x]) := by
  obtain ⟨hb0, hbm, -⟩ := hg.block b blk hb
  have hpre : c.prefaceSent = true := by
    cases hps : c.prefaceSent with
    | true => rfl
    | false => rw [hg.preface hps] at hb; simp at hb
  have hfs := hg.frameSize
  have h8 := minMaxFrameSize_ge
  refine ⟨?_, ?_⟩
  · simp [sendViolations, hc, hb, hpre, hb0, Frame.payload, Frame.frameType, Frame.streamId,
      stateAllowsSend]
    omega
  · simp only [SendCompressionValid, Frame.fragment, Frame.endsBlock, Conn.sendPrefix, Frame.frameType,
      hb]
    exact ⟨rest, hs, x', by simpa using he⟩

/-- §4.3: the CONTINUATION frame with END_HEADERS that ends this endpoint's
field block. -/
theorem sendValid_contEnd {c : Conn} {b : Nat} {blk : Bytes}
    {hs : List Hpack.Input} {x' : Hpack.Ctx} (hg : Good c) (hc : c.closed = false)
    (hb : c.sendBlock = some (b, blk)) (he : Hpack.EncoderAllowed c.encoder hs blk x') :
    SendValid c (.continuation b true []) := by
  obtain ⟨hb0, hbm, -⟩ := hg.block b blk hb
  have hpre : c.prefaceSent = true := by
    cases hps : c.prefaceSent with
    | true => rfl
    | false => rw [hg.preface hps] at hb; simp at hb
  refine ⟨?_, ?_⟩
  · simp [sendViolations, hc, hb, hpre, hb0, Frame.payload, Frame.frameType, Frame.streamId,
      stateAllowsSend]
    exact hbm
  · simp only [SendCompressionValid, Frame.fragment, Frame.endsBlock, Conn.sendPrefix, Frame.frameType,
      hb]
    exact ⟨hs, x', by simpa using he⟩

/-- §4.3: an endpoint can always finish its own field block with
CONTINUATION frames. -/
theorem finish_block : ∀ (suffix : Bytes) {c : Conn} {b : Nat} {blk : Bytes}
    {hs : List Hpack.Input} {x' : Hpack.Ctx}, Good c → c.closed = false →
    c.sendBlock = some (b, blk) → Hpack.EncoderAllowed c.encoder hs (blk ++ suffix) x' →
    ∃ pre, pre.all Frame.preliminary = true ∧ SendsValid c pre ∧
      (c.sendAll pre).sendBlock = none ∧ (c.sendAll pre).closed = false
  | [], c, b, blk, hs, x', hg, hc, hb, he => by
    refine ⟨[.continuation b true []], rfl, ⟨sendValid_contEnd hg hc hb (by simpa using he), trivial⟩,
      ?_, ?_⟩
    · rw [sendAll_cons, sendAll_nil, afterSend_sendBlock_some c _ [] rfl]
      rfl
    · rw [sendAll_cons, sendAll_nil, afterSend_closed_of_not_goaway c _ (by simp [Frame.frameType])]
      exact hc
  | x :: rest, c, b, blk, hs, x', hg, hc, hb, he => by
    have hv := sendValid_cont hg hc hb he
    have hb' : (c.afterSend (.continuation b false [x])).sendBlock = some (b, blk ++ [x]) := by
      rw [afterSend_sendBlock_some c _ [x] rfl]
      simp [Frame.endsBlock, Frame.streamId, Conn.sendPrefix, Frame.frameType, hb]
    have he' : Hpack.EncoderAllowed (c.afterSend (.continuation b false [x])).encoder hs
        ((blk ++ [x]) ++ rest) x' := by
      rw [afterSend_encoder c _ rfl (by simp [Frame.frameType])]
      simpa using he
    have hc' : (c.afterSend (.continuation b false [x])).closed = false := by
      rw [afterSend_closed_of_not_goaway c _ (by simp [Frame.frameType])]; exact hc
    obtain ⟨pre, hpl, hpv, hpb, hpc⟩ := finish_block rest (good_afterSend hg hv) hc' hb' he'
    exact ⟨.continuation b false [x] :: pre, by simpa [Frame.preliminary] using hpl, ⟨hv, hpv⟩, hpb, hpc⟩

/-- §6.5.3: an owed SETTINGS acknowledgement may be sent once the preface is
out and no field block of this endpoint is in progress. -/
theorem sendValid_ack {c : Conn} (hc : c.closed = false)
    (hp : c.prefaceSent = true) (hb : c.sendBlock = none) (ha : c.settingsToAck ≠ []) :
    SendValid c (.settings true []) := by
  refine ⟨?_, by simp [SendCompressionValid, Frame.fragment]⟩
  have : c.settingsToAck.isEmpty = false := by
    cases h : c.settingsToAck with
    | nil => exact absurd h ha
    | cons _ _ => rfl
  simp [sendViolations, hc, hb, hp, this, Frame.payload, Frame.frameType, Frame.streamId, maxStreamId]

/-- §6.5.3: every owed SETTINGS acknowledgement can be sent. -/
theorem send_acks : ∀ (n : Nat) {c : Conn}, c.settingsToAck.length = n → Good c → c.closed = false →
    c.prefaceSent = true → c.sendBlock = none →
    ∃ pre, pre.all Frame.preliminary = true ∧ SendsValid c pre ∧
      (c.sendAll pre).settingsToAck = [] ∧ (c.sendAll pre).sendBlock = none ∧
      (c.sendAll pre).prefaceSent = true ∧ (c.sendAll pre).closed = false
  | 0, c, hn, _, hc, hp, hb => ⟨[], rfl, trivial, List.eq_nil_of_length_eq_zero hn, hb, hp, hc⟩
  | n + 1, c, hn, hg, hc, hp, hb => by
    have ha : c.settingsToAck ≠ [] := by intro h; rw [h] at hn; simp at hn
    have hv := sendValid_ack hc hp hb ha
    have hn' : (c.afterSend (.settings true [])).settingsToAck.length = n := by
      rw [afterSend_settingsToAck_ack, List.length_tail, hn]; rfl
    have hc' : (c.afterSend (.settings true [])).closed = false := by
      rw [afterSend_closed_of_not_goaway c _ (by simp [Frame.frameType])]; exact hc
    have hb' : (c.afterSend (.settings true [])).sendBlock = none := by
      rw [afterSend_sendBlock_none c _ rfl]; exact hb
    obtain ⟨pre, hpl, hpv, h1, h2, h3, h4⟩ :=
      send_acks n hn' (good_afterSend hg hv) hc' (afterSend_prefaceSent c _) hb'
    exact ⟨.settings true [] :: pre, by simpa [Frame.preliminary] using hpl, ⟨hv, hpv⟩, h1, h2, h3, h4⟩

/-- §3.4, §4.3, §6.5.3: from every open state meeting the invariant, the
endpoint can send what makes it ready to send an error frame
(`Conn.readyToRespond`): its preface, the rest of its own field block, and
the SETTINGS acknowledgements it owes. -/
theorem ready {c : Conn} (hg : Good c) (hc : c.closed = false) :
    ∃ pre, pre.all Frame.preliminary = true ∧ SendsValid c pre ∧
      (c.sendAll pre).readyToRespond = true ∧ (c.sendAll pre).closed = false := by
  -- The preface, if not yet sent.
  obtain ⟨p1, hl1, hv1, hp1, hb1, hc1⟩ : ∃ p1, p1.all Frame.preliminary = true ∧ SendsValid c p1 ∧
      (c.sendAll p1).prefaceSent = true ∧
      (∀ b blk, (c.sendAll p1).sendBlock = some (b, blk) → c.sendBlock = some (b, blk)) ∧
      (c.sendAll p1).closed = false := by
    cases hp : c.prefaceSent with
    | true => exact ⟨[], rfl, trivial, hp, fun _ _ h => h, hc⟩
    | false =>
      refine ⟨[.settings false []], rfl, ⟨sendValid_preface hg hc hp, trivial⟩,
        afterSend_prefaceSent c (.settings false []), fun b blk h => ?_, ?_⟩
      · rwa [sendAll_cons, sendAll_nil, afterSend_sendBlock_none c _ rfl] at h
      · rw [sendAll_cons, sendAll_nil, afterSend_closed_of_not_goaway c _ (by simp [Frame.frameType])]
        exact hc
  have hg1 := good_sendAll hg hv1
  -- The rest of the field block.
  obtain ⟨p2, hl2, hv2, hb2, hc2, hpp2⟩ : ∃ p2, p2.all Frame.preliminary = true ∧
      SendsValid (c.sendAll p1) p2 ∧ ((c.sendAll p1).sendAll p2).sendBlock = none ∧
      ((c.sendAll p1).sendAll p2).closed = false ∧
      ((c.sendAll p1).sendAll p2).prefaceSent = true := by
    cases hb : (c.sendAll p1).sendBlock with
    | none => exact ⟨[], rfl, trivial, hb, hc1, hp1⟩
    | some bb =>
      obtain ⟨b, blk⟩ := bb
      obtain ⟨-, -, suffix, hs, x', he⟩ := hg1.block b blk hb
      obtain ⟨p2, hl, hv, hb', hc'⟩ := finish_block suffix hg1 hc1 hb he
      exact ⟨p2, hl, hv, hb', hc', sendAll_prefaceSent p2 hp1⟩
  have hg2 := good_sendAll hg1 hv2
  -- The owed SETTINGS acknowledgements.
  obtain ⟨p3, hl3, hv3, ha3, hb3, hp3, hc3⟩ :=
    send_acks _ rfl hg2 hc2 hpp2 hb2
  refine ⟨p1 ++ p2 ++ p3, ?_, ?_, ?_, ?_⟩
  · simp [List.all_append, hl1, hl2, hl3]
  · exact sendsValid_append (sendsValid_append hv1 hv2) (by rw [sendAll_append]; exact hv3)
  · rw [sendAll_append, sendAll_append]
    simp [Conn.readyToRespond, hp3, hb3, ha3]
  · rw [sendAll_append, sendAll_append]; exact hc3

/-- §6.8: the Last-Stream-ID a GOAWAY may carry: the one already sent, or the
highest peer stream processed. -/
def goawayLast (c : Conn) : Nat :=
  match c.lastGoawaySent with
  | some prev => prev
  | none => c.lastPeerStreamProcessed

theorem goawayLast_ok {c : Conn} (hg : Good c) : goawayLastViolations c (goawayLast c) = [] := by
  unfold goawayLastViolations goawayLast
  cases hl : c.lastGoawaySent with
  | none =>
    have := hg.processed
    simp only [List.append_eq_nil_iff]
    refine ⟨⟨by simp; omega, by simp⟩, by simp⟩
  | some prev =>
    obtain ⟨h1, h2⟩ := hg.goaway prev hl
    simp only [List.append_eq_nil_iff]
    refine ⟨⟨by simp; omega, by simp⟩, by simp; omega⟩

/-- §5.4.1, §6.8: once ready, the endpoint may send GOAWAY. -/
theorem sendValid_goaway {c : Conn} {code : ErrorCode} (hg : Good c) (hc : c.closed = false)
    (hr : c.readyToRespond = true) (hcode : code.valid = true) :
    SendValid c (.goaway (goawayLast c) code []) := by
  unfold Conn.readyToRespond at hr
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hr
  obtain ⟨⟨hp, hb⟩, ha⟩ := hr
  have hfs := hg.frameSize
  have h8 := minMaxFrameSize_ge
  refine ⟨?_, by simp [SendCompressionValid, Frame.fragment]⟩
  have hgl := goawayLast_ok hg
  simp [sendViolations, hc, hb, hp, ha, hcode, hgl, Frame.payload, Frame.frameType, Frame.streamId,
    Http2.Properties.length_beBytes, maxStreamId]
  omega

/-! ## Never stuck -/

/-- §5.4.1, §6.8: a connection error may always be reported with GOAWAY:
the frames that make the endpoint ready, then a GOAWAY with a Last-Stream-ID
the §6.8 rules allow. -/
theorem connectionError_frames {c : Conn} (hg : Good c) (hc : c.closed = false)
    (vs : List Violation) {code : ErrorCode} (hcode : code.valid = true) :
    ∃ out, ResponseFrames c vs (.connectionError code) out := by
  obtain ⟨pre, hl, hv, hr, hcl⟩ := ready hg hc
  have hg' := good_sendAll hg hv
  exact ⟨pre ++ [.goaway (goawayLast (c.sendAll pre)) code []], Or.inr
    ⟨pre, goawayLast (c.sendAll pre), [], rfl, hl, hv, hr, hcode, goawayLast_ok hg',
      sendValid_goaway hg' hcl hr hcode⟩⟩

/-- Never stuck, receiving (§4.1, §5.4, §6.8): in every open state an
endpoint can reach, once the client magic is behind it, every frame that
arrives has an allowed response, sent with the frames the response requires.
The response is to accept the frame, to discard it (§5.4.2, §6.8), or a
connection error of type PROTOCOL_ERROR reported with GOAWAY. -/
theorem recv_never_stuck {c : Conn} (hr : Conn.Reachable c) (hc : c.closed = false)
    (hm : c.magicReceived = true) (env : Env) {frame : Bytes} {h : FrameHeader} {p : Bytes}
    (hp : parseHeader frame = some (h, p)) (hl : p.length = h.length) :
    ∃ r out c', Conn.Step env c (.recv frame r out) c' ∧
      (r = .connectionError .protocolError ∨ r = .discard ∨ ∃ f, r = .accept f) := by
  have hg := good_of_reachable hr hc
  obtain ⟨r, hra, hk⟩ := response_exists env c h p (localViews_ne_nil hg.views)
  have hrf : ∃ out, ResponseFrames (c.responseBase h p r) (receiveViolations env c h p) r out := by
    rcases hk with rfl | rfl | ⟨f, rfl⟩
    · exact connectionError_frames hg hc _ (by decide)
    · exact ⟨[], rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨out, hrf⟩ := hrf
  exact ⟨r, out, _, Conn.Step.recv hc hm hp hl hra hrf, hk⟩

/-- Never stuck, the client magic (§3.4): a server that has not yet read the
client magic can take a step on any 24 octets: the magic itself, or an
invalid preface, a connection error. -/
theorem magic_never_stuck {c : Conn} (hc : c.closed = false) (hm : c.magicReceived = false)
    (env : Env) {octets : Bytes} (hlen : octets.length = clientMagic.length) :
    ∃ out c', Conn.Step env c (.magic octets out) c' := by
  by_cases he : octets = clientMagic
  · subst he
    exact ⟨[], _, Conn.Step.magicValid hc hm⟩
  · refine ⟨[], _, Conn.Step.magicInvalid (code := .protocolError) hc hm (Nat.le_of_eq hlen) ?_ (by decide) (Or.inl ⟨rfl, rfl⟩)⟩
    rw [hlen, List.take_length]
    exact he

/-- Never stuck, end of input (§5.4.3, §6.5): when the input ends without a
complete frame, the endpoint can take the step that ends the connection. -/
theorem eof_never_stuck {c : Conn} (hc : c.closed = false) (env : Env) {trailing : Bytes}
    (hs : splitFrame trailing = none) :
    ∃ e out c', Conn.Step env c (.eof trailing e out) c' := by
  cases hi : incompleteSettings trailing with
  | false => exact ⟨none, [], _, Conn.Step.eof trailing hc hs hi⟩
  | true =>
    exact ⟨some .protocolError, [], _, Conn.Step.eofSettings hc hi (by decide) (Or.inl ⟨rfl, rfl⟩)⟩

/-- §6.7: every owed PING reply can be sent once the endpoint is ready. -/
theorem send_pings : ∀ (n : Nat) {c : Conn}, c.pendingPingAcks.length = n → Good c →
    c.closed = false → c.readyToRespond = true →
    ∃ out, SendsValid c out ∧ (c.sendAll out).pendingPingAcks = [] ∧
      (c.sendAll out).settingsToAck = [] ∧ (c.sendAll out).closed = false
  | 0, c, hn, _, hc, hr => by
    unfold Conn.readyToRespond at hr
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hr
    exact ⟨[], trivial, List.eq_nil_of_length_eq_zero hn, hr.2, hc⟩
  | n + 1, c, hn, hg, hc, hr => by
    obtain ⟨d, ds, hd⟩ : ∃ d ds, c.pendingPingAcks = d :: ds := by
      cases h : c.pendingPingAcks with
      | nil => rw [h] at hn; simp at hn
      | cons d ds => exact ⟨d, ds, rfl⟩
    have hd8 := hg.pings d (by rw [hd]; exact List.mem_cons_self ..)
    have hr' := hr
    unfold Conn.readyToRespond at hr'
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hr'
    obtain ⟨⟨hp, hb⟩, ha⟩ := hr'
    have hfs := hg.frameSize
    have h8 := minMaxFrameSize_ge
    have hv : SendValid c (.ping true d) := by
      refine ⟨?_, by simp [SendCompressionValid, Frame.fragment]⟩
      simp [sendViolations, hc, hb, hp, ha, hd, hd8, Frame.payload, Frame.frameType,
        Frame.streamId, maxStreamId]
      omega
    have hn' : (c.afterSend (.ping true d)).pendingPingAcks.length = n := by
      rw [afterSend_pendingPingAcks_ack, hd]
      rw [hd] at hn
      simpa using hn
    have hc' : (c.afterSend (.ping true d)).closed = false := by
      rw [afterSend_closed_of_not_goaway c _ (by simp [Frame.frameType])]; exact hc
    have hr2 : (c.afterSend (.ping true d)).readyToRespond = true := by
      unfold Conn.readyToRespond
      rw [afterSend_prefaceSent, afterSend_sendBlock_none c _ rfl,
        afterSend_settingsToAck c _ (by simp), hb, ha]
      rfl
    obtain ⟨out, hov, h1, h2, h3⟩ := send_pings n hn' (good_afterSend hg hv) hc' hr2
    exact ⟨.ping true d :: out, ⟨hv, hov⟩, h1, h2, h3⟩

/-- Every owed reply can be sent (§3.4, §6.5.3, §6.7): in every open state an
endpoint can reach, there is a sequence of frames, each one `SendValid`
allows when it is sent, after which the endpoint owes no SETTINGS
acknowledgement and no PING reply, and the connection is still open. -/
theorem replies_can_be_sent {c : Conn} (hr : Conn.Reachable c) (hc : c.closed = false) :
    ∃ out, SendsValid c out ∧ (c.sendAll out).settingsToAck = [] ∧
      (c.sendAll out).pendingPingAcks = [] ∧ (c.sendAll out).closed = false := by
  have hg := good_of_reachable hr hc
  obtain ⟨pre, -, hv, hrd, hcl⟩ := ready hg hc
  obtain ⟨out, hov, h1, h2, h3⟩ := send_pings _ rfl (good_sendAll hg hv) hcl hrd
  refine ⟨pre ++ out, sendsValid_append hv hov, ?_, ?_, ?_⟩ <;> rw [sendAll_append]
  · exact h2
  · exact h1
  · exact h3

/-! ## A frame on a stream this endpoint reset

Before the §5.4.2 discard was added to `ReceiveAllowedAt`, this reachable
state had no allowed response to this frame: the client of
`RunWitness` opens stream 1 and resets it, and then receives a DATA frame on
stream 1 with the PADDED flag and no Pad Length octet. That frame does not
decode (§6.1), its only violation is a stream error on stream 1, which §5.4
("The first stream error reported for a given stream prevents any other
errors on that stream from being reported") drops because RST_STREAM was
sent, so no error can be reported, and nothing is decoded to accept. §5.4.2
says such frames "can be ignored"; discarding is now the only response. -/

section ResetStream

open Http2.Properties.RunWitness

def fOpen : Frame := .headers 1 false true none none []
def fReset : Frame := .rstStream 1 .cancel
def sOpen : Conn := s3.afterSend fOpen
def sReset : Conn := sOpen.afterSend fReset

/-- A padded DATA frame with no payload on stream 1. -/
def hPadded : FrameHeader := ⟨0, 0, 0x08, false, 1⟩

theorem sReset_reachable : Conn.Reachable sReset := by
  have h0 := Conn.Reachable.init Role.client L0
  have h1 := Conn.Reachable.step env0 _ h0 step0
  have h2 := Conn.Reachable.step env0 _ h1 step1
  have h3 := Conn.Reachable.step env0 _ h2 step2
  have enc : ∃ hs x', Hpack.EncoderAllowed s3.encoder hs [] x' := by
    refine ⟨[], _, [], rfl, ⟨[], [], rfl, by simp, by simp⟩, ?_, by simp, [], _, rfl, rfl, rfl,
      by simp⟩
    show Hpack.PendingMet s3.encoder []
    have : s3.encoder.pendingMin = none := by decide +kernel
    simp [Hpack.PendingMet, this]
  have h4 := Conn.Reachable.step env0 (.send fOpen) h3 (.send ⟨by decide +kernel, by
    simpa [SendCompressionValid, fOpen, Frame.fragment, Frame.endsBlock, Conn.sendPrefix,
      Frame.frameType] using enc⟩)
  exact Conn.Reachable.step env0 (.send fReset) h4
    (.send ⟨by decide +kernel, by simp [SendCompressionValid, fReset, Frame.fragment]⟩)

theorem sReset_violations :
    ∀ view ∈ sReset.localViews, receiveViolationsAt env0 sReset hPadded [] view = [] := by
  decide +kernel

/-- The frame is discarded, and no other response is allowed. -/
theorem sReset_discard (r : Response) :
    ReceiveAllowed env0 sReset hPadded [] r ↔ r = .discard := by
  have hd : decodeFrame hPadded [] = none := by decide +kernel
  have hv : sReset.localAcked ∈ sReset.localViews := by decide +kernel
  constructor
  · intro hr
    cases r with
    | accept f =>
      obtain ⟨view, -, -, -, h⟩ := hr
      simp [hd] at h
    | discard => rfl
    | streamError s code =>
      obtain ⟨-, -, ⟨v, hm, -⟩, -⟩ := hr.2 _ hv
      simp [sReset_violations _ hv] at hm
    | connectionError code =>
      obtain ⟨v, hm, -⟩ := hr.2 _ hv
      simp [sReset_violations _ hv] at hm
    | streamAndConnectionError s a b =>
      obtain ⟨-, ⟨v, hm, -⟩, -⟩ := hr.2 _ hv
      simp [sReset_violations _ hv] at hm
  · rintro rfl
    refine ⟨_, hv, Or.inr (by decide +kernel), ?_⟩
    decide +kernel

end ResetStream

end Http2.Properties.Progress
