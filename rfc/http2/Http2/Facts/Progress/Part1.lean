import Http2.Facts.Run
import Http2.Facts.Wire
import Http2.Spec.Progress

section

set_option autoImplicit false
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


theorem foldl_peerSettings (g : Conn → Setting → Conn)
    (hg : ∀ acc p, (g acc p).peerSettings = acc.peerSettings.apply p) : ∀ (ps : List Setting) (c : Conn),
    (ps.foldl g c).peerSettings = ps.foldl Settings.apply c.peerSettings
  | [], _ => rfl
  | p :: ps, c => by rw [List.foldl_cons, foldl_peerSettings g hg ps, hg, List.foldl_cons]

theorem recvCommon_localObserved (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).localObserved = c.localObserved := by recvCommon_proj
theorem recvCommon_localPending (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).localPending = c.localPending := by recvCommon_proj
theorem recvCommon_applicationStreams (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).applicationStreams = c.applicationStreams := by recvCommon_proj
theorem recvCommon_pendingPingAcks (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).pendingPingAcks = c.pendingPingAcks := by recvCommon_proj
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


end Http2.Properties.Progress

end
