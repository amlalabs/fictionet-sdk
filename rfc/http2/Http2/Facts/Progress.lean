import Http2.Facts.Progress.Part1

section

set_option autoImplicit false

namespace Http2.Properties.Progress
open Http2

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

section ResetStream
open Http2.Properties.RunWitness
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

end
