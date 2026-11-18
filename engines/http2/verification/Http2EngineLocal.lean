import Http2EngineEdit
import Http2EngineStep

/-! # The local calls on one stream

`endStream`, `closed` and `tunnelConnected` (RFC 9113 sections 5.1 and 8.5):
the application reports that it took a stream's content, that it saw the
stream close, or that a CONNECT target answered. Each is a local submission:
the spec takes it exactly when its complete result fits the budgets
(`admitted`), under every option set alike, and the engine's `step` tests
the same budgets on its kept counts (`fits`). Both sides are proved
(`StepRefines`).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineFind Http2EngineFail
  Http2EngineSweep Http2EngineSteps Http2EngineFits Http2EngineEdit Http2EngineStep
open Http2Spec Http2Spec.Interface

namespace Http2EngineLocal

variable {B : Type}

/-! ## One shape for local submissions -/

/-- A local submission whose readiness and result do not depend on the
options, and whose engine step takes it exactly when it is ready and its
result fits, refines both ways. -/
theorem of_local (bytes : B → List UInt8) (i : fictionet_engine_http2.Input)
    (hl : (input i).localSubmission = true) (hp : (input i).peerDriven = false)
    (h : ∀ (x : Conn B) a, Represents bytes x a → Memory.Bounded a →
      ∃ (ready : Bool) (a' : Interface.State) (x' : Conn B),
        (input i).supported a = true ∧
        (∀ o, localReady o a (input i) = ready) ∧ (∀ o, attempted o a (input i) = a') ∧
        ((ready && fits a a') = true → Represents bytes x' a') ∧
        fictionet_engine_http2.Http2.step x i =
          (if (ready && fits a a') = true then
            (do let y ← fictionet_engine_http2.Http2.sweep x'; ok (true, y)) else ok (false, x))) :
    StepRefines bytes i := by
  intro x a hr hb
  obtain ⟨ready, a', x', hsup, hready, hatt, hrep, hstep⟩ := h x a hr hb
  have hadm : ∀ o, admitted o a (input i) = (ready && fits a a') := by
    intro o
    simp only [admitted, hsup, hl, hready o, proposed, hp, hatt o, Bool.not_true, Bool.false_or,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hc : (ready && fits a a')
  · refine ⟨false, x, by rw [hstep, hc]; rfl, (hadm _).trans hc, ?_,
      fun _ => ⟨rfl, fun o => (hadm o).trans hc⟩⟩
    simp only [advance, hadm, hc, Bool.false_eq_true, ↓reduceIte]
    exact hr
  · obtain ⟨y, hy, hry⟩ := represents_sweep bytes x' a' (hrep hc)
    refine ⟨true, y, by rw [hstep, hc]; simp [hy], (hadm _).trans hc, ?_, fun e => absurd e (by simp)⟩
    simp only [advance, hadm, hc, ↓reduceIte, proposed, hp, Bool.false_and, Bool.false_eq_true,
      hatt]
    exact hry

/-! ## Content through a change of records that keeps every failure -/

/-- `contentAfter` on an input that carries no content, with every stream's
failure unchanged: each failed stream's content is already empty, so the
content is unchanged. -/
theorem content_failed_same (bytes : B → List UInt8) (h : Represents bytes x a)
    (s : Interface.State) (hsc : s.content = a.content) (i : Interface.Input) (c' : Connection)
    (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n)
    (hl : ∀ k, (Lookup c' k).failed = (Lookup a.engine k).failed) :
    ContentIs x.streams x.arena (contentAfter s i c') ∧
      ∀ k, (contentAfter s i c') k = a.content k := by
  obtain ⟨⟨m, hm⟩, hcon⟩ := h.content
  have hplain : contentAfter s i c' =
      s.content.change (fun id bytes => if (Lookup c' id).failed then [] else bytes) := by
    cases i <;> first
      | exact absurd rfl (hi _ _)
      | exact absurd rfl (hd _ _)
      | rfl
  have hget : ∀ k, (contentAfter s i c') k = a.content k := by
    intro k
    rw [hplain, Records.get_change _ _ _ (by intro _; split <;> rfl), hsc, hl]
    split
    · rename_i hf; exact (h.failedEmpty k hf).symm
    · rfl
  refine ⟨⟨?_, fun k => by rw [hget]; exact hcon k⟩, hget⟩
  rw [hplain, hsc, hm]
  exact ⟨_, rfl⟩

theorem put_failed (c : Connection) (n : Nat) (v : Http2Spec.Stream)
    (hv : v.failed = (Lookup c n).failed) (k : Nat) :
    (Lookup (Put c n v) k).failed = (Lookup c k).failed := by
  rw [lookup_failed, lookup_failed]
  simp only [Put, Records.get_put]
  split
  · rename_i e; subst e; rw [hv, lookup_failed]
  · rfl

/-! ## `tunnelConnected` -/

/-- RFC 9113 section 8.5 (`Advance` on `tunnelConnected`): a server marks a
CONNECT stream ready when its target answered. -/
def tunnelNext (c : Connection) (n : Nat) : Connection :=
  if c.failure.isNone && c.role == .server && (Lookup c n).connectRequested && !c.transportClosed
  then Put c n { Lookup c n with connectReady := true } else c

theorem tunnel_advance (c : Connection) (n : Nat) :
    Advance {} c (.tunnelConnected n) = ({}, tunnelNext c n) := by
  unfold Advance tunnelNext
  by_cases hf : c.failure.isSome
  · have hn : c.failure.isNone = false := by cases e : c.failure <;> simp_all
    simp [hf, hn]
  · have hn : c.failure.isNone = true := by cases e : c.failure <;> simp_all
    simp only [hf, hn, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    split <;> simp_all

theorem tunnelNext_same (c : Connection) (n : Nat) :
    (tunnelNext c n).role = c.role ∧ (tunnelNext c n).localHigh = c.localHigh ∧
      (tunnelNext c n).remoteHigh = c.remoteHigh ∧ (tunnelNext c n).failure = c.failure ∧
      (tunnelNext c n).transportClosed = c.transportClosed ∧ (tunnelNext c n).block = c.block := by
  unfold tunnelNext; split <;> simp [Put]

/-- The spec's result of `tunnelConnected`, under every option set. -/
theorem tunnel_attempted (bytes : B → List UInt8) (h : Represents bytes x a) (o : Options)
    (n : Nat) :
    attempted o a (.tunnelConnected n) =
      { a with engine := tunnelNext a.engine n
               content := contentAfter { a with wire := [], events := [], processFields := [] }
                 (.tunnelConnected n) (tunnelNext a.engine n) } := by
  obtain ⟨_, _, _, hfl, htc, hbl⟩ := tunnelNext_same a.engine n
  apply state_ext <;>
    simp [attempted, baseAdvance, tunnel_advance, enqueue, hfl, htc, hbl, detectedCodes]
  case e1 => rw [← hfl, ← htc, ← hbl]
  case e3 => intro h1 h2; rw [h2] at h1; simp at h1
  case e6 => exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl


/-! ## Facts read the same on both sides -/

theorem role_server (bytes : B → List UInt8) (h : Represents bytes x a) :
    (a.engine.role == .server) = serverB x.role := by
  rw [h.role]; cases x.role <;> rfl

theorem failure_none (bytes : B → List UInt8) (h : Represents bytes x a) :
    a.engine.failure.isNone = x.failure.isNone := by
  rw [h.failure]; cases x.failure <;> rfl

/-- `current` reads no stored record, only the table's count. -/
theorem current_streams (x : Conn B) (t : Table) (hc : t.count = x.streams.count) :
    fictionet_engine_http2.Http2.current { x with streams := t } =
      fictionet_engine_http2.Http2.current x := by
  simp [fictionet_engine_http2.Http2.current, fictionet_engine_http2.Http2.output_work,
    fictionet_engine_http2.Http2.receive_reservation, fictionet_engine_http2.streams.Streams.impl.count, hc]

/-- A state related to the engine after a change of stored records alone,
which keeps the count, measures as the engine before it. -/
theorem measures_streams (bytes : B → List UInt8) (x : Conn B) (t : Table)
    (hc : t.count = x.streams.count) (a' : Interface.State)
    (h' : Represents bytes { x with streams := t } a') (c : fictionet_engine_http2.Candidate)
    (hcur : fictionet_engine_http2.Http2.current x = ok c) : Measures a' c := by
  obtain ⟨c', hc', hm, -⟩ := current_spec bytes _ a' h'
  rw [current_streams x t hc, hcur] at hc'
  rw [Result.ok_injective hc']
  exact hm

/-! ## `tunnelConnected`, the engine side -/

/-- `Http2::mark_connected` is the spec's `tunnelNext`; it changes only the
stored records and keeps their count. -/
theorem mark_connected_spec (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32) :
    ∃ t, fictionet_engine_http2.Http2.mark_connected x id = ok { x with streams := t } ∧
      t.count = x.streams.count ∧
      Represents bytes { x with streams := t } { a with engine := tunnelNext a.engine id.val } := by
  obtain ⟨p, hp, hfound⟩ := find_spec x.streams h.slots id
  cases p with
  | Before pos =>
    have hnone := before_none x.streams h.slots id.val pos hfound
    have hget : a.engine.streams id.val = {} := by rw [h.records.2, hnone]; rfl
    have hc : tunnelNext a.engine id.val = a.engine := by
      have hreq : (Lookup a.engine id.val).connectRequested = false := by
        unfold Lookup; simp only [hget]; split <;> split <;> rfl
      unfold tunnelNext; simp [hreq]
    refine ⟨x.streams, by simp [fictionet_engine_http2.Http2.mark_connected, hp], rfl, ?_⟩
    rw [hc]; exact h
  | At pos =>
    obtain ⟨s, r, t1, r1, back, t3, hslot, hrec, hlook, hedit, hrm, hfin, hcount, hput⟩ :=
      edit_put bytes h pos id.val hfound (fun r => { r with connect_ready := true })
        (fun st => { st with connectReady := true }) (fun _ => rfl) (fun _ => rfl)
        (by intro r e; have := congrArg Http2Spec.Stream.connectReady e; simp [stream] at this)
    have hcr : (Lookup a.engine id.val).connectRequested = r.connect_requested := by
      rw [hlook]; unfold lookupR; split <;> rfl
    have hcond : (a.engine.failure.isNone && a.engine.role == .server &&
        (Lookup a.engine id.val).connectRequested && !a.engine.transportClosed) =
        (x.failure.isNone && serverB x.role && r.connect_requested && !x.transport_closed) := by
      rw [failure_none bytes h, role_server bytes h, hcr, h.transportClosed]
    by_cases due : (x.failure.isNone && serverB x.role && r.connect_requested &&
        !x.transport_closed) = true
    · have hn : tunnelNext a.engine id.val =
          Put a.engine id.val { Lookup a.engine id.val with connectReady := true } := by
        unfold tunnelNext; rw [hcond, due]; rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at due
      obtain ⟨⟨⟨hf, hsv⟩, hreq⟩, htc⟩ := due
      refine ⟨t3, ?_, hcount, by rw [hn]; exact hput⟩
      simp [fictionet_engine_http2.Http2.mark_connected, hp, hslot, hrec, server_spec, hf, hsv, hreq,
        htc, hedit, hrm, hfin]
    · have hn : tunnelNext a.engine id.val = a.engine := by
        unfold tunnelNext; rw [hcond, Bool.eq_false_iff.mpr due]; rfl
      refine ⟨x.streams, ?_, rfl, by rw [hn]; exact h⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at due
      simp only [fictionet_engine_http2.Http2.mark_connected, hp, hslot, hrec, server_spec, bind_ok]
      split
      · rename_i hif
        exfalso
        cases hx : x.failure <;> simp_all [core.option.Option.is_none]
      · rfl


/-! ## `tunnelConnected`, both sides -/

theorem tunnel_failed (c : Connection) (n k : Nat) :
    (Lookup (tunnelNext c n) k).failed = (Lookup c k).failed := by
  unfold tunnelNext
  split
  · exact put_failed c n { Lookup c n with connectReady := true } rfl k
  · rfl

/-- RFC 9113 section 8.5, `tunnelConnected`, both sides: taken exactly when
its result fits the budgets, which is when the state before it does. -/
theorem tunnel_steps (bytes : B → List UInt8) (id : U32) :
    StepRefines bytes (.TunnelConnected id) := by
  apply of_local bytes _ rfl rfl
  intro x a h _
  obtain ⟨c, hcur, -, -⟩ := current_spec bytes x a h
  obtain ⟨t, hmark, hcount, hrep⟩ := mark_connected_spec bytes h id
  let s0 : Interface.State := { a with wire := [], events := [], processFields := [] }
  let a' : Interface.State := { a with engine := tunnelNext a.engine id.val, content := contentAfter s0 (.tunnelConnected id.val) (tunnelNext a.engine id.val) }
  obtain ⟨hcont, hget⟩ := content_failed_same bytes hrep s0 rfl (.tunnelConnected id.val)
    (tunnelNext a.engine id.val) (by intro f d e; cases e) (by intro _ _ e; cases e)
    (fun _ => rfl)
  have hrep' : Represents bytes { x with streams := t } a' :=
    { hrep with
      content := hcont
      failedEmpty := fun k hk => (hget k).trans (hrep.failedEmpty k hk) }
  have hmeas : Measures a' c := measures_streams bytes x t hcount a' hrep' c hcur
  have hfits := fits_spec bytes x a a' h c hmeas
  refine ⟨true, a', { x with streams := t }, by simp [input], fun o => by simp [input, localReady],
    fun o => tunnel_attempted bytes h o id.val, fun _ => hrep', ?_⟩
  simp only [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.tunnel_connected, hcur,
    hfits, bind_ok, Bool.true_and]
  cases fits a a' <;> simp [hmark]

#print axioms tunnel_steps


/-! ## A notice that carries nothing -/

/-- Reporting a notice that carries no octets, fields or identifiers, with
room for one more descriptor: the relation holds with the notice queued. -/
theorem represents_notify (bytes : B → List UInt8) (h : Represents bytes x a)
    (e : fictionet_engine_http2.Event) (hp : ∀ fs, carried fs e = (0, 0, 0))
    (hz : noticeBytes (noticeOf [] [] [] e) = 0) (room : outputWork a < x.limits.output.val) :
    ∃ r, fictionet_engine_http2.Http2.notify x e = ok { x with events := r } ∧
      Represents bytes { x with events := r }
        { a with events := a.events ++ [noticeOf [] [] [] e] } := by
  obtain ⟨es, os, fs, is, hes, hos, hfs, his, hae, hca⟩ := h.events
  have hlen : es.length < x.events.slots.val.length := by
    rw [h.eventRoom]
    unfold queueCapacity
    have : es.length ≤ outputWork a := by
      rw [outputWork, hae, noticesOf_length]; omega
    omega
  obtain ⟨r, hr, hrh, hrl⟩ := notify_spec x e es hes hlen
  have hplain : Plain [e] := by
    intro y hy fs
    simp only [List.mem_singleton] at hy
    subst hy
    exact hp fs
  refine ⟨r, hr, { h with
    events := ⟨es ++ [e], os, fs, is, hrh, hos, hfs, his, ?_, ?_⟩
    eventRoom := by rw [hrl]; exact h.eventRoom
    queuedBytes := ?_ }⟩
  · rw [noticesOf_append [e] es os fs is hca, hae, noticesOf_plain [e] hplain]
    rfl
  · rw [carriedAll_append [e] hplain]; exact hca
  · rw [h.queuedBytes]; simp [queuedBytes, hz]

/-- One more notice that carries nothing is one more descriptor and no more
octets. -/
theorem measures_notice (t : Interface.State) (c : fictionet_engine_http2.Candidate)
    (m : Measures t c) (nt : Notice) (hz : noticeBytes nt = 0) (i : Usize)
    (hi : i.val = c.work.val + 1) :
    Measures { t with events := t.events ++ [nt] } { c with work := i } :=
  ⟨by simp [outputWork, hi, ← m.work]; omega, m.stored, m.frames, m.octets,
    by simp [queuedBytes, hz, ← m.queued], m.reservation⟩

/-- `Http2::fits_notice` is the spec's `fits` of a result with one more
descriptor than the state measured by `current`. -/
theorem fits_notice_spec (bytes : B → List UInt8) (h : Represents bytes x a)
    (c : fictionet_engine_http2.Candidate) (hcur : fictionet_engine_http2.Http2.current x = ok c)
    (hw : c.work.val ≤ 3 * queueCapacity x) (t : Interface.State)
    (m : ∀ i : Usize, i.val = c.work.val + 1 → Measures t { c with work := i }) :
    fictionet_engine_http2.Http2.fits_notice x = ok (Interface.fits a t) := by
  have room := h.limitsRoom
  have hmax := usize_max_ge
  unfold queueCapacity at hw
  obtain ⟨i, hi, hiv⟩ := usize_add c.work 1#usize (by simp; omega)
  unfold fictionet_engine_http2.Http2.fits_notice
  simp only [hcur, bind_ok, hi]
  exact fits_spec bytes x a t h _ (m i (by simpa using hiv))

/-! ## `endStream` -/

/-- RFC 9113 sections 5.1 and 8.1 (`Advance` on `endStream`): the stream's
end is due once its content is all delivered. -/
def endDue (c : Connection) (n : Nat) : Bool :=
  c.failure.isNone && !(Lookup c n).failed && !(Lookup c n).endDelivered &&
    (Lookup c n).recvPhase == .ended && (Lookup c n).delivered == (Lookup c n).received

def endEvent (c : Connection) (n : Nat) : Event :=
  if c.role == .server && (Lookup c n).tunnel then .tunnelFin n else .endStream n

theorem end_advance (c : Connection) (n : Nat) :
    Advance {} c (.endStream n) =
      if endDue c n then
        ({ events := [endEvent c n] }, Put c n { Lookup c n with endDelivered := true })
      else ({}, c) := by
  unfold Advance endDue endEvent
  by_cases hf : c.failure.isSome
  · have hn : c.failure.isNone = false := by cases e : c.failure <;> simp_all
    simp [hf, hn]
  · have hn : c.failure.isNone = true := by cases e : c.failure <;> simp_all
    simp only [hf, hn, Bool.false_eq_true, ↓reduceIte, Bool.true_and]

/-- The spec's result of `endStream`, under every option set. -/
theorem end_attempted (bytes : B → List UInt8) (h : Represents bytes x a) (o : Options)
    (n : Nat) :
    attempted o a (.endStream n) =
      if endDue a.engine n then
        { a with
          engine := Put a.engine n { Lookup a.engine n with endDelivered := true },
          events := a.events ++ [⟨endEvent a.engine n, none, []⟩],
          content := (contentAfter { a with wire := [], events := [], processFields := [] }
            (.endStream n) (Put a.engine n { Lookup a.engine n with endDelivered := true })) }
      else
        { a with content := (contentAfter { a with wire := [], events := [], processFields := [] }
            (.endStream n) a.engine) } := by
  by_cases hd : endDue a.engine n
  · have hev : endEvent a.engine n = .tunnelFin n ∨ endEvent a.engine n = .endStream n := by
      unfold endEvent; split <;> simp
    simp only [hd, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, end_advance, hd, enqueue, Put, detectedCodes]
    case e3 => intro h1 h2; rw [h2] at h1; simp at h1
    case e4 => rcases hev with e | e <;> rw [e] <;> rfl
    case e6 => exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, end_advance, hd, enqueue, detectedCodes]
    case e3 => intro h1 h2; rw [h2] at h1; simp at h1
    case e6 => exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl


/-! ## Room for one more notice -/

theorem work_room (bytes : B → List UInt8) (h : Represents bytes x a) (t : Interface.State)
    (nt : Notice) (hev : t.events = a.events ++ [nt]) (hwire : t.wire = a.wire)
    (hpf : t.processFields = a.processFields) (hfit : fits a t = true) :
    outputWork a < x.limits.output.val := by
  have hd := fits_descriptors a t hfit
  simp only [descriptorsFit, Bool.and_eq_true, decide_eq_true_eq] at hd
  have hw := hd.1.1.1
  rw [h.outputLimit] at hw
  simp only [outputWork, hev, hwire, hpf, List.length_append, List.length_singleton] at hw
  simp only [outputWork]
  omega

/-- A result that only changes stored records (keeping their count) and its
content cleanup, with `contentAfter` of a step that keeps every failure. -/
theorem represents_content (bytes : B → List UInt8) (x : Conn B) (b : Interface.State)
    (h : Represents bytes x b) (s : Interface.State) (hsc : s.content = b.content)
    (i : Interface.Input) (hi : ∀ f d, i ≠ .receive f d) (hd : ∀ id n, i ≠ .deliver id n) :
    Represents bytes x { b with content := contentAfter s i b.engine } := by
  obtain ⟨hcont, hget⟩ := content_failed_same bytes h s hsc i b.engine hi hd (fun _ => rfl)
  exact { h with content := hcont, failedEmpty := fun k hk => (hget k).trans (h.failedEmpty k hk) }

/-! ## `endStream`, both sides -/

theorem stream_recv (r : RecordOf) : (stream r).recvPhase = phase r.recv_phase := rfl

theorem lookupR_fields (high id : Nat) (r : RecordOf) :
    (lookupR high id r).failed = r.failed ∧ (lookupR high id r).end_delivered = r.end_delivered ∧
      (lookupR high id r).recv_phase = r.recv_phase ∧ (lookupR high id r).delivered = r.delivered ∧
      (lookupR high id r).received = r.received ∧ (lookupR high id r).tunnel = r.tunnel ∧
      (lookupR high id r).closed_delivered = r.closed_delivered := by
  unfold lookupR; split <;> simp

/-- RFC 9113 sections 5.1 and 8.1, `endStream`, both sides: taken exactly
when its result (the end notice, when it is due) fits the budgets. -/
theorem end_steps (bytes : B → List UInt8) (id : U32) : StepRefines bytes (.EndStream id) := by
  apply of_local bytes _ rfl rfl
  intro x a h _
  obtain ⟨c, hcur, -, hw⟩ := current_spec bytes x a h
  let s0 : Interface.State := { a with wire := [], events := [], processFields := [] }
  have hrepq := represents_content bytes x a h s0 rfl (.endStream id.val)
    (by intro f d e; cases e) (by intro _ _ e; cases e)
  have hmq : Measures { a with content := contentAfter s0 (.endStream id.val) a.engine } c := by
    obtain ⟨c', hc', hm, -⟩ := current_spec bytes x _ hrepq
    rw [hcur] at hc'
    rw [Result.ok_injective hc']
    exact hm
  have hfq := fits_spec bytes x a _ h c hmq
  obtain ⟨p, hp, hfound⟩ := find_spec x.streams h.slots id
  cases p with
  | Before pos =>
    have hnone := before_none x.streams h.slots id.val pos hfound
    have hget : a.engine.streams id.val = {} := by rw [h.records.2, hnone]; rfl
    have hnd : endDue a.engine id.val = false := by
      have : (Lookup a.engine id.val).recvPhase = .initial := by
        unfold Lookup; simp only [hget]; split <;> split <;> rfl
      simp [endDue, this]
    refine ⟨true, _, x, by simp [input], fun o => by simp [input, localReady],
      fun o => by rw [input, end_attempted bytes h o, hnd]; rfl, fun _ => hrepq, ?_⟩
    simp only [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.end_stream, hp,
      hcur, hfq, bind_ok, Bool.true_and]
    cases fits a { a with content := contentAfter s0 (.endStream id.val) a.engine } <;> simp
  | At pos =>
    obtain ⟨s, r, t1, r1, back, t3, hslot, hrec, hlook, hedit, hrm, hfin, hcount, hput⟩ :=
      edit_put bytes h pos id.val hfound (fun r => { r with end_delivered := true })
        (fun st => { st with endDelivered := true }) (fun _ => rfl) (fun _ => rfl)
        (by intro r e; have := congrArg Http2Spec.Stream.endDelivered e; simp [stream] at this)
    obtain ⟨lf, le, lr, ld, lrc, lt, -⟩ := lookupR_fields (highOf x id.val) id.val r
    have hdue : endDue a.engine id.val = (x.failure.isNone && !r.failed && !r.end_delivered &&
        phase r.recv_phase == .ended && decide (r.delivered.val = r.received.val)) := by
      unfold endDue
      rw [failure_none bytes h, hlook]
      simp only [stream, lf, le, lr, ld, lrc]
      rfl
    by_cases due : endDue a.engine id.val = true
    · have hd := due
      rw [hdue] at hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hd
      obtain ⟨⟨⟨⟨hf, hfl⟩, hed⟩, hph⟩, hdr⟩ := hd
      have hph' : r.recv_phase = .Ended := by
        cases e : r.recv_phase <;> simp_all [phase]
      have hdr' : r.delivered = r.received := UScalar.eq_of_val_eq hdr
      let nt : Notice := ⟨endEvent a.engine id.val, none, []⟩
      let a' : Interface.State := { a with engine := Put a.engine id.val { Lookup a.engine id.val with endDelivered := true }, events := a.events ++ [nt], content := contentAfter s0 (.endStream id.val) (Put a.engine id.val { Lookup a.engine id.val with endDelivered := true }) }
      have hatt : ∀ o, attempted o a (input (.EndStream id)) = a' := fun o => by
        rw [input, end_attempted bytes h o]
        simp only [due, ↓reduceIte]
        rfl
      have hrepP := represents_content bytes _ _ hput s0 rfl (.endStream id.val)
        (by intro f d e; cases e) (by intro _ _ e; cases e)
      have hmP := measures_streams bytes x t3 hcount _ hrepP c hcur
      have hz : noticeBytes nt = 0 := by
        simp only [nt, endEvent]; split <;> rfl
      have hfn : fictionet_engine_http2.Http2.fits_notice x = ok (fits a a') :=
        fits_notice_spec bytes h c hcur hw a' (fun i hi => measures_notice _ c hmP nt hz i hi)
      let e : fictionet_engine_http2.Event :=
        if (serverB x.role && r.tunnel) = true then .TunnelFin id else .EndStream id
      have hne : noticeOf [] [] [] e = nt := by
        have ht : (Lookup a.engine id.val).tunnel = r.tunnel := by rw [hlook]; simp only [stream, lt]
        simp only [e, nt, endEvent, role_server bytes h, ht]
        split <;> rfl
      have he : ∀ fs, carried fs e = (0, 0, 0) := by
        intro fs; simp only [e]; split <;> rfl
      have hnd : ∀ r : RecordOf, stream { r with end_delivered := true } ≠ {} := by
        intro r q; have := congrArg Http2Spec.Stream.endDelivered q; simp [stream] at this
      have hended : fictionet_engine_http2.streams.Phase.ended r.recv_phase = ok true := by
        rw [hph']; rfl
      cases hfit : fits a a'
      · refine ⟨true, a', x, by simp [input], fun o => by simp [input, localReady], hatt,
          fun hc => by simp [hfit] at hc, ?_⟩
        simp [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.end_stream, hp, hslot,
          hrec, hended, core.option.Option.is_none, hf, hfl, hed, hdr', hfn, hfit]
      · obtain ⟨xr, hnotify, hrep1⟩ := represents_notify bytes h e he (by rw [hne]; exact hz)
          (work_room bytes h a' nt rfl rfl rfl hfit)
        rw [hne] at hrep1
        obtain ⟨s', r', t1', r1', back', t3', -, -, -, hedit', hrm', hfin', -, hput'⟩ :=
          edit_put bytes hrep1 pos id.val hfound (fun r => { r with end_delivered := true })
            (fun st => { st with endDelivered := true }) (fun _ => rfl) (fun _ => rfl) hnd
        have hrep2 := represents_content bytes _ _ hput' s0 rfl (.endStream id.val)
          (by intro f d e; cases e) (by intro _ _ e; cases e)
        refine ⟨true, a', { { x with events := xr } with streams := t3' }, by simp [input],
          fun o => by simp [input, localReady], hatt, fun _ => hrep2, ?_⟩
        simp [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.end_stream, hp, hslot,
          hrec, hended, core.option.Option.is_none, hf, hfl, hed, hdr', hfn, hfit, server_spec]
        have hev2 : (if serverB x.role = true ∧ r.tunnel = true then ok (fictionet_engine_http2.Event.TunnelFin id) else ok (fictionet_engine_http2.Event.EndStream id) : Result fictionet_engine_http2.Event) = ok e := by
          simp only [e]; split <;> simp_all
        simp only [hev2, bind_ok, hnotify, hedit']
        simp [hrm', hfin']
    · have hnd' : endDue a.engine id.val = false := by simpa using due
      refine ⟨true, _, x, by simp [input], fun o => by simp [input, localReady],
        fun o => by rw [input, end_attempted bytes h o, hnd']; rfl, fun _ => hrepq, ?_⟩
      rw [hdue] at hnd'
      have hcond : (core.option.Option.is_none x.failure && !r.failed && !r.end_delivered &&
          (phase r.recv_phase == .ended) && decide (r.delivered = r.received)) = false := by
        rw [dec_u64]; exact hnd'
      have hended : fictionet_engine_http2.streams.Phase.ended r.recv_phase =
          ok (phase r.recv_phase == .ended) := by
        cases r.recv_phase <;> rfl
      simp only [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.end_stream, hp,
        hslot, hrec, hended, bind_ok]
      split
      · rename_i hc
        simp_all
      · simp only [hcur, hfq, bind_ok, Bool.true_and]
        cases fits a { a with content := contentAfter s0 (.endStream id.val) a.engine } <;> simp

#print axioms end_steps


/-! ## `closed` -/

/-- RFC 9113 section 5.1 (`Advance` on `closed`): the close notice is due
once the stream is closed and its end was delivered. -/
def closedDue (c : Connection) (n : Nat) : Bool :=
  c.failure.isNone && !(Lookup c n).failed && !(Lookup c n).closedDelivered &&
    (Lookup c n).state == .closed && (Lookup c n).endDelivered

theorem closed_advance (c : Connection) (n : Nat) :
    Advance {} c (.closed n) =
      if closedDue c n then
        ({ events := [.closed n] }, Put c n { Lookup c n with closedDelivered := true })
      else ({}, c) := by
  unfold Advance closedDue
  by_cases hf : c.failure.isSome
  · have hn : c.failure.isNone = false := by cases e : c.failure <;> simp_all
    simp [hf, hn]
  · have hn : c.failure.isNone = true := by cases e : c.failure <;> simp_all
    simp only [hf, hn, Bool.false_eq_true, ↓reduceIte, Bool.true_and]

/-- The spec's result of `closed`, under every option set. -/
theorem closed_attempted (bytes : B → List UInt8) (h : Represents bytes x a) (o : Options)
    (n : Nat) :
    attempted o a (.closed n) =
      if closedDue a.engine n then
        { a with
          engine := Put a.engine n { Lookup a.engine n with closedDelivered := true },
          events := a.events ++ [⟨.closed n, none, []⟩],
          content := (contentAfter { a with wire := [], events := [], processFields := [] }
            (.closed n) (Put a.engine n { Lookup a.engine n with closedDelivered := true })) }
      else
        { a with content := (contentAfter { a with wire := [], events := [], processFields := [] }
            (.closed n) a.engine) } := by
  by_cases hd : closedDue a.engine n
  · simp only [hd, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, closed_advance, hd, enqueue, Put, detectedCodes]
    case e3 => intro h1 h2; rw [h2] at h1; simp at h1
    case e4 => rfl
    case e6 => exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    apply state_ext <;>
      simp [attempted, baseAdvance, closed_advance, hd, enqueue, detectedCodes]
    case e3 => intro h1 h2; rw [h2] at h1; simp at h1
    case e6 => exact fragments_same bytes h a.engine rfl rfl rfl _ _ Iff.rfl Iff.rfl


/-! ## `closed`, both sides -/

def onlyClosedS : fictionet_engine_http2.streams.State → Bool
  | .Closed => true
  | _ => false

theorem same_as_closed_spec (s : fictionet_engine_http2.streams.State) :
    fictionet_engine_http2.streams.State.same_as_closed s = ok (onlyClosedS s) := by
  cases s <;> rfl

/-- `Lookup` reads a record as closed when it is closed or a skipped idle
identifier (RFC 9113 section 5.1.1). -/
theorem lookupR_closed (high id : Nat) (r : RecordOf) :
    (state (lookupR high id r).state == .closed) =
      (onlyClosedS r.state || (idleS r.state && decide (id ≤ high))) := by
  unfold lookupR
  by_cases hc : idleS r.state = true ∧ id ≤ high
  · simp only [hc, and_self, ↓reduceIte, state]
    cases hs : r.state <;> simp_all [onlyClosedS, idleS]
  · simp only [hc, ↓reduceIte]
    cases hs : r.state <;> simp_all [onlyClosedS, idleS, state]
    all_goals (rw [show (State.idle == State.closed) = false from rfl]; simp; omega)

/-- RFC 9113 section 5.1, `closed`, both sides: taken exactly when its
result (the close notice, when it is due) fits the budgets. -/
theorem closed_steps (bytes : B → List UInt8) (id : U32) : StepRefines bytes (.Closed id) := by
  apply of_local bytes _ rfl rfl
  intro x a h _
  obtain ⟨c, hcur, -, hw⟩ := current_spec bytes x a h
  let s0 : Interface.State := { a with wire := [], events := [], processFields := [] }
  have hrepq := represents_content bytes x a h s0 rfl (.closed id.val)
    (by intro f d e; cases e) (by intro _ _ e; cases e)
  have hmq : Measures { a with content := contentAfter s0 (.closed id.val) a.engine } c := by
    obtain ⟨c', hc', hm, -⟩ := current_spec bytes x _ hrepq
    rw [hcur] at hc'
    rw [Result.ok_injective hc']
    exact hm
  have hfq := fits_spec bytes x a _ h c hmq
  obtain ⟨p, hp, hfound⟩ := find_spec x.streams h.slots id
  cases p with
  | Before pos =>
    have hnone := before_none x.streams h.slots id.val pos hfound
    have hget : a.engine.streams id.val = {} := by rw [h.records.2, hnone]; rfl
    have hnd : closedDue a.engine id.val = false := by
      have : (Lookup a.engine id.val).endDelivered = false := by
        unfold Lookup; simp only [hget]; split <;> split <;> rfl
      simp [closedDue, this]
    refine ⟨true, _, x, by simp [input], fun o => by simp [input, localReady],
      fun o => by rw [input, closed_attempted bytes h o, hnd]; rfl, fun _ => hrepq, ?_⟩
    simp only [fictionet_engine_http2.Http2.step, fictionet_engine_http2.Http2.closed, hp,
      hcur, hfq, bind_ok, Bool.true_and]
    cases fits a { a with content := contentAfter s0 (.closed id.val) a.engine } <;> simp
  | At pos =>
    have hnd : ∀ r : RecordOf, stream { r with closed_delivered := true } ≠ {} := by
      intro r q; have := congrArg Http2Spec.Stream.closedDelivered q; simp [stream] at this
    obtain ⟨s, r, t1, r1, back, t3, hslot, hrec, hlook, hedit, hrm, hfin, hcount, hput⟩ :=
      edit_put bytes h pos id.val hfound (fun r => { r with closed_delivered := true })
        (fun st => { st with closedDelivered := true }) (fun _ => rfl) (fun _ => rfl) hnd
    obtain ⟨lf, le, -, -, -, -, lcd⟩ := lookupR_fields (highOf x id.val) id.val r
    obtain ⟨hi, hhi, hhiv⟩ := high_spec bytes h id
    have hdue : closedDue a.engine id.val = (x.failure.isNone && !r.failed && !r.closed_delivered &&
        (onlyClosedS r.state || (idleS r.state && decide (id.val ≤ highOf x id.val))) &&
        r.end_delivered) := by
      unfold closedDue
      rw [failure_none bytes h, hlook]
      have hst : ((stream (lookupR (highOf x id.val) id.val r)).state == .closed) =
          (onlyClosedS r.state || (idleS r.state && decide (id.val ≤ highOf x id.val))) :=
        lookupR_closed _ _ r
      rw [hst]
      simp only [stream, lf, le, lcd]
    have hrust : (core.option.Option.is_none x.failure && !r.failed && !r.closed_delivered &&
        (onlyClosedS r.state || (idleS r.state && decide (id ≤ hi))) && r.end_delivered) =
        closedDue a.engine id.val := by
      rw [hdue, ← hhiv]
      simp only [core.option.Option.is_none, UScalar.le_equiv]
    have hsteps : ∀ y, fictionet_engine_http2.Http2.closed x id = y ↔
        (if closedDue a.engine id.val = true then
          (do let b3 ← fictionet_engine_http2.Http2.fits_notice x
              if b3 = true then
                (do let self1 ← fictionet_engine_http2.Http2.notify x (.Closed id)
                    let (slot, self2) ← fictionet_engine_http2.Http2.edit self1 pos
                    let (s, back) ← fictionet_engine_http2.streams.Streams.record_mut self2.streams slot
                    let s2 ← fictionet_engine_http2.streams.Streams.finish
                      (back { s with closed_delivered := true }) pos slot
                    ok (true, { self2 with streams := s2 }))
              else ok (false, x))
        else
          (do let c ← fictionet_engine_http2.Http2.current x
              let b3 ← fictionet_engine_http2.Http2.fits x c
              ok (b3, x))) = y := by
      intro y
      rw [← hrust]
      simp only [fictionet_engine_http2.Http2.closed, hp, hhi, hslot, hrec, same_as_closed_spec,
        idle_spec, bind_ok]
      rfl
    by_cases due : closedDue a.engine id.val = true
    · let nt : Notice := ⟨.closed id.val, none, []⟩
      let a' : Interface.State := { a with engine := Put a.engine id.val { Lookup a.engine id.val with closedDelivered := true }, events := a.events ++ [nt], content := contentAfter s0 (.closed id.val) (Put a.engine id.val { Lookup a.engine id.val with closedDelivered := true }) }
      have hatt : ∀ o, attempted o a (input (.Closed id)) = a' := fun o => by
        rw [input, closed_attempted bytes h o]
        simp only [due, ↓reduceIte]
        rfl
      have hrepP := represents_content bytes _ _ hput s0 rfl (.closed id.val)
        (by intro f d e; cases e) (by intro _ _ e; cases e)
      have hmP := measures_streams bytes x t3 hcount _ hrepP c hcur
      have hz : noticeBytes nt = 0 := rfl
      have hfn : fictionet_engine_http2.Http2.fits_notice x = ok (fits a a') :=
        fits_notice_spec bytes h c hcur hw a' (fun i hi => measures_notice _ c hmP nt hz i hi)
      have hclosed := (hsteps (fictionet_engine_http2.Http2.closed x id)).mp rfl
      simp only [due, ↓reduceIte, hfn, bind_ok] at hclosed
      cases hfit : fits a a'
      · refine ⟨true, a', x, by simp [input], fun o => by simp [input, localReady], hatt,
          fun hc => by simp [hfit] at hc, ?_⟩
        simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hclosed
        simp [fictionet_engine_http2.Http2.step, ← hclosed, hfit]
      · obtain ⟨xr, hnotify, hrep1⟩ := represents_notify bytes h (.Closed id) (fun _ => rfl) hz
          (work_room bytes h a' nt rfl rfl rfl hfit)
        obtain ⟨s', r', t1', r1', back', t3', -, -, -, hedit', hrm', hfin', -, hput'⟩ :=
          edit_put bytes hrep1 pos id.val hfound (fun r => { r with closed_delivered := true })
            (fun st => { st with closedDelivered := true }) (fun _ => rfl) (fun _ => rfl) hnd
        have hrep2 := represents_content bytes _ _ hput' s0 rfl (.closed id.val)
          (by intro f d e; cases e) (by intro _ _ e; cases e)
        refine ⟨true, a', { { x with events := xr } with streams := t3' }, by simp [input],
          fun o => by simp [input, localReady], hatt, fun _ => hrep2, ?_⟩
        simp only [hnotify, hedit', bind_ok] at hclosed
        simp [hrm', hfin'] at hclosed
        simp [fictionet_engine_http2.Http2.step, ← hclosed, hfit]
    · have hnd' : closedDue a.engine id.val = false := by simpa using due
      refine ⟨true, _, x, by simp [input], fun o => by simp [input, localReady],
        fun o => by rw [input, closed_attempted bytes h o, hnd']; rfl, fun _ => hrepq, ?_⟩
      have hclosed := (hsteps (fictionet_engine_http2.Http2.closed x id)).mp rfl
      simp only [hnd', Bool.false_eq_true, hcur, hfq, bind_ok] at hclosed
      simp only [fictionet_engine_http2.Http2.step, ← hclosed, Bool.true_and]
      cases fits a { a with content := contentAfter s0 (.closed id.val) a.engine } <;> simp

#print axioms closed_steps


/-! ## Every input proved so far -/

/-- Every input the Rust engine takes except `Ping`, both sides, with no
hypothesis on the input. `Ping` is the one Rust input still without a
two-sided theorem. -/
theorem step_refines_but_ping (bytes : B → List UInt8) (i : fictionet_engine_http2.Input)
    (hi : ∀ d, i ≠ .Ping d) : StepRefines bytes i := by
  cases i with
  | Tick ms => exact tick_steps bytes ms
  | RttEstimate ms => exact rtt_steps bytes ms
  | SettingsTimeout => exact settings_timeout_steps bytes
  | DrainWire => exact drain_wire_steps bytes
  | DrainEvent => exact drain_event_steps bytes
  | DrainFields => exact drain_fields_steps bytes
  | DecoderError e => exact decoder_error_steps bytes e
  | CompressionFailure => exact compression_failure_steps bytes
  | Ping d => exact absurd rfl (hi d)
  | EndStream id => exact end_steps bytes id
  | Closed id => exact closed_steps bytes id
  | TunnelConnected id => exact tunnel_steps bytes id

#print axioms step_refines_but_ping

end Http2EngineLocal
