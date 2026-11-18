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

end Http2EngineLocal
