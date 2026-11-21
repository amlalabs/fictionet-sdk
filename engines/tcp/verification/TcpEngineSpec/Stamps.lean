import TcpEngineSpec.SendRun
import TcpEngineSpec.Window

/-!
# The timestamp history in every reachable state (spec issue E10)

RFC 7323 section 4 and RFC 6298 section 3. The spec keeps the timestamps it
sent in `Tcb.tsHistory`, one record per retransmission-queue entry end
(`finishEffects`, `entryEnd`). Check 5 proved the keys distinct, at most
`S + 2` of them and at most SND.NXT (`Side.tsNodup`, `tsLen`, `tsUpper`).
This file proves the two facts the engine relation needs (`Rel.stale`
and `SentView.stamps` in `TcpEngineRefines/Rel.lean`), in every state of
every run with decoded arrivals (`run_stamps`):

- `stale`: a record at or below SND.UNA exists only while SND.UNA = SND.NXT;
- `keyed`: every record above SND.UNA is the end of a queue entry.

A record at or below SND.UNA arises in one place: SYN-SENT takes the ACK
of its SYN and keeps the SYN's record (`receiveSegment`), with SND.UNA =
SND.NXT. It goes at the next transmission that finds its queue entry
(`finishEffects`). Between the two, nothing can send from an arrival: with
SND.UNA = SND.NXT no ACK is a duplicate and no ACK advances, and fast
recovery is off (`startSyn` turns it off and nothing in SYN-SENT turns it
on). The sends that do happen (`dispatch`, `sendFin`, the zero-window probe)
reach `finishEffects` in the same step, and their segment finds its entry
because the send window is below `2^30` (RFC 7323 section 2.3), so the
segment's sequence number lifts back to its position.

The invariant, `Stamped`, reads seven fields (`kv`). Either every record is
above SND.UNA (`High`) or SND.UNA = SND.NXT with fast recovery off
(`Quiet`); every record above SND.UNA is an entry end (`Keyed`); SYN-SENT
has fast recovery off (`calm`); and the send window is below `2^30`.
-/

namespace TcpSpec.Stamps

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.SendReach

/-! ## The invariant -/

/-- The fields of a TCB the invariant reads. -/
structure KV where
  ts : List (UInt32 × Tick × Int)
  una : Int
  nxt : Int
  out : List Sent
  sent : Bool
  fr : Bool
  wnd : Nat

def kv (t : Tcb) : KV :=
  ⟨t.tsHistory, t.sndUna, t.sndNext, t.outstanding, decide (t.state = .synSent),
    t.congestion.fastRecovery, t.sndWindow⟩

/-- `x` is the end of an entry of `l`. -/
def Ends (l : List Sent) (x : Int) : Prop := ∃ s ∈ l, x = s.start + s.length

/-- Every record above SND.UNA is an entry end. -/
def Keyed (v : KV) : Prop := ∀ h ∈ v.ts, v.una < h.2.2 → Ends v.out h.2.2

/-- Every record is above SND.UNA. -/
def High (v : KV) : Prop := ∀ h ∈ v.ts, v.una < h.2.2

/-- Nothing in flight and fast recovery off. -/
def Quiet (v : KV) : Prop := v.una = v.nxt ∧ v.fr = false

structure SOk (v : KV) : Prop where
  keyed : Keyed v
  low : High v ∨ Quiet v
  calm : v.sent = true → v.fr = false
  wnd : v.wnd < 2 ^ 30

/-- The timestamp-history invariant of a TCB. -/
def Stamped (t : Tcb) : Prop := SOk (kv t)

theorem Stamped.of_kv {t u : Tcb} (h : Stamped t) (e : kv u = kv t) : Stamped u := by
  unfold Stamped; rw [e]; exact h

/-- RFC 7323 section 4, E10: a record at or below SND.UNA exists only while
SND.UNA = SND.NXT. -/
theorem Stamped.stale {t : Tcb} (h : Stamped t) :
    ∀ x ∈ t.tsHistory, x.2.2 ≤ t.sndUna → t.sndUna = t.sndNext := by
  intro x hx le
  rcases h.low with hi | q
  · exact absurd (hi x hx) (Int.not_lt.mpr le)
  · exact q.1

/-- RFC 7323 section 4, E10: every record above SND.UNA is the end of a
retransmission-queue entry. -/
theorem Stamped.keyedEnd {t : Tcb} (h : Stamped t) :
    ∀ x ∈ t.tsHistory, t.sndUna < x.2.2 → ∃ s ∈ t.outstanding, x.2.2 = s.start + s.length :=
  h.keyed

/-- An empty history. -/
theorem SOk.empty (v : KV) (ts : v.ts = []) (calm : v.sent = true → v.fr = false)
    (wnd : v.wnd < 2 ^ 30) : SOk v :=
  ⟨fun h hh => (by rw [ts] at hh; cases hh), Or.inl (fun h hh => (by rw [ts] at hh; cases hh)),
    calm, wnd⟩

/-! ## A segment that finds its queue entry -/

/-- The position after a segment, lifted against SND.NXT as `finishEffects`
lifts it. -/
def segEnd (t : Tcb) (raw : Segment) : Int := liftSeq t.sndNext raw.seq + segmentLength raw

/-- `raw` occupies sequence space and ends inside an entry of the queue, so
`finishEffects` drops every record at or below SND.UNA when it sends it. -/
def Finds (t : Tcb) (raw : Segment) : Prop :=
  raw.rst = false ∧ 0 < segmentLength raw ∧
    ∃ s ∈ t.outstanding, s.start < segEnd t raw ∧ segEnd t raw ≤ s.start + s.length

/-- One of the effects is such a segment. -/
def Fresh (t : Tcb) (es : List Effect) : Prop := ∃ raw, Effect.segment raw ∈ es ∧ Finds t raw

theorem Fresh.append_left {t : Tcb} {es : List Effect} (f : Fresh t es) (more : List Effect) :
    Fresh t (es ++ more) := by
  obtain ⟨raw, m, fd⟩ := f
  exact ⟨raw, List.mem_append_left _ m, fd⟩

theorem Fresh.append_right {t : Tcb} {es : List Effect} (f : Fresh t es) (more : List Effect) :
    Fresh t (more ++ es) := by
  obtain ⟨raw, m, fd⟩ := f
  exact ⟨raw, List.mem_append_right _ m, fd⟩

/-- The state after the event's core, before `finishEffects`: `Stamped`,
except that records at or below SND.UNA may stay with data in flight when
one of the effects finds its entry. -/
structure Pending (t : Tcb) (es : List Effect) : Prop where
  keyed : Keyed (kv t)
  low : High (kv t) ∨ Quiet (kv t) ∨ Fresh t es
  calm : (kv t).sent = true → (kv t).fr = false
  wnd : (kv t).wnd < 2 ^ 30

theorem Stamped.pending {t : Tcb} (h : Stamped t) (es : List Effect) : Pending t es :=
  ⟨h.keyed, h.low.elim Or.inl (fun q => Or.inr (Or.inl q)), h.calm, h.wnd⟩

/-! ## `finishEffects` -/

theorem decorate_fields (before t : Tcb) (raw : Segment) :
    (decorate before t raw).rst = raw.rst ∧ (decorate before t raw).seq = raw.seq ∧
      segmentLength (decorate before t raw) = segmentLength raw := by
  unfold decorate
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem entryEnd_ends {t : Tcb} {e key : Int} (found : entryEnd t e = some key) :
    Ends t.outstanding key := by
  unfold entryEnd at found
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨s, List.mem_of_find?_eq_some hs, rfl⟩

theorem entryEnd_found {t : Tcb} {e : Int}
    (inside : ∃ s ∈ t.outstanding, s.start < e ∧ e ≤ s.start + s.length) :
    ∃ key, entryEnd t e = some key := by
  unfold entryEnd
  cases hf : t.outstanding.find? (fun s => decide (s.start < e ∧ e ≤ s.start + s.length)) with
  | some s => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨s, hs, lo, hi⟩ := inside
    have := List.find?_eq_none.mp hf s hs
    simp only [decide_eq_true_eq, not_and, Int.not_le] at this
    exact absurd hi (Int.not_le.mpr (this lo))

/-- A history `histAfter` builds: kept records, and records under an entry
end `key`, all above SND.UNA. -/
theorem histAfter_cases (a : Tcb) (p : Segment) :
    histAfter a p = a.tsHistory ∨
      ∃ key, Ends a.outstanding key ∧ (∀ h ∈ histAfter a p, a.sndUna < h.2.2) ∧
        ∀ h ∈ histAfter a p, h ∈ a.tsHistory ∨ h.2.2 = key := by
  unfold histAfter
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · rename_i key found
      refine Or.inr ⟨key, entryEnd_ends found, ?_, ?_⟩
      · intro h hh
        exact of_decide_eq_true (List.mem_filter.mp hh).2
      · intro h hh
        rcases List.mem_append.mp (List.mem_of_mem_filter hh) with n | o
        · obtain ⟨v, _, ev⟩ := List.mem_map.mp n
          right; rw [← ev]
        · exact Or.inl (List.mem_of_mem_filter o)

/-- When the segment finds its entry, every record left is above SND.UNA. -/
theorem histAfter_finds (a : Tcb) (p : Segment) (rst : p.rst = false)
    (len : 0 < segmentLength p)
    (inside : ∃ s ∈ a.outstanding, s.start < liftSeq a.sndNext p.seq + segmentLength p ∧
      liftSeq a.sndNext p.seq + segmentLength p ≤ s.start + s.length) :
    ∀ h ∈ histAfter a p, a.sndUna < h.2.2 := by
  obtain ⟨key, found⟩ := entryEnd_found inside
  unfold histAfter
  have c1 : (p.rst || decide (segmentLength p = 0)) = false := by
    simp only [rst, Bool.false_or, decide_eq_false_iff_not]; omega
  simp only [c1, Bool.false_eq_true, ↓reduceIte, found]
  intro h hh
  exact of_decide_eq_true (List.mem_filter.mp hh).2

/-- A TCB that differs from `a` at most in its history keeps `a`'s other
fields of `kv`. -/
theorem kv_upd {a u t : Tcb} (same : kv a = { kv t with ts := a.tsHistory })
    (una : u.sndUna = a.sndUna) (nxt : u.sndNext = a.sndNext) (out : u.outstanding = a.outstanding)
    (st : u.state = a.state) (fr : u.congestion = a.congestion) (wnd : u.sndWindow = a.sndWindow) :
    kv u = { kv t with ts := u.tsHistory } := by
  have e1 := congrArg KV.una same
  have e2 := congrArg KV.nxt same
  have e3 := congrArg KV.out same
  have e4 := congrArg KV.sent same
  have e5 := congrArg KV.fr same
  have e6 := congrArg KV.wnd same
  simp only [kv] at e1 e2 e3 e4 e5 e6 ⊢
  rw [una, nxt, out, st, fr, wnd, e1, e2, e3, e4, e5, e6]

/-- A fold that consumes its list, with a property of what is left. -/
theorem foldl_rest {α β : Type} (P : β → List α → Prop) (f : β → α → β)
    (step : ∀ b a rest, P b (a :: rest) → P (f b a) rest) :
    ∀ (l : List α) (b : β), P b l → P (l.foldl f b) []
  | [], _, h => h
  | a :: rest, b, h => foldl_rest P f step rest (f b a) (step b a rest h)

theorem foldl_rest_to {α β : Type} (P : β → List α → Prop) (Q : β → Prop) (f : β → α → β)
    (l : List α) (b : β) (start : P b l) (step : ∀ b a rest, P b (a :: rest) → P (f b a) rest)
    (fin : ∀ b, P b [] → Q b) : Q (l.foldl f b) :=
  fin _ (foldl_rest P f step l b start)

/-- One segment of the fold of `finishEffects`: the history becomes
`histAfter a p`, with `p` the decorated segment. -/
theorem seg_step {t a u : Tcb} {p raw : Segment} {rest : List Effect}
    (same : kv a = { kv t with ts := a.tsHistory }) (keyed : Keyed (kv a))
    (low : High (kv a) ∨ Quiet (kv t) ∨ Fresh t (.segment raw :: rest))
    (e : kv u = { kv a with ts := histAfter a p })
    (rst : p.rst = raw.rst) (seq : p.seq = raw.seq) (len : segmentLength p = segmentLength raw) :
    kv u = { kv t with ts := u.tsHistory } ∧ Keyed (kv u) ∧
      (High (kv u) ∨ Quiet (kv t) ∨ Fresh t rest) := by
  have una : a.sndUna = t.sndUna := congrArg KV.una same
  have nxt : a.sndNext = t.sndNext := congrArg KV.nxt same
  have out : a.outstanding = t.outstanding := congrArg KV.out same
  have uts : u.tsHistory = histAfter a p := congrArg KV.ts e
  have e' : kv u = { kv a with ts := u.tsHistory } := by rw [uts]; exact e
  refine ⟨by rw [e', same], ?_, ?_⟩
  · rw [e']
    rcases histAfter_cases a p with h | ⟨key, ends, _, mem⟩
    · rw [uts, h]; exact keyed
    · intro x hx above
      rw [uts] at hx
      rcases mem x hx with o | k
      · exact keyed x o above
      · show Ends a.outstanding x.2.2
        rw [k]; exact ends
  · rw [e']
    rcases low with hi | q | ⟨r, m, fd⟩
    · left
      rcases histAfter_cases a p with h | ⟨_, _, up, _⟩
      · rw [uts, h]; exact hi
      · rw [uts]; exact up
    · exact Or.inr (Or.inl q)
    · rcases List.mem_cons.mp m with h | m'
      · cases h
        left
        rw [uts]
        refine histAfter_finds _ _ (by rw [rst]; exact fd.1) (by rw [len]; exact fd.2.1) ?_
        rw [seq, len, out, nxt]
        exact fd.2.2
      · exact Or.inr (Or.inr ⟨r, m', fd⟩)

/-- The fold of `finishEffects` keeps the history keyed, and drops every
record at or below SND.UNA at a segment that finds its entry. -/
theorem finishEffects_stamped (before t : Tcb) (effects : List Effect) (h : Pending t effects) :
    Stamped (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  have fresh' : High (kv t) ∨ Quiet (kv t) ∨ Fresh t (if effects.any (fun
      | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
      | _ => false) then effects.filter (fun e => !bareAck e) else effects) := by
    rcases h.low with hi | q | ⟨raw, m, fd⟩
    · exact Or.inl hi
    · exact Or.inr (Or.inl q)
    · refine Or.inr (Or.inr ⟨raw, ?_, fd⟩)
      split
      · refine List.mem_filter.mpr ⟨m, ?_⟩
        have len := fd.2.1
        simp only [bareAck, segmentLength] at len ⊢
        cases hs : raw.syn <;> cases hf : raw.fin <;> simp_all
        cases hd : raw.data <;> simp_all
      · exact m
  generalize (if effects.any (fun
      | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
      | _ => false) then effects.filter (fun e => !bareAck e) else effects) = es at fresh'
  let P : Tcb × List Effect → List Effect → Prop := fun acc rest =>
    kv acc.1 = { kv t with ts := acc.1.tsHistory } ∧ Keyed (kv acc.1) ∧
      (High (kv acc.1) ∨ Quiet (kv t) ∨ Fresh t rest)
  refine foldl_rest_to P (fun acc => Stamped acc.1) _ es (t, []) ⟨rfl, h.keyed, fresh'⟩ ?_ ?_
  · intro acc eff rest ⟨same, keyed, low⟩
    have una : acc.1.sndUna = t.sndUna := congrArg KV.una same
    have nxt : acc.1.sndNext = t.sndNext := congrArg KV.nxt same
    have out : acc.1.outstanding = t.outstanding := congrArg KV.out same
    cases eff with
    | segment raw =>
      have df := decorate_fields before (wire before acc.1 raw) raw
      exact seg_step same keyed low rfl df.1 df.2.1 df.2.2
    | _ =>
      refine ⟨same, keyed, ?_⟩
      rcases low with hi | q | ⟨r, m, fd⟩
      · exact Or.inl hi
      · exact Or.inr (Or.inl q)
      · rcases List.mem_cons.mp m with e | m'
        · cases e
        · exact Or.inr (Or.inr ⟨r, m', fd⟩)
  · intro acc ⟨same, keyed, low⟩
    refine ⟨keyed, ?_, ?_, ?_⟩
    · rcases low with hi | q | ⟨_, m, _⟩
      · exact Or.inl hi
      · right; rw [same]; exact q
      · cases m
    · rw [same]; exact h.calm
    · rw [same]; exact h.wnd

theorem Pending.of_kv {t u : Tcb} {es es' : List Effect} (h : Pending t es) (e : kv u = kv t)
    (sub : ∀ x ∈ es, x ∈ es') : Pending u es' := by
  have nxt : u.sndNext = t.sndNext := congrArg KV.nxt e
  have out : u.outstanding = t.outstanding := congrArg KV.out e
  refine ⟨by rw [e]; exact h.keyed, ?_, by rw [e]; exact h.calm, by rw [e]; exact h.wnd⟩
  rcases h.low with hi | q | ⟨raw, m, fd⟩
  · exact Or.inl (by rw [e]; exact hi)
  · exact Or.inr (Or.inl (by rw [e]; exact q))
  · refine Or.inr (Or.inr ⟨raw, sub _ m, fd.1, fd.2.1, ?_⟩)
    unfold segEnd
    rw [nxt, out]
    exact fd.2.2

theorem Stamped.of_fields {t u : Tcb} (h : Stamped t) (ts : u.tsHistory = t.tsHistory)
    (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext) (out : u.outstanding = t.outstanding)
    (st : u.state = t.state) (cong : u.congestion = t.congestion) (wnd : u.sndWindow = t.sndWindow) :
    Stamped u := by
  refine h.of_kv ?_
  simp only [kv, ts, una, nxt, out, st, cong, wnd]

theorem finalize_stamped (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : Pending after effects) :
    Stamped (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  generalize hd : finishEffects before _ _ = d
  refine Stamped.of_fields (t := d.1) ?_ rfl rfl rfl rfl rfl rfl rfl
  rw [← hd]
  refine finishEffects_stamped _ _ _ ?_
  refine h.of_kv (by rfl) ?_
  intro x hx
  exact List.mem_append_left _ (List.mem_append_left _ hx)

/-! ## Moving the invariant -/

theorem Stamped.change {t u : Tcb} (h : Stamped t) (ts : u.tsHistory = t.tsHistory)
    (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext) (out : u.outstanding = t.outstanding)
    (fr : u.congestion.fastRecovery = t.congestion.fastRecovery ∨ u.congestion.fastRecovery = false)
    (sent : u.state = .synSent → t.state = .synSent ∨ u.congestion.fastRecovery = false)
    (wnd : u.sndWindow < 2 ^ 30) : Stamped u := by
  have k : Keyed (kv u) := by
    intro x hx above
    simp only [kv] at hx above ⊢
    rw [out]; rw [ts] at hx; rw [una] at above
    exact h.keyed x hx above
  refine ⟨k, ?_, ?_, wnd⟩
  · rcases h.low with hi | q
    · left; intro x hx; simp only [kv] at hx ⊢; rw [una]; rw [ts] at hx; exact hi x hx
    · right
      simp only [Quiet, kv] at q ⊢
      refine ⟨by rw [una, nxt]; exact q.1, ?_⟩
      rcases fr with e | e
      · rw [e]; exact q.2
      · exact e
  · intro s
    simp only [kv, decide_eq_true_eq] at s ⊢
    rcases sent s with e | e
    · have c := h.calm (by simp only [kv, decide_eq_true_eq]; exact e)
      simp only [kv] at c
      rcases fr with f | f
      · rw [f]; exact c
      · exact f
    · exact e

/-- A state that is neither SYN-SENT nor was SYN-SENT before. -/
theorem sent_of {t u : Tcb} (st : u.state = t.state ∨ u.state ≠ .synSent) :
    u.state = .synSent → t.state = .synSent ∨ u.congestion.fastRecovery = false := by
  intro e
  rcases st with s | s
  · exact Or.inl (s ▸ e)
  · exact absurd e s

/-- Every record above SND.UNA and an entry end, outside SYN-SENT. -/
structure Live (v : KV) : Prop where
  keyed : Keyed v
  high : High v
  sent : v.sent = false
  wnd : v.wnd < 2 ^ 30

theorem Live.stamped {t : Tcb} (h : Live (kv t)) : Stamped t :=
  ⟨h.keyed, Or.inl h.high, fun s => (by rw [h.sent] at s; cases s), h.wnd⟩

theorem Live.move {t u : Tcb} (h : Live (kv t)) (ts : ∀ x ∈ u.tsHistory, x ∈ t.tsHistory)
    (high : ∀ x ∈ u.tsHistory, u.sndUna < x.2.2) (una : t.sndUna ≤ u.sndUna)
    (ends : ∀ x, u.sndUna < x → Ends t.outstanding x → Ends u.outstanding x)
    (ns : u.state ≠ .synSent) (wnd : u.sndWindow < 2 ^ 30) : Live (kv u) :=
  ⟨fun x hx above => ends _ above (h.keyed x (ts x hx) (lt_of_le_of_lt una above)), high,
    by simp only [kv]; exact decide_eq_false ns, wnd⟩

theorem Live.same {t u : Tcb} (h : Live (kv t)) (ts : u.tsHistory = t.tsHistory)
    (una : u.sndUna = t.sndUna) (ends : ∀ x, Ends t.outstanding x → Ends u.outstanding x)
    (ns : u.state ≠ .synSent) (wnd : u.sndWindow < 2 ^ 30) : Live (kv u) := by
  refine h.move (fun x hx => by rw [ts] at hx; exact hx) (fun x hx => ?_) (by rw [una])
    (fun x _ e => ends x e) ns wnd
  rw [ts] at hx; rw [una]; exact h.high x hx

theorem Live.of_kv {t u : Tcb} (h : Live (kv t)) (e : kv u = kv t) : Live (kv u) := by
  rw [e]; exact h

/-- A Stamped state with data in flight or fast recovery on has no record at
or below SND.UNA. -/
theorem Stamped.live {t : Tcb} (h : Stamped t) (nq : ¬(t.sndUna = t.sndNext ∧
    t.congestion.fastRecovery = false)) (ns : t.state ≠ .synSent) : Live (kv t) := by
  rcases h.low with hi | q
  · exact ⟨h.keyed, hi, by simp only [kv]; exact decide_eq_false ns, h.wnd⟩
  · exact absurd q nq

theorem flush_live (t : Tcb) (st : State) (ns : st ≠ .synSent) (wnd : t.sndWindow < 2 ^ 30) :
    Live (kv (flush t st)) :=
  ⟨fun _ hx => (by simp [kv, TcpSpec.flush] at hx), fun _ hx => (by simp [kv, TcpSpec.flush] at hx),
    by simp only [kv, TcpSpec.flush]; exact decide_eq_false ns, wnd⟩

theorem returnToListen_live (t : Tcb) (wnd : t.sndWindow < 2 ^ 30) : Live (kv (returnToListen t)) :=
  ⟨fun _ hx => (by simp [kv, TcpSpec.returnToListen] at hx),
    fun _ hx => (by simp [kv, TcpSpec.returnToListen] at hx),
    by simp [kv, returnToListen], wnd⟩

theorem Stamped.flushed {t : Tcb} (h : Stamped t) (st : State) (ns : st ≠ .synSent) :
    Stamped (flush t st) := (flush_live t st ns h.wnd).stamped

theorem Stamped.listen {t : Tcb} (h : Stamped t) : Stamped (returnToListen t) :=
  (returnToListen_live t h.wnd).stamped

theorem Stamped.timeWait {t : Tcb} (h : Stamped t) : Stamped (enterTimeWait t) :=
  h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp [TcpSpec.enterTimeWait]))) h.wnd

theorem Live.timeWait {t : Tcb} (h : Live (kv t)) : Live (kv (enterTimeWait t)) :=
  h.same rfl rfl (fun _ e => e) (by simp [TcpSpec.enterTimeWait]) h.wnd

/-! ## Entry ends -/

theorem ends_append {l : List Sent} {x : Int} (h : Ends l x) (m : List Sent) : Ends (l ++ m) x := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨s, List.mem_append_left _ hs, e⟩

theorem ends_cut {l : List Sent} {x ack : Int} (above : ack < x) (h : Ends l x) :
    Ends (cut ack l) x := by
  obtain ⟨s, hs, e⟩ := h
  have keep : ack < s.start + s.length := by rw [← e]; exact above
  refine ⟨s.after ack, List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true keep⟩, rfl⟩, ?_⟩
  have len := after_length s ack keep
  rw [after_start]
  omega

theorem ends_map {l : List Sent} {x : Int} (f : Sent → Sent)
    (keep : ∀ s, (f s).start + (f s).length = s.start + s.length) (h : Ends l x) :
    Ends (l.map f) x := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨f s, List.mem_map.mpr ⟨s, hs, rfl⟩, by rw [keep]; exact e⟩

theorem ends_splitHead {s : Sent} {b : Nat} {spare : Bool} {now : Tick} {rest : List Sent}
    {x : Int} (nz : (headPart s b).length ≠ 0) (h : Ends (s :: rest) x) :
    Ends (splitHead s b spare now rest) x := by
  obtain ⟨y, hy, e⟩ := h
  unfold splitHead keptHead
  rcases List.mem_cons.mp hy with ys | yr
  · subst ys
    by_cases short : (headPart y b).length < y.length
    · cases spare
      · refine ⟨resend { y with probeMtu := none } (y.transmissions + 1) now, by simp [short], ?_⟩
        simp only [resend]; rw [e]; rfl
      · obtain ⟨ts, tl, _, _, _⟩ := tail_facts y b (Nat.pos_of_ne_zero nz) short
        refine ⟨y.after (y.start + (headPart y b).length), ?_, ?_⟩
        · simp [short]
        · rw [e, ts]; omega
    · have eq : (headPart y b).length = y.length := Nat.le_antisymm (headPart_length y b) (by omega)
      refine ⟨resend (headPart y b) (y.transmissions + 1) now, by simp [short], ?_⟩
      have st : (resend (headPart y b) (y.transmissions + 1) now).start = y.start := rfl
      have ln : (resend (headPart y b) (y.transmissions + 1) now).length = (headPart y b).length := rfl
      rw [e, st, ln, eq]
  · exact ⟨y, by simp [yr], e⟩

/-! ## Segments that find their entry -/

theorem render_fields (t : Tcb) (s : Sent) :
    (render t s).rst = false ∧ (render t s).seq = wireSeq s.start ∧
      segmentLength (render t s) = s.length := by
  refine ⟨rfl, rfl, ?_⟩
  rcases s with ⟨_, _ | _, _ | _⟩ <;> rfl

theorem lift_wire (b x : Int) (lo : b - 2147483648 ≤ x) (hi : x < b + 2147483648) :
    liftSeq b (wireSeq x) = x := by
  refine liftSeq_unique b x _ ?_ lo hi
  rw [wireSeq_toNat]
  omega

/-- A segment rendering the queue entry `s`, with SND.NXT less than half a
cycle past it, finds `s`. -/
theorem fresh_render {u : Tcb} {es : List Effect} {w : Tcb} {s : Sent}
    (eff : Effect.segment (render w s) ∈ es) (mem : s ∈ u.outstanding) (pos : 0 < s.length)
    (near : s.start ≤ u.sndNext ∧ u.sndNext < s.start + 2147483648) : Fresh u es := by
  obtain ⟨rst, seq, len⟩ := render_fields w s
  refine ⟨render w s, eff, rst, by rw [len]; exact pos, s, mem, ?_⟩
  unfold segEnd
  rw [seq, len, lift_wire _ _ (by omega) (by omega)]
  omega

/-- A send that appends to the queue: `Pending`, given a segment that finds
its entry when nothing was in flight before. -/
theorem Stamped.appended {t u : Tcb} {es : List Effect} (h : Stamped t)
    (ts : u.tsHistory = t.tsHistory) (una : u.sndUna = t.sndUna)
    (ends : ∀ x, Ends t.outstanding x → Ends u.outstanding x) (ns : u.state ≠ .synSent)
    (wnd : u.sndWindow < 2 ^ 30) (fresh : Quiet (kv t) → Fresh u es) : Pending u es := by
  have k : Keyed (kv u) := by
    intro x hx above
    simp only [kv] at hx above ⊢
    rw [ts] at hx; rw [una] at above
    exact ends _ (h.keyed x hx above)
  refine ⟨k, ?_, fun s => by simp only [kv, decide_eq_true_eq] at s; exact absurd s ns, wnd⟩
  rcases h.low with hi | q
  · left; intro x hx; simp only [kv] at hx ⊢; rw [una]; rw [ts] at hx; exact hi x hx
  · exact Or.inr (Or.inr (fresh q))

theorem finReady_state {t : Tcb} (r : finReady t = true) : t.state ≠ .synSent := by
  intro e
  simp [finReady, e] at r

theorem sendFin_state (t : Tcb) (r : finReady t = true) : (sendFin t).1.state ≠ .synSent := by
  unfold sendFin
  simp only [r, ↓reduceIte]
  split <;> (try split) <;> simp

theorem sendFin_pending (t : Tcb) (h : Stamped t) : Pending (sendFin t).1 (sendFin t).2 := by
  by_cases r : finReady t = true
  · have ns := sendFin_state t r
    unfold sendFin at ns ⊢
    simp only [r, ↓reduceIte] at ns ⊢
    refine h.appended rfl rfl (fun x e => ends_append e _) ns h.wnd ?_
    intro q
    refine fresh_render (List.mem_singleton_self _) (by simp) (by simp [Sent.length]) ?_
    dsimp only
    omega
  · have e : sendFin t = (t, []) := by unfold sendFin; simp [r]
    rw [e]
    exact h.pending _

theorem sendFin_live (t : Tcb) (h : Live (kv t)) : Live (kv (sendFin t).1) := by
  by_cases r : finReady t = true
  · have ns := sendFin_state t r
    unfold sendFin at ns ⊢
    simp only [r, ↓reduceIte] at ns ⊢
    exact h.same rfl rfl (fun x e => ends_append e _) ns h.wnd
  · have e : sendFin t = (t, []) := by unfold sendFin; simp [r]
    rw [e]; exact h


section
variable (u : Tcb)
theorem sendFin_ts : (sendFin u).1.tsHistory = u.tsHistory := by unfold sendFin; split <;> rfl
theorem sendFin_una : (sendFin u).1.sndUna = u.sndUna := by unfold sendFin; split <;> rfl
theorem sendFin_wnd : (sendFin u).1.sndWindow = u.sndWindow := by unfold sendFin; split <;> rfl
theorem sendFin_cong : (sendFin u).1.congestion = u.congestion := by unfold sendFin; split <;> rfl
theorem sendFin_lo : u.sndNext ≤ (sendFin u).1.sndNext := by
  unfold sendFin; split
  · dsimp only; omega
  · exact le_refl _
theorem sendFin_hi : (sendFin u).1.sndNext ≤ u.sndNext + 1 := by
  unfold sendFin; split
  · exact le_refl _
  · dsimp only; omega
theorem sendFin_sub : ∀ s ∈ u.outstanding, s ∈ (sendFin u).1.outstanding := by
  unfold sendFin; split
  · exact fun s hs => List.mem_append_left _ hs
  · exact fun s hs => hs
theorem sendFin_st : (sendFin u).1.state = u.state ∨ (sendFin u).1.state ≠ .synSent := by
  by_cases r : finReady u = true
  · exact Or.inr (sendFin_state u r)
  · have e : sendFin u = (u, []) := by unfold sendFin; simp [r]
    rw [e]; exact Or.inl rfl
end

/-- A send of a new entry `s` at SND.NXT (then possibly a FIN): `Pending`. -/
theorem sent_core {t v w : Tcb} {s : Sent} {es : List Effect} (h : Stamped t)
    (ts : v.tsHistory = t.tsHistory) (una : v.sndUna = t.sndUna)
    (sub : ∀ x ∈ t.outstanding, x ∈ v.outstanding) (mem : s ∈ v.outstanding)
    (start : s.start = t.sndNext) (pos : 0 < s.length) (lo : t.sndNext ≤ v.sndNext)
    (hi : v.sndNext ≤ t.sndNext + s.length + 1) (ns : v.state ≠ .synSent)
    (wnd : v.sndWindow = t.sndWindow) (small : t.sndUna = t.sndNext → s.length < 2 ^ 30)
    (eff : Effect.segment (render w s) ∈ es) : Pending v es := by
  have hw := h.wnd
  simp only [kv] at hw
  refine h.appended ts una (fun x e => ?_) ns (by rw [wnd]; exact hw) (fun q => ?_)
  · obtain ⟨y, hy, ey⟩ := e
    exact ⟨y, sub y hy, ey⟩
  · simp only [Quiet, kv] at q
    have sm := small q.1
    exact fresh_render eff mem pos ⟨by omega, by omega⟩

theorem idleRestart_fr (c : Congestion) (ch : Choice) (i r : Tick) :
    (idleRestart c ch i r).fastRecovery = c.fastRecovery := by
  unfold idleRestart; split <;> rfl

theorem sending_state {t : Tcb} (h : sending t = true) : t.state ≠ .synSent := by
  intro e; simp [sending, e] at h


theorem not_synSent_of {t u : Tcb} (ns : t.state ≠ .synSent)
    (st : u.state = t.state ∨ u.state ≠ .synSent) : u.state ≠ .synSent := by
  rcases st with e | e
  · rw [e]; exact ns
  · exact e

theorem dispatch_pending (t : Tcb) (c : Choice) (count : Nat) (h : Stamped t) :
    Pending (dispatch t c count).1 (dispatch t c count).2 := by
  unfold dispatch
  dsimp only
  split
  · rename_i cond
    obtain ⟨send, may⟩ := cond
    obtain ⟨pos, fits, _, _, _, room, _⟩ := may
    dsimp only at pos fits room
    have ns := sending_state send
    have take : (t.unsent.take count).length = count := by
      rw [List.length_take]; omega
    have room' : t.sndNext + (count : Int) ≤ t.sndUna + (t.sndWindow : Int) :=
      le_trans room (Int.add_le_add_left (Int.ofNat_le.mpr (Nat.min_le_left _ _)) _)
    refine sent_core h (sendFin_ts _) (sendFin_una _)
      (fun x hx => sendFin_sub _ x (List.mem_append_left _ hx))
      (sendFin_sub _ _ (List.mem_append_right _ (List.mem_singleton_self _))) rfl ?_
      (le_trans (by dsimp only; omega) (sendFin_lo _)) (le_trans (sendFin_hi _) ?_)
      (not_synSent_of ns (sendFin_st _)) (sendFin_wnd _) ?_ (List.mem_cons_self)
    · simp [Sent.length, take]; omega
    · simp only [Sent.length, take]; simp
    · intro e
      have hw := h.wnd
      simp only [kv] at hw
      simp only [Sent.length, take]; simp; omega
  · exact sendFin_pending t h

theorem zeroWindowProbe_pending (t : Tcb) (h : Stamped t) (send : sending t = true) :
    Pending (zeroWindowProbe t).1 (zeroWindowProbe t).2 := by
  have ns := sending_state send
  unfold zeroWindowProbe
  split
  · exact (h.of_kv (by rfl)).pending _
  · rename_i cond
    simp only [Bool.or_eq_true, not_or, List.isEmpty_iff] at cond
    have ne : 0 < t.unsent.length := List.length_pos_iff.mpr cond.1
    have take : (t.unsent.take 1).length = 1 := by rw [List.length_take]; omega
    dsimp only
    refine sent_core h rfl rfl (fun x hx => List.mem_append_left _ hx)
      (List.mem_append_right _ (List.mem_singleton_self _)) rfl (by simp [Sent.length, take])
      (by dsimp only; omega) (by simp [Sent.length, take]) ns rfl
      (fun _ => by simp [Sent.length, take]) (List.mem_singleton_self _)

/-- A new queue with the same entry ends, every other field of `kv` kept. -/
theorem Stamped.reshape {t u : Tcb} (h : Stamped t) (ts : u.tsHistory = t.tsHistory)
    (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext)
    (ends : ∀ x, Ends t.outstanding x → Ends u.outstanding x) (st : u.state = t.state)
    (fr : u.congestion.fastRecovery = t.congestion.fastRecovery) (wnd : u.sndWindow = t.sndWindow) :
    Stamped u := by
  refine ⟨fun x hx above => ?_, ?_, ?_, ?_⟩
  · simp only [kv] at hx above ⊢
    rw [ts] at hx; rw [una] at above
    exact ends _ (h.keyed x hx above)
  · rcases h.low with hi | q
    · left; intro x hx; simp only [kv] at hx ⊢; rw [una]; rw [ts] at hx; exact hi x hx
    · right; simp only [Quiet, kv] at q ⊢; rw [una, nxt, fr]; exact q
  · simp only [kv, st, fr]; exact h.calm
  · simp only [kv, wnd]; exact h.wnd

theorem retransmitHead_stamped (t : Tcb) (h : Stamped t) : Stamped (retransmitHead t).1 := by
  unfold retransmitHead
  split
  · exact h
  · rename_i s rest e
    extract_lets room' ordinary budget text part short spare kept tail u
    split
    · exact h
    · rename_i nz
      have nz' : (headPart s budget).length ≠ 0 := nz
      have hu : u.outstanding = splitHead s budget spare t.now rest := rfl
      refine h.reshape rfl rfl rfl (fun x ex => ?_) rfl rfl rfl
      rw [hu]
      rw [e] at ex
      exact ends_splitHead nz' ex

theorem markHead_stamped (t : Tcb) (h : Stamped t) :
    Stamped { t with outstanding := match t.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest } := by
  refine h.reshape rfl rfl rfl (fun x ex => ?_) rfl rfl rfl
  dsimp only
  cases e : t.outstanding with
  | nil => rw [e] at ex; exact ex
  | cons s rest =>
    rw [e] at ex
    obtain ⟨y, hy, ey⟩ := ex
    rcases List.mem_cons.mp hy with ys | yr
    · subst ys; exact ⟨{ y with timeoutSent := true }, List.mem_cons_self, ey⟩
    · exact ⟨y, List.mem_cons_of_mem _ yr, ey⟩

theorem sendKeepAlive_stamped (t : Tcb) (c : Choice) (h : Stamped t) :
    Stamped (sendKeepAlive t c).1 := by
  unfold sendKeepAlive
  split
  · exact h.flushed _ (by decide)
  · exact h.of_kv (by rfl)

theorem poll_pending (t : Tcb) (c : Choice) (h : Stamped t) :
    Pending (poll t c).1 (poll t c).2 := by
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left h0]; exact (h.flushed _ (by decide)).pending _
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [ite_eq_left h1]; exact (h.flushed _ (by decide)).pending _
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left h2]; exact (h.flushed _ (by decide)).pending _
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left h3]; exact (h.flushed _ (by decide)).pending _
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    dsimp only
    refine (markHead_stamped _ (retransmitHead_stamped _ ?_)).pending _
    refine h.change rfl rfl rfl rfl (Or.inr ?_) (fun _ => Or.inr ?_) h.wnd <;>
      simp [congestionTimeout]
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]; exact h.pending _
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left h6]
    have send : sending t = true := by
      have := h6.1
      simp only [persisting, Bool.and_eq_true] at this
      exact this.1.1.1
    exact zeroWindowProbe_pending t h send
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    dsimp only
    refine (dispatch_pending _ c _ ?_).of_kv (by rfl) (fun x hx => hx)
    exact h.change rfl rfl rfl rfl (Or.inl (idleRestart_fr _ _ _ _)) (fun e => Or.inl e) h.wnd
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left h8]
    exact (sendKeepAlive_stamped t c h).pending _
  rw [ite_eq_right h8]
  exact h.pending _


/-! ## Handlers that keep the fields of `kv` -/

/-- `kv` through every branch of a handler that updates none of its fields. -/
macro "kb" : tactic => `(tactic| (((try dsimp only); repeat' split) <;> rfl))

/-- The fields of `kv` except whether the state is SYN-SENT. -/
def kvs (t : Tcb) : KV := { kv t with sent := false }

theorem Stamped.of_kvs {t u : Tcb} (h : Stamped t) (e : kvs u = kvs t)
    (st : u.state = t.state ∨ u.state ≠ .synSent) : Stamped u := by
  have ts := congrArg KV.ts e
  have una := congrArg KV.una e
  have nxt := congrArg KV.nxt e
  have out := congrArg KV.out e
  have fr := congrArg KV.fr e
  have wnd := congrArg KV.wnd e
  simp only [kvs, kv] at ts una nxt out fr wnd
  have hw := h.wnd
  simp only [kv] at hw
  exact h.change ts una nxt out (Or.inl fr) (sent_of st) (by rw [wnd]; exact hw)

theorem Live.of_kvs {t u : Tcb} (h : Live (kv t)) (e : kvs u = kvs t) (ns : u.state ≠ .synSent) :
    Live (kv u) := by
  have ts := congrArg KV.ts e
  have una := congrArg KV.una e
  have out := congrArg KV.out e
  have wnd := congrArg KV.wnd e
  simp only [kvs, kv] at ts una out wnd
  have hw := h.wnd
  simp only [kv] at hw
  exact h.same ts una (fun x ex => by rw [out]; exact ex) ns (by rw [wnd]; exact hw)

theorem kvs_of_kv {t u : Tcb} (e : kv u = kv t) : kvs u = kvs t := by
  unfold kvs; rw [e]

section
variable (t : Tcb) (p : Segment) (ack : Int) (c : Choice)
theorem updateRecent_kv : kv (updateRecent t p) = kv t := by unfold updateRecent; kb
theorem takeSample_kv : kv (takeSample t ack) = kv t := by unfold takeSample; kb
theorem takeTimestampSample_kv : kv (takeTimestampSample t p ack) = kv t := by
  unfold takeTimestampSample
  split
  · rfl
  split
  · exact takeSample_kv t ack
  split
  · exact takeSample_kv t ack
  split
  · exact takeSample_kv t ack
  · rfl
theorem finishHandshake_kv : kv (finishHandshake t c) = kv t := by unfold finishHandshake; kb
theorem negotiate_kv : kv (negotiate t c p) = kv t := rfl
theorem updatePath_kv (mtu : Nat) : kv (updatePath t mtu) = kv t := rfl
theorem receiveUrgent_kv : kv (receiveUrgent t p).1 = kv t := by unfold receiveUrgent; kb
theorem receiveText_kv : kv (receiveText t p).1 = kv t := by unfold receiveText; kb
theorem challenge_kv : kv (challenge t).1 = kv t := by unfold challenge; kb
theorem acknowledge_kv (need : AckNeed) : kv (acknowledge t c need).1 = kv t := by
  unfold acknowledge; kb
theorem consume_kv (count : Nat) : kv (consume t count).1 = kv t := by unfold consume; kb
theorem deliver_kv : kv (deliver t).1 = kv t := by unfold deliver; kb
end

theorem reactEcn_kv (before after : Tcb) (p : Segment) : kv (reactEcn before after p) = kv after := by
  unfold reactEcn; kb

theorem settleFin_kvs {t u : Tcb} (e : kvs u = kvs t)
    (st : u.state = t.state ∨ u.state ≠ .synSent) :
    kvs (settleFin u) = kvs t ∧ ((settleFin u).state = t.state ∨ (settleFin u).state ≠ .synSent) := by
  unfold settleFin
  split
  · exact ⟨e, Or.inr (by simp [TcpSpec.enterTimeWait])⟩
  · exact ⟨e, st⟩

theorem takeFin_kvs (t : Tcb) : kvs (takeFin t) = kvs t ∧
    ((takeFin t).state = t.state ∨ (takeFin t).state ≠ .synSent) := by
  unfold takeFin
  refine settleFin_kvs rfl ?_
  dsimp only
  split <;> simp_all

theorem receiveFin_kvs (t : Tcb) (p : Segment) : kvs (receiveFin t p).1 = kvs t ∧
    ((receiveFin t p).1.state = t.state ∨ (receiveFin t p).1.state ≠ .synSent) := by
  have tf := takeFin_kvs t
  unfold receiveFin
  dsimp only
  repeat' split
  all_goals first
    | exact tf
    | exact ⟨rfl, Or.inl rfl⟩
    | exact ⟨rfl, Or.inr (by simp [TcpSpec.enterTimeWait])⟩

theorem receiveText_state (t : Tcb) (p : Segment) : (receiveText t p).1.state = t.state := by
  unfold receiveText; kb

theorem receiveUrgent_state (t : Tcb) (p : Segment) : (receiveUrgent t p).1.state = t.state := by
  unfold receiveUrgent; kb

theorem receiveData_kvs (t : Tcb) (p : Segment) : kvs (receiveData t p).1 = kvs t ∧
    ((receiveData t p).1.state = t.state ∨ (receiveData t p).1.state ≠ .synSent) := by
  have key : ∀ P : Tcb, kv P = kv t → P.state = t.state →
      kvs (receiveFin (receiveText P p).1 p).1 = kvs t ∧
        ((receiveFin (receiveText P p).1 p).1.state = t.state ∨
          (receiveFin (receiveText P p).1 p).1.state ≠ .synSent) := by
    intro P e st
    obtain ⟨f1, f2⟩ := receiveFin_kvs (receiveText P p).1 p
    have tx := receiveText_kv P p
    refine ⟨f1.trans ((kvs_of_kv tx).trans (kvs_of_kv e)), ?_⟩
    rcases f2 with s | s
    · left; rw [s, receiveText_state, st]
    · exact Or.inr s
  unfold receiveData
  dsimp only
  exact key _ (by split_ifs <;> exact receiveUrgent_kv t p)
    (by split_ifs <;> exact receiveUrgent_state t p)

theorem Stamped.receiveData {t : Tcb} (h : Stamped t) (p : Segment) : Stamped (TcpSpec.receiveData t p).1 :=
  h.of_kvs (receiveData_kvs t p).1 (receiveData_kvs t p).2

theorem Live.receiveData {t : Tcb} (h : Live (kv t)) (p : Segment) :
    Live (kv (TcpSpec.receiveData t p).1) := by
  have st := (receiveData_kvs t p).2
  refine h.of_kvs (receiveData_kvs t p).1 ?_
  have ns : t.state ≠ .synSent := by
    have := h.sent; simp only [kv, decide_eq_false_iff_not] at this; exact this
  exact not_synSent_of ns st

/-! ## Acknowledgment -/

theorem offered_lt (t : Tcb) (p : Segment) : offeredWindow t p < 2 ^ 30 := by
  unfold offeredWindow
  have w : p.window < 65536 := p.header.window.toNat_lt
  have k : 2 ^ (if p.syn then 0 else min 14 t.sendScale) ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by decide) (by split <;> omega)
  have : p.window * 2 ^ (if p.syn then 0 else min 14 t.sendScale) ≤ 65535 * 2 ^ 14 :=
    Nat.mul_le_mul (by omega) k
  omega

theorem ackWindow_kvs (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (kvs (ackWindow t p ack u) = { kvs u with wnd := (ackWindow t p ack u).sndWindow }) ∧
      (ackWindow t p ack u).state = u.state ∧
      ((ackWindow t p ack u).sndWindow = u.sndWindow ∨
        (ackWindow t p ack u).sndWindow = offeredWindow t p) := by
  unfold ackWindow
  split
  · exact ⟨rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, rfl, Or.inl rfl⟩

theorem Stamped.ackWindow {u : Tcb} (h : Stamped u) (t : Tcb) (p : Segment) (ack : Int) :
    Stamped (TcpSpec.ackWindow t p ack u) := by
  obtain ⟨e, st, w⟩ := ackWindow_kvs t p ack u
  have hw := h.wnd
  simp only [kv] at hw
  have ts := congrArg KV.ts e
  have una := congrArg KV.una e
  have nxt := congrArg KV.nxt e
  have out := congrArg KV.out e
  have fr := congrArg KV.fr e
  simp only [kvs, kv] at ts una nxt out fr
  refine h.change ts una nxt out (Or.inl fr) (sent_of (Or.inl st)) ?_
  rcases w with w | w
  · rw [w]; exact hw
  · rw [w]; exact offered_lt t p

theorem Live.ackWindow {u : Tcb} (h : Live (kv u)) (t : Tcb) (p : Segment) (ack : Int) :
    Live (kv (TcpSpec.ackWindow t p ack u)) := by
  obtain ⟨e, st, w⟩ := ackWindow_kvs t p ack u
  have hw := h.wnd
  simp only [kv] at hw
  have ts := congrArg KV.ts e
  have una := congrArg KV.una e
  have out := congrArg KV.out e
  simp only [kvs, kv] at ts una out
  have ns : u.state ≠ .synSent := by
    have := h.sent; simp only [kv, decide_eq_false_iff_not] at this; exact this
  refine h.same ts una (fun x ex => by rw [out]; exact ex) (by rw [st]; exact ns) ?_
  rcases w with w | w
  · rw [w]; exact hw
  · rw [w]; exact offered_lt t p

theorem Stamped.ackFin {u : Tcb} (h : Stamped u) (t : Tcb) (ack : Int) :
    Stamped (TcpSpec.ackFin t ack u) := by
  unfold TcpSpec.ackFin
  repeat' split
  all_goals first
    | exact h
    | exact h.flushed _ (by decide)
    | exact h.timeWait

theorem Live.ackFin {u : Tcb} (h : Live (kv u)) (t : Tcb) (ack : Int) :
    Live (kv (TcpSpec.ackFin t ack u)) := by
  unfold TcpSpec.ackFin
  repeat' split
  all_goals first
    | exact h
    | exact flush_live _ _ (by decide) h.wnd
    | exact h.timeWait

theorem Pending.stamped_high {v : Tcb} {es : List Effect} (p : Pending v es) (hi : High (kv v)) :
    Stamped v := ⟨p.keyed, Or.inl hi, p.calm, p.wnd⟩

theorem Live.of_stamped {u : Tcb} (h : Stamped u) (hi : High (kv u)) (ns : u.state ≠ .synSent) :
    Live (kv u) := ⟨h.keyed, hi, by simp only [kv]; exact decide_eq_false ns, h.wnd⟩

theorem retransmitHead_fields (t : Tcb) : (retransmitHead t).1.tsHistory = t.tsHistory ∧
    (retransmitHead t).1.sndUna = t.sndUna ∧ (retransmitHead t).1.state = t.state := by
  unfold retransmitHead
  split
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem Live.retransmitHead {t : Tcb} (h : Live (kv t)) : Live (kv (TcpSpec.retransmitHead t).1) := by
  obtain ⟨ts, una, st⟩ := retransmitHead_fields t
  have ns : t.state ≠ .synSent := by
    have := h.sent; simp only [kv, decide_eq_false_iff_not] at this; exact this
  refine Live.of_stamped (retransmitHead_stamped t h.stamped) ?_ (by rw [st]; exact ns)
  intro x hx
  simp only [kv] at hx ⊢
  rw [una]; rw [ts] at hx
  exact h.high x hx

theorem dispatch_fields (t : Tcb) (c : Choice) (count : Nat) :
    (dispatch t c count).1.tsHistory = t.tsHistory ∧ (dispatch t c count).1.sndUna = t.sndUna ∧
      ((dispatch t c count).1.state = t.state ∨ (dispatch t c count).1.state ≠ .synSent) := by
  unfold dispatch
  dsimp only
  split
  · exact ⟨sendFin_ts _, sendFin_una _, sendFin_st _⟩
  · exact ⟨sendFin_ts _, sendFin_una _, sendFin_st _⟩

theorem Live.dispatch {t : Tcb} (h : Live (kv t)) (c : Choice) (count : Nat) :
    Live (kv (TcpSpec.dispatch t c count).1) := by
  obtain ⟨ts, una, st⟩ := dispatch_fields t c count
  have ns : t.state ≠ .synSent := by
    have := h.sent; simp only [kv, decide_eq_false_iff_not] at this; exact this
  have hi : High (kv (TcpSpec.dispatch t c count).1) := by
    intro x hx
    simp only [kv] at hx ⊢
    rw [una]; rw [ts] at hx
    exact h.high x hx
  exact Live.of_stamped ((dispatch_pending t c count h.stamped).stamped_high hi) hi
    (not_synSent_of ns st)


theorem finishHandshake_wnd (t : Tcb) (c : Choice) : (finishHandshake t c).sndWindow = t.sndWindow := by
  unfold finishHandshake; split <;> rfl

theorem takeTimestampSample_wnd (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).sndWindow = t.sndWindow :=
  congrArg KV.wnd (takeTimestampSample_kv t p ack)

theorem ackAdvance_wnd (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).sndWindow = t.sndWindow := by
  unfold ackAdvance
  dsimp only
  split
  · exact congrArg KV.wnd (takeTimestampSample_kv t p ack)
  · rfl

theorem ackAdvance_cong_quiet (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (q : t.sndUna = t.sndNext) : (ackAdvance t c p ack).congestion = t.congestion := by
  have nadv : ¬(t.sndUna < ack ∧ ack ≤ t.sndNext) := by omega
  have nd : isDuplicateAck t p ack = false := by simp [isDuplicateAck, q]
  unfold ackAdvance
  simp [nadv, nd]

theorem Live.ackAdvance {t : Tcb} (h : Live (kv t)) (c : Choice) (p : Segment) (ack : Int) :
    Live (kv (TcpSpec.ackAdvance t c p ack)) := by
  have st := ackAdvance_st t c p ack
  have ns : t.state ≠ .synSent := by
    have := h.sent; simp only [kv, decide_eq_false_iff_not] at this; exact this
  have hw := h.wnd
  simp only [kv] at hw
  have wnd : (TcpSpec.ackAdvance t c p ack).sndWindow < 2 ^ 30 := by rw [ackAdvance_wnd]; exact hw
  by_cases adv : t.sndUna < ack ∧ ack ≤ t.sndNext
  · have una := ackAdvance_una (c := c) (p := p) adv
    have out := ackAdvance_out (c := c) (p := p) adv
    have ts := ackAdvance_ts (c := c) (p := p) adv
    refine h.move (fun x hx => ?_) (fun x hx => ?_) (by rw [una]; exact le_of_lt adv.1)
      (fun x above e => ?_) (by rw [st]; exact ns) wnd
    · rw [ts] at hx; exact List.mem_of_mem_filter hx
    · rw [ts] at hx; rw [una]; exact of_decide_eq_true (List.mem_filter.mp hx).2
    · rw [out]; rw [una] at above; exact ends_cut above e
  · have una := ackAdvance_una' (c := c) (p := p) adv
    have out := ackAdvance_out' (c := c) (p := p) adv
    have ts := ackAdvance_ts' (c := c) (p := p) adv
    exact h.same ts una (fun x e => by rw [out]; exact e) (by rw [st]; exact ns) wnd

theorem receiveAck_stamped (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : Stamped t)
    (ns : t.state ≠ .synSent) : Stamped (receiveAck t c p ack).1 := by
  have hw := h.wnd
  simp only [kv] at hw
  unfold receiveAck
  extract_lets advanced u effects result
  by_cases q : t.sndUna = t.sndNext ∧ t.congestion.fastRecovery = false
  · have nadv : ¬(t.sndUna < ack ∧ ack ≤ t.sndNext) := by omega
    have nd : isDuplicateAck t p ack = false := by simp [isDuplicateAck, q.1]
    have hadv : Stamped (TcpSpec.ackAdvance t c p ack) :=
      h.change (ackAdvance_ts' nadv) (ackAdvance_una' nadv) (ackAdvance_nxt t c p ack)
        (ackAdvance_out' nadv) (Or.inl (by rw [ackAdvance_cong_quiet t c p ack q.1]))
        (sent_of (Or.inl (ackAdvance_st t c p ack))) (by rw [ackAdvance_wnd]; exact hw)
    have ha : Stamped advanced := hadv.of_kv (reactEcn_kv _ _ _)
    have hu : Stamped u := (ha.ackWindow t p ack).ackFin t ack
    have hr : result = (u, effects) := by simp only [result, nd]; simp
    have off : ((isDuplicateAck t p ack && (decide (3 ≤ advanced.congestion.duplicateAcks) ||
        decide (t.congestion.limitedAllowance < advanced.congestion.limitedAllowance))) ||
        t.congestion.fastRecovery) = false := by
      rw [nd, q.2]; rfl
    rw [ite_eq_right (by rw [off]; exact Bool.false_ne_true), hr]
    exact hu
  · have live : Live (kv t) := h.live q ns
    have la : Live (kv advanced) := (live.ackAdvance c p ack).of_kv (reactEcn_kv _ _ _)
    have lu : Live (kv u) := (la.ackWindow t p ack).ackFin t ack
    have lr : Live (kv result.1) := by
      simp only [result]
      split
      · exact lu.retransmitHead
      · exact lu
    split
    · exact (lr.dispatch c _).stamped
    · exact lr.stamped

theorem ackStart_stamped (t : Tcb) (c : Choice) (ack : Int) (h : Stamped t)
    (ns : t.state ≠ .synSent) :
    Stamped (ackStart t c ack) ∧ (ackStart t c ack).state ≠ .synSent := by
  have hw := h.wnd
  simp only [kv] at hw
  have init : Stamped (if t.state = .synReceived then
        { t with state := if t.closeQueued then State.finWaitOne else .established } else t) ∧
      (if t.state = .synReceived then
        { t with state := if t.closeQueued then State.finWaitOne else .established } else t).state
          ≠ .synSent := by
    split
    · have s : (if t.closeQueued then State.finWaitOne else .established) ≠ .synSent := by
        split <;> simp
      exact ⟨h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr s)) hw, s⟩
    · exact ⟨h, ns⟩
  unfold ackStart
  dsimp only
  split
  · exact ⟨init.1.of_kv (finishHandshake_kv _ c), by rw [finishHandshake_state]; exact init.2⟩
  · exact init

theorem retainedData_stamped (t : Tcb) (ack : Int) (u : Tcb) (h : Stamped u) :
    Stamped (retainedData t ack u).1 := by
  unfold retainedData
  split
  · split
    · exact h
    · exact (h.of_kv (by rfl)).receiveData _
  · exact h

theorem completeAck_stamped (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : Stamped t)
    (sync : synchronized t.state = true) : Stamped (completeAck t c p ack).1 := by
  have ns := (synchronized_facts sync).2
  obtain ⟨hs, hss⟩ := ackStart_stamped t c ack h ns
  unfold completeAck
  extract_lets started started' u retained v w
  have hs' : Stamped started' ∧ started'.state ≠ .synSent := by
    simp only [started']
    split
    · have hw := hs.wnd
      exact ⟨hs.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inl rfl)) (offered_lt t p), hss⟩
    · exact ⟨hs, hss⟩
  have hu := receiveAck_stamped started' c p ack hs'.1 hs'.2
  have hr := retainedData_stamped t ack u.1 hu
  have hv : Stamped v.1 := hr.receiveData p
  exact hv.of_kv (acknowledge_kv _ c _)

theorem receiveAccepted_stamped (t : Tcb) (c : Choice) (p : Segment) (h : Stamped t)
    (sync : synchronized t.state = true) : Stamped (receiveAccepted t c p).1 := by
  unfold receiveAccepted
  split
  · exact h
  · split
    · exact h
    · exact h
    all_goals exact completeAck_stamped t c p _ h sync

theorem receiveReset_stamped (t : Tcb) (h : Stamped t) : Stamped (receiveReset t).1 := by
  unfold receiveReset
  repeat' split
  all_goals exact h.listen

theorem receiveSynchronized_stamped (t : Tcb) (c : Choice) (p : Segment) (ce : Bool) (h : Stamped t)
    (sync : synchronized t.state = true) : Stamped (receiveSynchronized t c p ce).1 := by
  have hr : Stamped (updateRecent t p) := h.of_kv (updateRecent_kv t p)
  have rs := updateRecent_state t p
  have reset := receiveReset_stamped t h
  have chal : Stamped (challenge t).1 := h.of_kv (challenge_kv t)
  unfold receiveSynchronized quiet
  dsimp only
  repeat' split
  all_goals first
    | exact h
    | exact reset
    | exact chal
    | exact h.listen
    | exact hr.timeWait
    | exact receiveAccepted_stamped _ c _ (hr.of_kv (by rfl)) (by rw [rs]; exact sync)

theorem startSyn_stamped (t : Tcb) (iss : Int) (passive : Bool) (wnd : t.sndWindow < 2 ^ 30) :
    Stamped (startSyn t iss passive).1 := by
  refine SOk.empty _ rfl (fun _ => rfl) ?_
  simp only [kv, startSyn]
  split <;> omega

/-- SYN-SENT takes an acceptable SYN,ACK (RFC 9293 section 3.10.7.3): SND.UNA
becomes SND.NXT, and the SYN's record, if any, is at or below it. -/
theorem established_stamped {S Y D : Nat} {t v : Tcb} {a : Int} (side : Side S Y D t)
    (h : Stamped t) (sent : t.state = .synSent) (lt : t.sndUna < a) (le : a ≤ t.sndNext)
    (ts : v.tsHistory = t.tsHistory) (una : v.sndUna = a) (nxt : v.sndNext = t.sndNext)
    (fr : v.congestion.fastRecovery = t.congestion.fastRecovery) (ns : v.state ≠ .synSent)
    (wnd : v.sndWindow < 2 ^ 30) : Stamped v := by
  obtain ⟨one, _⟩ := side.synSent sent
  have eq : a = t.sndNext := by omega
  have calm := h.calm (by simp only [kv, decide_eq_true_eq]; exact sent)
  simp only [kv] at calm
  refine ⟨fun x hx above => ?_, Or.inr ⟨?_, ?_⟩, fun s => ?_, wnd⟩
  · simp only [kv] at hx above
    rw [ts] at hx; rw [una] at above
    have := side.tsUpper x hx
    omega
  · simp only [kv]; rw [una, nxt]; exact eq
  · simp only [kv]; rw [fr]; exact calm
  · simp only [kv, decide_eq_true_eq] at s; exact absurd s ns

theorem receiveSegment_stamped {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (ce : Bool) (side : Side S Y D t) (h : Stamped t) :
    Stamped (receiveSegment t c p iss ce).1 := by
  have pw : p.window < 2 ^ 30 := by
    have : p.window < 65536 := p.header.window.toNat_lt
    omega
  have hw := h.wnd
  simp only [kv] at hw
  unfold receiveSegment quiet
  split
  · split
    · exact startSyn_stamped _ iss true pw
    · exact h
  · split
    · exact h
    · exact h
    · split
      · exact h
      split
      · exact h
      split
      · exact startSyn_stamped _ iss true pw
      · exact h
    · rename_i hs
      dsimp only
      split
      · exact h
      rename_i good
      split
      · split
        · exact h.flushed _ (by decide)
        · exact h
      split
      · split
        · refine retransmitHead_stamped _ ?_
          exact h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp))) pw
        · rename_i a heq
          split
          · rename_i lt
            have le : a ≤ t.sndNext := by
              rw [heq] at good
              simp only [Option.any_some, decide_eq_true_eq, not_or, Int.not_le, Int.not_lt] at good
              omega
            have tv := takeTimestampSample_kv { (negotiate t c p) with
              rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
              sndWl1 := p.seq.toNat, retainedSyn := some p } p a
            refine Stamped.receiveData ?_ p
            apply established_stamped side h hs lt le
            all_goals first
              | (rw [finishHandshake_state]; dsimp only; split <;> simp)
              | exact (congrArg KV.ts (finishHandshake_kv _ c)).trans (congrArg KV.ts tv)
              | exact congrArg KV.una (finishHandshake_kv _ c)
              | exact (congrArg KV.nxt (finishHandshake_kv _ c)).trans (congrArg KV.nxt tv)
              | exact (congrArg KV.fr (finishHandshake_kv _ c)).trans (congrArg KV.fr tv)
              | (simp only [finishHandshake_wnd, takeTimestampSample_wnd]; exact pw)
          · exact h
      · exact h
    · rename_i n1 n2 n3 n4
      have sync : synchronized t.state = true := by
        cases hs : t.state <;> simp_all [synchronized]
      exact receiveSynchronized_stamped t c p ce h sync


/-! ## Every event and `step` -/

theorem holdAcks_kv (more : Bool) (r : Tcb × List Effect × Bool) :
    kv (holdAcks more r).1 = kv r.1 := by
  unfold holdAcks; split <;> rfl

theorem abort_stamped (t : Tcb) (h : Stamped t) : Stamped (abort t).1 := by
  unfold abort reject
  split <;> first | exact h | exact h.flushed _ (by decide)

theorem receiveIcmp_stamped (t : Tcb) (e : IcmpError) (h : Stamped t) :
    Stamped (receiveIcmp t e).1 := by
  unfold receiveIcmp
  dsimp only
  repeat' split
  all_goals first | exact h | exact h.flushed _ (by decide)

/-- A queue whose entries keep their positions, every other field of `kv`
kept: `Pending` carries over. -/
theorem Pending.remap {t u : Tcb} {es : List Effect} (h : Pending t es) (f : Sent → Sent)
    (keep : ∀ s, (f s).start = s.start ∧ (f s).length = s.length)
    (ts : u.tsHistory = t.tsHistory) (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext)
    (out : u.outstanding = t.outstanding.map f) (st : u.state = t.state)
    (fr : u.congestion.fastRecovery = t.congestion.fastRecovery) (wnd : u.sndWindow = t.sndWindow) :
    Pending u es := by
  have ends : ∀ x, Ends t.outstanding x → Ends u.outstanding x := by
    intro x e
    rw [out]
    exact ends_map f (fun s => by rw [(keep s).1, (keep s).2]) e
  refine ⟨fun x hx above => ?_, ?_, ?_, ?_⟩
  · simp only [kv] at hx above ⊢
    rw [ts] at hx; rw [una] at above
    exact ends _ (h.keyed x hx above)
  · rcases h.low with hi | q | ⟨raw, m, rst, len, s, hs, lo, hi⟩
    · left; intro x hx; simp only [kv] at hx ⊢; rw [una]; rw [ts] at hx; exact hi x hx
    · right; left; simp only [Quiet, kv] at q ⊢; rw [una, nxt, fr]; exact q
    · right; right
      refine ⟨raw, m, rst, len, f s, by rw [out]; exact List.mem_map_of_mem hs, ?_, ?_⟩
      · unfold segEnd at lo ⊢; rw [nxt, (keep s).1]; exact lo
      · unfold segEnd at hi ⊢; rw [nxt, (keep s).1, (keep s).2]; exact hi
  · simp only [kv, st, fr]; exact h.calm
  · simp only [kv, wnd]; exact h.wnd

theorem stepCore_pending {S Y D : Nat} (t : Tcb) (c : Choice) (e : Event) (side : Side S Y D t)
    (h : Stamped t) : Pending (stepCore t c e).1 (stepCore t c e).2.1 := by
  have hw := h.wnd
  simp only [kv] at hw
  cases e with
  | activeOpen iss broadcastRemote =>
    simp only [stepCore, quiet]
    split
    · exact h.pending _
    split
    · exact (startSyn_stamped t iss false hw).pending _
    · exact h.pending _
  | passiveOpen =>
    simp only [stepCore]
    split
    · refine Stamped.pending ?_ _
      exact h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp))) hw
    · exact h.pending _
  | request syn wait =>
    simp only [stepCore]
    split
    · refine Stamped.pending ?_ _
      exact h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp))) hw
    · exact h.pending _
  | accept iss =>
    simp only [stepCore]
    split
    · rename_i hc
      split
      · rename_i syn hs
        have hl : Side S Y D { t with state := .listen, passive := true, pendingUntil := none } :=
          idleState_side t _ side (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        refine (receiveSegment_stamped _ c syn iss false hl ?_).pending _
        exact h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp))) hw
      · exact (h.flushed _ (by decide)).pending _
    · exact h.pending _
  | reject =>
    simp only [stepCore, quiet]
    split
    · exact (h.flushed _ (by decide)).pending _
    · exact h.pending _
  | write span urgent =>
    simp only [stepCore]
    repeat' split
    all_goals exact (h.of_kv (by rfl)).pending _
  | consumed count =>
    simp only [stepCore, quiet]
    exact (h.of_kv (consume_kv t count)).pending _
  | deliver =>
    simp only [stepCore, quiet]
    exact (h.of_kv (deliver_kv t)).pending _
  | close =>
    simp only [stepCore, quiet]
    split
    · exact h.pending _
    · exact (h.flushed _ (by decide)).pending _
    · exact (h.flushed _ (by decide)).pending _
    · exact (h.flushed _ (by decide)).pending _
    · exact sendFin_pending _ (h.of_kv (by rfl))
    · exact sendFin_pending _ (h.change rfl rfl rfl rfl (Or.inl rfl) (sent_of (Or.inr (by simp))) hw)
    · split
      · exact h.pending _
      · exact sendFin_pending _ (h.of_kv (by rfl))
    all_goals (try split) <;> exact h.pending _
  | reset =>
    simp only [stepCore, quiet]
    exact (abort_stamped t h).pending _
  | segment a iss =>
    simp only [stepCore]
    split
    · refine (Stamped.of_kv ?_ (holdAcks_kv _ _)).pending _
      refine Stamped.of_kv (receiveSegment_stamped (S := S) (Y := Y) (D := D) _ c _ iss a.ce ?side ?st)
        (by rfl)
      case side => split <;> exact side.of_view rfl
      case st => split <;> exact h.of_kv (by rfl)
    · exact (h.of_kv (holdAcks_kv _ _)).pending _
  | finishBatch =>
    simp only [stepCore]
    exact (h.of_kv (holdAcks_kv _ _)).pending _
  | dispatch count =>
    simp only [stepCore, quiet]
    exact dispatch_pending t c count h
  | poll =>
    simp only [stepCore, quiet]
    exact poll_pending t c h
  | icmp err =>
    simp only [stepCore, quiet]
    exact (receiveIcmp_stamped t err h).pending _
  | holdWindow on =>
    simp only [stepCore]
    exact (h.of_kv (by rfl)).pending _
  | probePath mtu =>
    simp only [stepCore]
    by_cases range : (if t.ipv6 then 1280 else 68) ≤ mtu ∧
      mtu ≤ (if t.ipv6 then 65575 else 65535)
    · simp only [range, and_self, ↓reduceIte]
      have d := dispatch_pending _ c (payloadLimit (updatePath t mtu))
        (h.of_kv (updatePath_kv t mtu))
      refine d.remap _ ?_ rfl rfl rfl rfl rfl rfl rfl
      intro s
      split <;> exact ⟨rfl, rfl⟩
    · simp only [range, ↓reduceIte]
      exact h.pending _
  | illegalOptions =>
    simp only [stepCore, quiet]
    split
    · exact (abort_stamped t h).pending _
    · exact h.pending _
  | recover =>
    simp only [stepCore]
    exact ((h.flushed .closed (by decide)).of_kv (by rfl)).pending _
  | _ =>
    simp only [stepCore]
    repeat' split
    all_goals exact (h.of_kv (by rfl)).pending _

/-- `step` keeps `Stamped`. -/
theorem step_stamped {S Y D : Nat} (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (side : Side S Y D t) (h : Stamped t) : Stamped (step t c time e).1 := by
  have h0 : Stamped (advance t time) := h.of_kv (by rfl)
  have s0 : Side S Y D (advance t time) := side.of_view rfl
  unfold step
  dsimp only
  refine finalize_stamped _ c _ _ _ ?_
  split
  · exact h0.pending _
  · exact stepCore_pending _ c e s0 h0

/-! ## The engine and every reachable state -/

/-- The invariant of an engine: its TCB and its saved TIME-WAIT TCB. -/
def EngineStamped (e : Engine) : Prop :=
  Stamped e.tcb ∧ ∀ old, e.previousTimeWait = some old → Stamped old

theorem enqueue_stamped (before : Engine) (result : Tcb × List Effect)
    (ok : EngineStamped before) (h : Stamped result.1) : EngineStamped (enqueue before result) := by
  obtain ⟨tcbEq, prevEq⟩ := TcpSpec.ReceiveReach.enqueue_shape before result
  have saved : ∀ old, TcpSpec.ReceiveReach.savedOf before result = some old → Stamped old := by
    intro old hs
    unfold TcpSpec.ReceiveReach.savedOf at hs
    split at hs
    · cases hs; exact ok.1
    · exact ok.2 old hs
  refine ⟨?_, ?_⟩
  · rw [tcbEq]
    unfold TcpSpec.ReceiveReach.restoredOf
    split
    · cases hs : TcpSpec.ReceiveReach.savedOf before result with
      | none => exact h
      | some old => exact ((saved old hs).of_kv (by rfl)).timeWait
    · exact h
  · intro old hp
    rw [prevEq] at hp
    split at hp
    · exact saved old hp
    · cases hp

theorem timerAdvance_stamped {S Y Q : Nat} {s next : Engine} {target : Tick}
    (run : TimerAdvance s target next) (side : EngineSide S Y Q s) (ok : EngineStamped s) :
    EngineStamped next := by
  cases run with
  | done _ _ _ => exact ⟨ok.1.of_kv (by rfl), ok.2⟩
  | blocked _ _ _ _ _ => exact ⟨ok.1.of_kv (by rfl), ok.2⟩
  | service s next _ c _ _ _ result room =>
    subst result
    exact enqueue_stamped s _ ok (step_stamped s.tcb c target .poll side.1 ok.1)

theorem engineStep_stamped {src : IssSource} {S Y Q : Nat} {s next : Engine} {input : Input}
    {observation : Observation} (step : EngineStep src s input observation next)
    (side : EngineSide S Y Q s) (ok : EngineStamped s) : EngineStamped next := by
  cases step with
  | event e c _ _ _ room => exact enqueue_stamped s _ ok (step_stamped s.tcb c _ e side.1 ok.1)
  | tick _ _ _ timers => exact timerAdvance_stamped timers side ok
  | drainIp => exact ok
  | drainUser => exact ok

theorem initial_stamped (config : Tcb) (recovery : Bool) : Stamped (TcpSpec.initial config recovery) :=
  SOk.empty _ rfl (fun s => by simp [kv, TcpSpec.initial] at s) (by simp [kv, TcpSpec.initial])

/-- E10 in every reachable state of a run with decoded arrivals: the TCB and
the saved TIME-WAIT TCB are `Stamped`. -/
theorem run_stamped {src : IssSource} (r : Run src) (decoded : r.Decoded) (n : Nat) :
    EngineStamped (r.state n) := by
  induction n with
  | zero =>
    obtain ⟨⟨config, recovery, fresh⟩, _, _, _, previous⟩ := r.initial
    refine ⟨?_, fun old h => by rw [previous] at h; cases h⟩
    rw [fresh]
    exact initial_stamped config recovery
  | succ n ih => exact engineStep_stamped (r.follows n) (run_side r decoded n) ih

/-- Spec issue E10, in every reachable state: a timestamp record at or below
SND.UNA exists only while SND.UNA = SND.NXT, and every record above SND.UNA
is the end of a retransmission-queue entry (RFC 7323 section 4, RFC 6298
section 3). These are `Rel.stale` and the left-to-right half of
`SentView.stamps` (`TcpEngineRefines/Rel.lean`). -/
theorem run_stamps {src : IssSource} (r : Run src) (decoded : r.Decoded) (n : Nat) :
    (∀ h ∈ (r.state n).tcb.tsHistory, h.2.2 ≤ (r.state n).tcb.sndUna →
        (r.state n).tcb.sndUna = (r.state n).tcb.sndNext) ∧
      (∀ h ∈ (r.state n).tcb.tsHistory, (r.state n).tcb.sndUna < h.2.2 →
        ∃ s ∈ (r.state n).tcb.outstanding, h.2.2 = s.start + s.length) :=
  ⟨(run_stamped r decoded n).1.stale, (run_stamped r decoded n).1.keyedEnd⟩

#print axioms run_stamps

end TcpSpec.Stamps
