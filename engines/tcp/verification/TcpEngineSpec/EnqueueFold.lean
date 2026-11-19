import TcpEngineSpec.Capacity
import TcpEngineSpec.Room

/-!
# `enqueue` after `finalize` as one fold (the Fable audit of 2026-11-18, fork S item 5)

The spec decorates and records every effect (`finishEffects`, inside
`finalize`), sets the timers, and then queues the effects (`enqueue`) with
the settings of the TCB after the step. The Rust does it in one loop
(`rules::finish_effects`): each effect is decorated, recorded and queued
before the next, with the settings of the TCB in the middle of the loop,
and the timers come after.

`enqueue_finishEffects` is that one loop: `enqueue`'s queues are those of
one fold over the effects `finishEffects` takes (after the piggyback
filter), where each step decorates and records the effect (`enqFinishStep`)
and queues what it produced (`queueStep`) with the settings of the TCB at
that point of the fold. It holds because `queueStep` reads only the fields
in `Tcb.QueueSame`, which neither the rest of the fold
(`finishStep_queueSame`) nor the timers (`finalize_queueSame`) change.
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

/-- `enqueue`'s step for one effect, with the TCB settings of `q`. -/
def queueStep (before : Engine) (q : Tcb) (out : Engine) (effect : Effect) : Engine :=
  match effect with
  | .segment p =>
    let p := { p with header := { p.header with
      srcPort := before.pair.localSocket.port, dstPort := before.pair.remoteSocket.port } }
    let packet : Outgoing := {
      pair := before.pair, segment := p,
      diffserv := q.diffserv, ttl := q.ttl, sourceRoute := q.sourceRoute,
      dontFragment := true,
      pathMtuLimit := ((q.outstanding.find? (fun s => wireSeq s.start == p.seq)).bind
        (fun s => s.probeMtu)).getD q.pathMtu,
      ecn := if q.ecnActive && newData before.tcb q p then 2 else 0 }
    { out with ipQueue := out.ipQueue ++ [.send packet] }
  | .negativeAdvice => { out with ipQueue := out.ipQueue ++ [.negativeAdvice before.pair] }
  | .pathDiscovery => { out with ipQueue := out.ipQueue ++ [.discoverPath before.pair] }
  | .pathAck ack => { out with ipQueue := out.ipQueue ++ [.pathAck before.pair ack] }
  | other => { out with userQueue := out.userQueue ++ [other] }

/-- The effects `finishEffects` folds over: every bare ACK dropped when a
segment carries an ACK with text, SYN or FIN (RFC 9293 section 3.10.7.4). -/
def enqFinishInput (effects : List Effect) : List Effect :=
  let piggyback := effects.any (fun
    | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
    | _ => false)
  if piggyback then effects.filter (fun e => !bareAck e) else effects

/-- `finishEffects`'s step for one effect: decorate and record a segment,
pass any other effect on. -/
def enqFinishStep (before : Tcb) (acc : Tcb × List Effect) (effect : Effect) : Tcb × List Effect :=
  match effect with
  | .segment raw =>
    let wireState := if raw.rst && !holdsSequence acc.1.state then
        { acc.1 with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
      else acc.1
    let p := decorate before wireState raw
    let ack := p.ack.map (liftSeq acc.1.rcvNext)
    let ts := p.timestamps
    let right := ack.map (fun a => a + ((p.window * 2 ^
      (if p.syn then 0 else acc.1.receiveScale) : Nat) : Int))
    let next := { acc.1 with
      lastAckSent := if p.rst then acc.1.lastAckSent else ack.getD acc.1.lastAckSent,
      maxRcvRight := if p.rst then acc.1.maxRcvRight else
        max acc.1.maxRcvRight (right.getD acc.1.maxRcvRight),
      tsHistory := if p.rst || segmentLength p = 0 then acc.1.tsHistory else
        match entryEnd acc.1 (liftSeq acc.1.sndNext p.seq + segmentLength p) with
        | none => acc.1.tsHistory
        | some key =>
          (ts.toList.map (fun v => (v.1, acc.1.now, key)) ++
            acc.1.tsHistory.filter (fun h => h.2.2 != key)).filter
            (fun h => decide (acc.1.sndUna < h.2.2)),
      tsLastSent := if ts.isSome then timestamp acc.1 else acc.1.tsLastSent,
      tsClockStart := if ts.isSome && timestamp acc.1 != acc.1.tsLastSent then
        liftSeq acc.1.sndNext p.seq else acc.1.tsClockStart,
      sackHistory := if !p.rst && !p.syn && p.ack.isSome then
        p.options.flatMap (fun
          | .sack blocks => blocks.map (fun b =>
            (liftSeq acc.1.rcvNext b.left, liftSeq acc.1.rcvNext b.right))
          | _ => []) else acc.1.sackHistory,
      cwrPending := acc.1.cwrPending && !p.header.flags.cwr }
    (next, acc.2 ++ [.segment p])
  | other => (acc.1, acc.2 ++ [other])

theorem finishEffects_eq (before t : Tcb) (effects : List Effect) :
    finishEffects before t effects = (enqFinishInput effects).foldl (enqFinishStep before) (t, []) := rfl

/-- The step decorates and records one effect and produces exactly one. -/
def finishOne (before t : Tcb) (effect : Effect) : Tcb × Effect :=
  ((enqFinishStep before (t, []) effect).1, ((enqFinishStep before (t, []) effect).2.headD effect))

theorem finishStep_one (before : Tcb) (acc : Tcb × List Effect) (effect : Effect) :
    enqFinishStep before acc effect =
      ((finishOne before acc.1 effect).1, acc.2 ++ [(finishOne before acc.1 effect).2]) := by
  cases effect <;> rfl

/-- The one loop: decorate and record each effect, then queue what it
produced with the settings of the TCB at that point. -/
def fuseStep (before : Tcb) (E : Engine) (acc : Tcb × Engine) (effect : Effect) : Tcb × Engine :=
  ((finishOne before acc.1 effect).1,
    queueStep E acc.1 acc.2 (finishOne before acc.1 effect).2)

/-- The settings `queueStep` reads of the TCB. -/
def Tcb.QueueSame (t u : Tcb) : Prop :=
  u.diffserv = t.diffserv ∧ u.ttl = t.ttl ∧ u.sourceRoute = t.sourceRoute ∧
    u.outstanding = t.outstanding ∧ u.pathMtu = t.pathMtu ∧ u.ecnActive = t.ecnActive

theorem Tcb.QueueSame.refl (t : Tcb) : t.QueueSame t := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Tcb.QueueSame.trans {t u v : Tcb} (a : t.QueueSame u) (b : u.QueueSame v) :
    t.QueueSame v :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩

theorem Tcb.QueueSame.symm {t u : Tcb} (a : t.QueueSame u) : u.QueueSame t :=
  ⟨a.1.symm, a.2.1.symm, a.2.2.1.symm, a.2.2.2.1.symm, a.2.2.2.2.1.symm, a.2.2.2.2.2.symm⟩

/-- `queueStep` reads only the settings in `Tcb.QueueSame`. -/
theorem queueStep_congr (E : Engine) {q q' : Tcb} (h : q.QueueSame q') (out : Engine)
    (effect : Effect) : queueStep E q' out effect = queueStep E q out effect := by
  obtain ⟨d, l, r, o, m, n⟩ := h
  unfold queueStep newData
  rw [d, l, r, o, m, n]

/-- Decorating and recording an effect changes none of those settings. -/
theorem finishStep_queueSame (before : Tcb) (acc : Tcb × List Effect) (effect : Effect) :
    acc.1.QueueSame (enqFinishStep before acc effect).1 := by
  cases effect <;> exact Tcb.QueueSame.refl _

theorem finishOne_queueSame (before t : Tcb) (effect : Effect) :
    t.QueueSame (finishOne before t effect).1 :=
  finishStep_queueSame before (t, []) effect

/-- Neither does the whole of `finishEffects`. -/
theorem finishEffects_queueSame (before t : Tcb) (effects : List Effect) :
    t.QueueSame (finishEffects before t effects).1 := by
  rw [finishEffects_eq]
  apply foldl_keeps (fun acc : Tcb × List Effect => t.QueueSame acc.1)
  · intro acc effect kept
    exact kept.trans (finishStep_queueSame before acc effect)
  · exact Tcb.QueueSame.refl t

/-- Nor does the rest of `finalize`, which sets timers and counters: the
TCB after the step has the settings of the TCB the event left. -/
theorem finalize_queueSame (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) : after.QueueSame (finalize before c refresh after effects).1 := by
  unfold finalize
  dsimp only
  exact finishEffects_queueSame _ _ _

/-- The general fusion: a fold that appends one item per element, followed
by a fold over what it appended, is one fold. -/
theorem foldl_fuse {α σ γ ε : Type} (f : σ → α → σ × γ) (g : ε → γ → ε) :
    ∀ (l : List α) (s : σ) (pre : List γ) (e : ε),
      (l.foldl (fun (acc : σ × List γ) a => ((f acc.1 a).1, acc.2 ++ [(f acc.1 a).2])) (s, pre)).2.foldl
          g e =
        (l.foldl (fun (acc : σ × ε) a => ((f acc.1 a).1, g acc.2 (f acc.1 a).2)) (s, pre.foldl g e)).2
  | [], _, _, _ => rfl
  | a :: rest, s, pre, e => by
    simp only [List.foldl_cons]
    rw [foldl_fuse f g rest]
    simp [List.foldl_append]

theorem foldl_fuse_fst {α σ γ ε : Type} (f : σ → α → σ × γ) (g : ε → γ → ε) :
    ∀ (l : List α) (s : σ) (pre : List γ) (e : ε),
      (l.foldl (fun (acc : σ × List γ) a => ((f acc.1 a).1, acc.2 ++ [(f acc.1 a).2])) (s, pre)).1 =
        (l.foldl (fun (acc : σ × ε) a => ((f acc.1 a).1, g acc.2 (f acc.1 a).2)) (s, e)).1
  | [], _, _, _ => rfl
  | a :: rest, s, pre, e => by
    simp only [List.foldl_cons]
    exact foldl_fuse_fst f g rest _ _ _

/-- With `queueStep` reading the settings of any TCB that has those of the
fold's start, the queue fold is the fold whose step reads the TCB in the
middle of the fold. -/
theorem fuse_congr (before : Tcb) (E : Engine) (q : Tcb) :
    ∀ (l : List Effect) (t : Tcb) (e : Engine), t.QueueSame q →
      l.foldl (fun (acc : Tcb × Engine) a =>
          ((finishOne before acc.1 a).1, queueStep E q acc.2 (finishOne before acc.1 a).2)) (t, e) =
        l.foldl (fuseStep before E) (t, e)
  | [], _, _, _ => rfl
  | a :: rest, t, e, h => by
    simp only [List.foldl_cons]
    have hs : fuseStep before E (t, e) a =
        ((finishOne before t a).1, queueStep E q e (finishOne before t a).2) := by
      unfold fuseStep
      rw [queueStep_congr E h]
    rw [hs]
    exact fuse_congr before E q rest _ _ ((finishOne_queueSame before t a).symm.trans h)


/-- Queue folds from engines with the same queues end with the same queues. -/
theorem queueStep_queues (E : Engine) (q : Tcb) :
    ∀ (l : List Effect) (e e' : Engine), e.ipQueue = e'.ipQueue → e.userQueue = e'.userQueue →
      (l.foldl (queueStep E q) e).ipQueue = (l.foldl (queueStep E q) e').ipQueue ∧
        (l.foldl (queueStep E q) e).userQueue = (l.foldl (queueStep E q) e').userQueue
  | [], _, _, hi, hu => ⟨hi, hu⟩
  | a :: rest, e, e', hi, hu => by
    simp only [List.foldl_cons]
    apply queueStep_queues E q rest
    · unfold queueStep
      split <;> simp [hi]
    · unfold queueStep
      split <;> simp [hu]

/-- With no TIME-WAIT TCB saved, `enqueue` queues as the queue fold from
the engine's queues does. -/
theorem enqueue_fold_queues (E : Engine) (q : Tcb) (es : List Effect)
    (clear : E.previousTimeWait = none) :
    (enqueue E (q, es)).ipQueue = (es.foldl (queueStep E q) E).ipQueue ∧
      (enqueue E (q, es)).userQueue = (es.foldl (queueStep E q) E).userQueue := by
  unfold enqueue
  dsimp only
  rw [clear]
  by_cases h2 : E.tcb.state = .synReceived ∧ q.state = .listen
  · have h1 : ¬ (E.tcb.state = .timeWait ∧ q.state = .synReceived) := by
      rintro ⟨a, -⟩
      rw [h2.1] at a
      cases a
    rw [ite_eq_left h2, ite_eq_right h1]
    exact queueStep_queues E q es _ E rfl rfl
  · rw [ite_eq_right h2]
    exact queueStep_queues E q es _ E rfl rfl

/-- `enqueue` of a `finishEffects` result, with no TIME-WAIT TCB saved:
the TCB is `q`, and the queues are those of one fold over the effects
`finishEffects` takes (`enqFinishInput`) that decorates, records and queues
each in turn, reading the settings of the TCB at that point
(`rules::finish_effects`). `q` is the TCB after the step: it has the
settings of the TCB `finishEffects` started from (`finalize_queueSame`). -/
theorem enqueue_finishEffects (E : Engine) (before t q : Tcb) (effects : List Effect)
    (clear : E.previousTimeWait = none) (same : t.QueueSame q) :
    (enqueue E (q, (finishEffects before t effects).2)).tcb = q ∧
      (enqueue E (q, (finishEffects before t effects).2)).ipQueue =
        ((enqFinishInput effects).foldl (fuseStep before E) (t, E)).2.ipQueue ∧
      (enqueue E (q, (finishEffects before t effects).2)).userQueue =
        ((enqFinishInput effects).foldl (fuseStep before E) (t, E)).2.userQueue := by
  have step : enqFinishStep before = (fun (acc : Tcb × List Effect) a =>
      ((finishOne before acc.1 a).1, acc.2 ++ [(finishOne before acc.1 a).2])) := by
    funext acc a
    exact finishStep_one before acc a
  have fuse := foldl_fuse (finishOne before) (queueStep E q) (enqFinishInput effects) t [] E
  rw [← step, ← finishEffects_eq, List.foldl_nil,
    fuse_congr before E q (enqFinishInput effects) t E same] at fuse
  obtain ⟨qi, qu⟩ := enqueue_fold_queues E q (finishEffects before t effects).2 clear
  exact ⟨enqueue_tcb_clear E _ clear, qi.trans (by rw [fuse]), qu.trans (by rw [fuse])⟩

/-- The TCB `finalize` hands `finishEffects`: the event's, with the
congestion-reduction marks set (RFC 3168 section 6.1.2). -/
def finalizeStart (before after : Tcb) : Tcb :=
  let reduced := after.ecnActive && decide (after.congestion.cwnd < before.congestion.cwnd)
  { after with
    cwrPending := after.cwrPending || reduced,
    congestionEnd := if reduced then max after.sndNext after.congestionEnd else after.congestionEnd }

/-- The effects `finalize` hands `finishEffects`: the event's, then the
negative advice and the delivery problem (RFC 9293 section 3.8.3). -/
def finalizeInput (before after : Tcb) (effects : List Effect) : List Effect :=
  let count := (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let oldCount := (before.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let advice := resent before after && decide (after.r1 ≤ count)
  effects ++ (if advice then [.negativeAdvice] else []) ++
    (if advice && decide (oldCount < after.r1) && after.reportDelivery then [.deliveryProblem] else [])

theorem finalize_finishEffects (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).2 =
      (finishEffects before (finalizeStart before after) (finalizeInput before after effects)).2 :=
  rfl

/-- `finalize` runs `finishEffects` from `finalizeStart`, which has the
settings of the TCB the event left; the TCB after the step has them too. -/
theorem finalize_shape (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    after.QueueSame (finalizeStart before after) ∧
      (finalizeStart before after).QueueSame (finalize before c refresh after effects).1 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (finishEffects_queueSame before (finalizeStart before after)
      (finalizeInput before after effects)).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `enqueue` after `finalize`, with no TIME-WAIT TCB saved, as one fold
over the effects `finishEffects` takes, from the TCB it starts from: the
Rust's advice, then its `finish_effects` loop. -/
theorem enqueue_finalize (E : Engine) (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (clear : E.previousTimeWait = none) :
    let fused := (enqFinishInput (finalizeInput before after effects)).foldl (fuseStep before E)
      (finalizeStart before after, E)
    (enqueue E (finalize before c refresh after effects)).tcb =
        (finalize before c refresh after effects).1 ∧
      (enqueue E (finalize before c refresh after effects)).ipQueue = fused.2.ipQueue ∧
      (enqueue E (finalize before c refresh after effects)).userQueue = fused.2.userQueue := by
  intro fused
  have e : finalize before c refresh after effects =
      ((finalize before c refresh after effects).1,
        (finishEffects before (finalizeStart before after) (finalizeInput before after effects)).2) :=
    Prod.ext rfl (finalize_finishEffects before c refresh after effects)
  rw [e]
  exact enqueue_finishEffects E before _ _ _ clear (finalize_shape before c refresh after effects).2

#print axioms finishEffects_queueSame
#print axioms finalize_shape
#print axioms finalize_queueSame
#print axioms enqueue_fold_queues
#print axioms enqueue_finishEffects
#print axioms enqueue_finalize

end TcpSpec
