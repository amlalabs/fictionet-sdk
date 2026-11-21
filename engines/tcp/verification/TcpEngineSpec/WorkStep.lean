import TcpEngineSpec.WorkRecv

/-!
# Work of one call of `stepCore` (check 5)

Same unit model as `WorkSend`. Each event's count charges every walk any of
its branches makes. `ipOptionOctets` is the IP layer's function of the source
route and counts as one unit: its work belongs to the IP layer.
-/

namespace TcpSpec.Work

set_option autoImplicit false

open TcpSpec.SendReach
open TcpSpec.Scoreboard (optionCells)

/-- What an event brings in beyond one unit: the octets of a write. -/
def eventCells : Event → Nat
  | .write span _ => span.bytes.length
  | _ => 0

/-- `retryDuration`'s calls for an RTO ceiling (`retryDurationWork_le`). -/
def retrySteps : Option Tick → Nat
  | none => 2
  | some cap => Nat.log2 (max 60000 cap / 1000) + 4

theorem retry_le (r : Rtt) (n : Nat) : retryDurationWork r n ≤ retrySteps r.ceiling := by
  have := retryDurationWork_le r n
  unfold retrySteps
  cases h : r.ceiling <;> rw [h] at this <;> exact this

/-- `holdAcks`: the `filterMap`, `any` and `filter` over the effects; the
    `map` over the deferred segments and the append. -/
def holdAcksWork (r : Tcb × List Effect × Bool) : Nat :=
  3 * (r.2.1.length + 1) + 2 * (r.1.deferredSegments.length + 1) + 4

/-- The state `stepCore` hands to `receiveSegment` for an arrival. -/
def routedOf (t : Tcb) (a : Arrival) : Tcb :=
  let routed := if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
    { t with sourceRoute := a.returnRoute } else t
  updatePath routed routed.pathMtu

/-- The state `stepCore` hands to `receiveSegment` for an accepted SYN. -/
def acceptedOf (t : Tcb) : Tcb := { t with state := .listen, passive := true, pendingUntil := none }

def stepCoreWork (t : Tcb) (c : Choice) : Event → Nat
  | .accept _ => 10 + (if t.state = .pending then match t.retainedSyn with
      | some syn => receiveSegmentWork (acceptedOf t) c syn false
      | none => 0 else 0)
  | .reject => 2 * (retainedCells t.retainedSyn + 1) + 10
  | .write span _ => 3 * (t.unsent.length + 1) + 3 * (span.bytes.length + 1) + 10
  | .consumed _ => 6 * (t.ready.length + 1) + 2 * (t.held.length + 1) + payloadLimitWork t + 10
  | .deliver => 10
  | .close => sendFinWork t + 2 * (retainedCells t.retainedSyn + 1) + 10
  | .reset => 2 * (retainedCells t.retainedSyn + 1) + 10
  | .segment a iss =>
      (a.segment.options.length + 1) + receiveSegmentWork (routedOf t a) c a.segment a.ce +
        3 * ((receiveSegment (routedOf t a) c a.segment iss a.ce).2.1.length + 2) +
        2 * ((receiveSegment (routedOf t a) c a.segment iss a.ce).1.deferredSegments.length + 1) + 16
  | .finishBatch => holdAcksWork (t, [], false)
  | .dispatch _ => dispatchWork t
  | .poll => pollWork t
  | .setThresholds r1 _ => retryDurationWork t.rtt r1 + 4
  | .setSynTimeout _ => retryDurationWork t.rtt t.r1 + 4
  | .holdWindow _ => 2 * (t.ready.length + t.held.length + 2) + payloadLimitWork t + 10
  | .status => t.ready.length + t.unsent.length + 2
  | .urgentStatus => t.ready.length + 2
  | .probePath mtu => dispatchWork (updatePath t mtu) + payloadLimitWork (updatePath t mtu) +
      ((dispatch (updatePath t mtu) c (payloadLimit (updatePath t mtu))).1.outstanding.length + 1)
  | _ => 10


theorem defer_le {C S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    t.deferredSegments.length ≤ bnd C S Y D := by
  have := h.deferredLen
  have : D ≤ D * (S + 4) := Nat.le_mul_of_pos_right D (by omega)
  unfold bnd sizeBound; omega

theorem routedOf_fine {C S Y D : Nat} (t : Tcb) (a : Arrival) (h : Fine C S Y D t) :
    Fine C S Y D (routedOf t a) := by
  unfold routedOf
  dsimp only
  split
  · exact h.next (h.1.of_view rfl)
      (((ReceiveReach.Keeps.refl t).via rfl rfl rfl rfl rfl).trans (ReceiveReach.updatePath_keeps _ _))
  · exact h.next (h.1.of_view rfl) (ReceiveReach.updatePath_keeps _ _)

theorem stepCoreWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (e : Event)
    (h : Fine C S Y D t) (fits : EventFits Y e) :
    stepCoreWork t c e ≤ 1100 * sq (bnd C S Y D) + 3 * eventCells e + retrySteps t.rtt.ceiling := by
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have sz := h.size
  have parts := size_parts t
  have rc : retainedCells t.retainedSyn ≤ size t := by unfold size; omega
  cases e with
  | accept iss =>
    simp only [stepCoreWork]
    split
    · rename_i hc
      split
      · rename_i syn hs
        have hl : Side S Y D (acceptedOf t) :=
          idleState_side t _ h.1 (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have := receiveSegmentWork_le (acceptedOf t) c syn false
          (h.next hl ((ReceiveReach.Keeps.refl t).via rfl rfl rfl rfl rfl)) (h.1.retained syn hs)
        omega
      · omega
    · omega
  | reject => simp only [stepCoreWork]; omega
  | write span urgent => simp only [stepCoreWork, eventCells]; omega
  | consumed count =>
    have := payload_sq t sz
    simp only [stepCoreWork]; omega
  | deliver => simp only [stepCoreWork]; omega
  | close =>
    have := sendFinWork_le t sz
    simp only [stepCoreWork]; omega
  | reset => simp only [stepCoreWork]; omega
  | segment a iss =>
    have hr := routedOf_fine t a h
    have rs := receiveSegment_side _ c a.segment iss a.ce hr.1 fits
    have w := receiveSegmentWork_le _ c a.segment a.ce hr fits
    have dl := defer_le (C := C) _ rs.1
    have el := rs.2.1
    have ol := optionsLength_le a.segment
    have yb : Y ≤ bnd C S Y D := by unfold bnd; omega
    have w2 : receiveSegmentWork (routedOf t a) c a.segment a.ce ≤ 800 * sq (bnd C S Y D) := w
    have dl2 : (receiveSegment (routedOf t a) c a.segment iss a.ce).1.deferredSegments.length ≤ bnd C S Y D := dl
    have yf : a.segment.data.length + optionCells a.segment ≤ Y := fits
    simp only [stepCoreWork]; omega
  | finishBatch =>
    have := defer_le (C := C) t h.1
    simp only [stepCoreWork, holdAcksWork, List.length_nil]; omega
  | dispatch count =>
    have := dispatchWork_le t sz
    simp only [stepCoreWork]; omega
  | poll =>
    have := pollWork_le t sz
    simp only [stepCoreWork]; omega
  | setThresholds r1 r2 =>
    have := retry_le t.rtt r1
    simp only [stepCoreWork]; omega
  | setSynTimeout d =>
    have := retry_le t.rtt t.r1
    simp only [stepCoreWork]; omega
  | holdWindow on =>
    have := payload_sq t sz
    simp only [stepCoreWork]; omega
  | status => simp only [stepCoreWork]; omega
  | urgentStatus => simp only [stepCoreWork]; omega
  | probePath mtu =>
    have hu : Fine C S Y D (updatePath t mtu) := h.next (h.1.of_view rfl) (ReceiveReach.updatePath_keeps _ _)
    have hd : Fine C S Y D (dispatch (updatePath t mtu) c (payloadLimit (updatePath t mtu))).1 :=
      hu.next (dispatch_side _ c _ hu.1).1 (ReceiveReach.dispatch_keeps _ c _)
    have := dispatchWork_le _ hu.size
    have := payload_sq _ hu.size
    have := (size_parts _).2.2.1.trans hd.size
    simp only [stepCoreWork]; omega
  | _ => simp only [stepCoreWork]; omega


/-! ## Output: `decorate`, `finishEffects`, `finalize` -/

/-- `decorate`: the timestamp filter and two option appends (the arrival's
    options, at most two more); `reportBlocks` and the map over its at most
    four blocks; `newData` (the text's emptiness and a walk of the queue). -/
def decorateWork (t : Tcb) (p : Segment) : Nat :=
  3 * (p.options.length + 3) + reportBlocksWork t (!p.data.isEmpty) + 5 +
    (t.outstanding.length + 1) + 10

theorem decorate_options (before t : Tcb) (p : Segment) :
    (decorate before t p).options.length ≤ p.options.length + 2 := by
  unfold decorate
  dsimp only
  have f : ∀ (l : List TcpOption) (q : TcpOption → Bool), (l.filter q).length ≤ l.length :=
    fun l q => List.length_filter_le q l
  repeat' split
  all_goals (try simp only [List.length_append, List.length_cons, List.length_nil])
  all_goals first
    | omega
    | exact Nat.add_le_add_right (Nat.add_le_add_right (f _ _) _) _
    | exact Nat.le_trans (Nat.add_le_add_right (f _ _) _) (by omega)

theorem decorate_data (before t : Tcb) (p : Segment) : (decorate before t p).data = p.data := by
  unfold decorate; dsimp only; split <;> rfl

/-- The fold `finishEffects` runs, as written there. -/
def finishFold (before : Tcb) (acc : Tcb × List Effect) (effect : Effect) : Tcb × List Effect :=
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

/-- The effects `finishEffects` folds over. -/
def piggyback (effects : List Effect) : List Effect :=
  if effects.any (fun
    | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
    | _ => false) then effects.filter (fun e => !bareAck e) else effects

theorem finishEffects_fold (before t : Tcb) (effects : List Effect) :
    finishEffects before t effects = (piggyback effects).foldl (finishFold before) (t, []) := rfl

/-- One step of the fold: `decorate`; the text walks of `segmentLength`
    (twice); `entryEnd` (a walk of the queue); the history `filter` twice,
    the `map` of at most one timestamp and the append; the option walks of
    `timestamps` and the SACK `flatMap` over the decorated options (at most
    four blocks each); the append to the output so far. -/
def effectWork (before : Tcb) (acc : Tcb × List Effect) : Effect → Nat
  | .segment raw =>
    let a := if raw.rst && !holdsSequence acc.1.state then
        { acc.1 with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
      else acc.1
    decorateWork a raw + 2 * (raw.data.length + 3) + (acc.1.outstanding.length + 1) +
      3 * (acc.1.tsHistory.length + 2) + 6 * (raw.options.length + 3) + (acc.2.length + 1) + 20
  | _ => acc.2.length + 2

def finishEffectsW (before t : Tcb) (effects : List Effect) : (Tcb × List Effect) × Nat :=
  let r := (piggyback effects).foldl
    (fun (acc : (Tcb × List Effect) × Nat) e =>
      (finishFold before acc.1 e, acc.2 + effectWork before acc.1 e)) ((t, []), 0)
  (r.1, r.2 + 2 * (effects.length + 1) + 2)

theorem finishEffectsW_result (before t : Tcb) (effects : List Effect) :
    (finishEffectsW before t effects).1 = finishEffects before t effects := by
  unfold finishEffectsW
  rw [finishEffects_fold]
  exact foldl_counted (finishFold before) _ (fun _ _ => rfl) _ ((t, []), 0)

theorem finishFold_fine {C S Y D : Nat} (before : Tcb) (acc : Tcb × List Effect) (e : Effect)
    (h : Fine C S Y D acc.1) (plain : PlainEffect (S + 1) e) :
    Fine C S Y D (finishFold before acc e).1 := by
  cases e with
  | segment raw =>
    have ha := histAfter_ok acc.1 (decorate before (wire before acc.1 raw) raw) h.1
    exact h.next (hist_side acc.1 _ (histAfter acc.1 (decorate before (wire before acc.1 raw) raw))
      (sacksAfter acc.1 (decorate before (wire before acc.1 raw) raw)) h.1 rfl ha.1 ha.2.1
      ha.2.2 (sacksAfter_ok before acc.1 raw h.1 plain))
      ((ReceiveReach.Keeps.refl _).via rfl rfl rfl rfl rfl)
  | _ => exact h

theorem reportBlocks_sq {B : Nat} (t : Tcb) (w : Bool) (h : size t ≤ B) :
    reportBlocksWork t w ≤ 20 * sq B := by
  have p := reportBlocksWork_le t w
  have parts := (size_parts t).1
  have : (t.held.length + t.sackHistory.length + 2) * (t.held.length + t.sackHistory.length + 2) ≤
      sq B := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem effectWork_le {C S Y D : Nat} (before : Tcb) (acc : Tcb × List Effect) (e : Effect)
    (h : Fine C S Y D acc.1) (plain : PlainEffect (S + 1) e) :
    effectWork before acc e ≤ 40 * sq (bnd C S Y D) + acc.2.length := by
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have sz := h.size
  have parts := size_parts acc.1
  have sb : S + 1 ≤ bnd C S Y D := by unfold bnd sizeBound; omega
  have b18 : 18 ≤ bnd C S Y D := by unfold bnd sizeBound; omega
  cases e with
  | segment raw =>
    have pl : PlainSeg (S + 1) raw := plain
    have hw : size (wire before acc.1 raw) ≤ bnd C S Y D := by
      unfold wire; split
      · exact sz
      · exact sz
    have rb := reportBlocks_sq (wire before acc.1 raw) (!raw.data.isEmpty) hw
    have ow := (size_parts (wire before acc.1 raw)).2.2.1
    unfold effectWork decorateWork
    dsimp only
    unfold PlainSeg at pl
    change decorateWork (wire before acc.1 raw) raw + _ + _ + _ + _ + _ + _ ≤ _
    unfold decorateWork
    omega
  | _ => simp only [effectWork]; omega


theorem finishFold_length (before : Tcb) (acc : Tcb × List Effect) (e : Effect) :
    (finishFold before acc e).2.length = acc.2.length + 1 := by
  cases e <;> simp [finishFold]

/-- The counted fold: invariants kept, output grown by one per effect, and
    each effect charged at most `40 * sq B` plus the output so far. -/
theorem finishFoldW_le {C S Y D : Nat} (before : Tcb) (L : Nat) (es : List Effect) :
    ∀ (init : (Tcb × List Effect) × Nat), Fine C S Y D init.1.1 →
      (∀ e ∈ es, PlainEffect (S + 1) e) → init.1.2.length + es.length ≤ L →
      let r := es.foldl (fun (acc : (Tcb × List Effect) × Nat) e =>
        (finishFold before acc.1 e, acc.2 + effectWork before acc.1 e)) init
      Fine C S Y D r.1.1 ∧ r.1.2.length = init.1.2.length + es.length ∧
        r.2 ≤ init.2 + es.length * (40 * sq (bnd C S Y D) + L) := by
  induction es with
  | nil => intro init h _ _; exact ⟨h, by simp, by simp⟩
  | cons e rest ih =>
    intro init h plain len
    simp only [List.foldl_cons]
    have pe := plain e List.mem_cons_self
    have w := effectWork_le before init.1 e h pe
    have fl := finishFold_length before init.1 e
    have := ih (finishFold before init.1 e, init.2 + effectWork before init.1 e)
      (finishFold_fine before init.1 e h pe) (fun x hx => plain x (List.mem_cons_of_mem e hx))
      (by simp only [List.length_cons] at len; dsimp only; omega)
    dsimp only at this ⊢
    simp only [List.length_cons]
    refine ⟨this.1, by omega, ?_⟩
    have m : (rest.length + 1) * (40 * sq (bnd C S Y D) + L) =
        rest.length * (40 * sq (bnd C S Y D) + L) + (40 * sq (bnd C S Y D) + L) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons] at len
    omega

theorem piggyback_sub (effects : List Effect) : ∀ e ∈ piggyback effects, e ∈ effects := by
  intro e he
  unfold piggyback at he
  split at he
  · exact List.mem_of_mem_filter he
  · exact he

theorem piggyback_length (effects : List Effect) : (piggyback effects).length ≤ effects.length := by
  unfold piggyback; split
  · exact List.length_filter_le _ _
  · exact Nat.le_refl _

theorem finishEffectsW_le {C S Y D : Nat} (before t : Tcb) (effects : List Effect)
    (h : Fine C S Y D t) (plain : ∀ e ∈ effects, PlainEffect (S + 1) e) :
    Fine C S Y D (finishEffectsW before t effects).1.1 ∧
      (finishEffectsW before t effects).1.2.length ≤ effects.length ∧
      (finishEffectsW before t effects).2 ≤
        (effects.length + 1) * (40 * sq (bnd C S Y D) + effects.length + 2) := by
  have pl := piggyback_length effects
  have r := finishFoldW_le before effects.length (piggyback effects) ((t, []), 0) h
    (fun e he => plain e (piggyback_sub effects e he)) (by simp only [List.length_nil]; omega)
  unfold finishEffectsW
  dsimp only at r ⊢
  simp only [List.length_nil, Nat.zero_add] at r
  refine ⟨r.1, by omega, ?_⟩
  have m1 := Nat.mul_le_mul_right (40 * sq (bnd C S Y D) + effects.length) pl
  have m2 : (effects.length + 1) * (40 * sq (bnd C S Y D) + effects.length + 2) =
      effects.length * (40 * sq (bnd C S Y D) + effects.length) + 2 * effects.length +
        (40 * sq (bnd C S Y D) + effects.length + 2) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add effects.length _ 2]; omega
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  omega

/-- `finalize`'s output list before `finishEffects`. -/
def adviceOf (before after : Tcb) (effects : List Effect) : List Effect :=
  let count := (after.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let oldCount := (before.outstanding.head?.map (fun s => s.transmissions - 1)).getD 0
  let advice := resent before after && decide (after.r1 ≤ count)
  effects ++ (if advice then [.negativeAdvice] else []) ++
    (if advice && decide (oldCount < after.r1) && after.reportDelivery then [.deliveryProblem] else [])

/-- `finalize`'s state before `finishEffects`. -/
def markedOf (before after : Tcb) : Tcb :=
  let reduced := after.ecnActive && decide (after.congestion.cwnd < before.congestion.cwnd)
  { after with
    cwrPending := after.cwrPending || reduced,
    congestionEnd := if reduced then max after.sndNext after.congestionEnd else after.congestionEnd }

/-- `finalize`: the two appends of the advice; `finishEffects`; the
    `carriesAck` walk of its output; `payloadLimit` of its state; the rest
    reads heads of lists and scalars. -/
def finalizeWork (before after : Tcb) (effects : List Effect) : Nat :=
  let d := finishEffectsW before (markedOf before after) (adviceOf before after effects)
  2 * (effects.length + 2) + d.2 + (d.1.2.length + 1) + payloadLimitWork d.1.1 + 20

def finalizeW (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb) (effects : List Effect) :
    (Tcb × List Effect) × Nat :=
  (finalize before c refresh after effects, finalizeWork before after effects)

theorem finalizeW_result (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalizeW before c refresh after effects).1 = finalize before c refresh after effects := rfl

/-- `finalize` runs `finishEffects` on `markedOf` and `adviceOf`. -/
theorem finalize_finish (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) :
    (finalize before c refresh after effects).2 =
      (finishEffects before (markedOf before after) (adviceOf before after effects)).2 := rfl

theorem adviceOf_out {B k : Nat} (before after : Tcb) (effects : List Effect) (o : Out B k effects) :
    Out B (k + 2) (adviceOf before after effects) := by
  unfold adviceOf
  dsimp only
  refine Out.mono (Out.append (Out.append o (n := 1) ?_) (n := 1) ?_) (by omega)
  · split
    · exact Out.others _ (by simp) (by simp)
    · exact Out.nil _ _
  · split
    · exact Out.others _ (by simp) (by simp)
    · exact Out.nil _ _

theorem finalizeWork_le {C S Y D k : Nat} (before after : Tcb) (effects : List Effect)
    (h : Fine C S Y D after) (o : Out (S + 1) k effects) :
    finalizeWork before after effects ≤ (k + 3) * (40 * sq (bnd C S Y D) + k + 4) + 3 * k + 60 +
      22 * sq (bnd C S Y D) := by
  have hm : Fine C S Y D (markedOf before after) :=
    h.next (h.1.of_view rfl) ((ReceiveReach.Keeps.refl _).via rfl rfl rfl rfl rfl)
  have oa := adviceOf_out before after effects o
  have al := oa.1
  have f := finishEffectsW_le before (markedOf before after) (adviceOf before after effects) hm oa.2
  obtain ⟨f1, f2, f3⟩ := f
  have pl := payload_sq _ f1.size
  have m := Nat.mul_le_mul (show (adviceOf before after effects).length + 1 ≤ k + 3 by omega)
    (show 40 * sq (bnd C S Y D) + (adviceOf before after effects).length + 2 ≤
      40 * sq (bnd C S Y D) + k + 4 by omega)
  have el := o.1
  unfold finalizeWork
  dsimp only
  omega


/-! ## The whole `step` -/

/-- `step`: the quiet-time test, `stepCore` unless it is blocked, and
    `finalize`. -/
def stepWork (t : Tcb) (c : Choice) (time : Tick) (e : Event) : Nat :=
  let t0 := advance t time
  let r := if quietBlocked t0 e then (t0, [], false) else stepCore t0 c e
  (if quietBlocked t0 e then 1 else stepCoreWork t0 c e) + finalizeWork t0 r.1 r.2.1 + 5

def stepW (t : Tcb) (c : Choice) (time : Tick) (e : Event) : (Tcb × List Effect) × Nat :=
  (step t c time e, stepWork t c time e)

theorem stepW_result (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    (stepW t c time e).1 = step t c time e := rfl

/-- `stepCore`'s and `finalize`'s count, exactly as `step` runs them. -/
theorem stepWork_parts (t : Tcb) (c : Choice) (time : Tick) (e : Event) :
    (stepW t c time e).2 =
      (if quietBlocked (advance t time) e then 1 else stepCoreWork (advance t time) c e) +
        (finalizeW (advance t time) c
          (if quietBlocked (advance t time) e then (advance t time, [], false)
            else stepCore (advance t time) c e).2.2
          (if quietBlocked (advance t time) e then (advance t time, [], false)
            else stepCore (advance t time) c e).1
          (if quietBlocked (advance t time) e then (advance t time, [], false)
            else stepCore (advance t time) c e).2.1).2 + 5 := rfl

/-- The bound of one `step`, from a TCB with buffers `C` and `S`, retained
    arrivals of at most `Y` cells, at most `D` deferred segments and RTO
    ceiling `ceiling`, for an event of `cells` written octets. -/
def stepBound (C S Y D cells : Nat) (ceiling : Option Tick) : Nat :=
  1122 * sq (bnd C S Y (D + 12)) + 3 * cells + retrySteps ceiling +
    (D + 15) * (40 * sq (bnd C S Y (D + 12)) + D + 16) + 3 * (D + 12) + 66

theorem bnd_mono {C S Y D D' : Nat} (le : D ≤ D') : bnd C S Y D ≤ bnd C S Y D' := by
  unfold bnd sizeBound
  have := Nat.mul_le_mul_right (S + 4) le
  omega

theorem sq_mono {a b : Nat} (le : a ≤ b) : sq a ≤ sq b :=
  Nat.mul_le_mul (by omega) (by omega)

theorem stepWork_le {C S Y D : Nat} (t : Tcb) (c : Choice) (time : Tick) (e : Event)
    (h : Fine C S Y D t) (fits : EventFits Y e) :
    stepWork t c time e ≤ stepBound C S Y D (eventCells e) t.rtt.ceiling := by
  have h0 : Fine C S Y D (advance t time) :=
    h.next (advance_side t time h.1) ((ReceiveReach.Keeps.refl t).via rfl rfl rfl rfl rfl)
  have core : Fine C S Y (D + 12) (if quietBlocked (advance t time) e then
      (advance t time, [], false) else stepCore (advance t time) c e).1 ∧
      Out (S + 1) (12 + D) (if quietBlocked (advance t time) e then
        (advance t time, [], false) else stepCore (advance t time) c e).2.1 := by
    split
    · exact ⟨⟨h0.1.widen (by have := h0.1.deferredLen; omega), h0.2⟩, Out.nil _ _⟩
    · have s := stepCore_side _ c e h0.1 fits
      exact ⟨⟨s.1, (ReceiveReach.stepCore_keeps _ c e).1.trans h0.2.1,
        (ReceiveReach.stepCore_keeps _ c e).fits h0.2.2.1,
        (ReceiveReach.stepCore_keeps _ c e).2.2.1 h0.2.2.2⟩, s.2⟩
  have f := finalizeWork_le (advance t time) _ _ core.1 core.2
  have sc := stepCoreWork_le (advance t time) c e h0 fits
  have mono := sq_mono (bnd_mono (C := C) (S := S) (Y := Y) (show D ≤ D + 12 by omega))
  have lin := lin_sq (B := bnd C S Y D) (le_refl _)
  have rc : (advance t time).rtt.ceiling = t.rtt.ceiling := rfl
  rw [rc] at sc
  unfold stepWork stepBound
  dsimp only
  have k1 : 12 + D + 3 = D + 15 := by omega
  have k2 : 40 * sq (bnd C S Y (D + 12)) + (12 + D) + 4 = 40 * sq (bnd C S Y (D + 12)) + D + 16 := by
    omega
  rw [k1, k2] at f
  have s1 : (if quietBlocked (advance t time) e = true then 1 else stepCoreWork (advance t time) c e) ≤
      1100 * sq (bnd C S Y D) + 3 * eventCells e + retrySteps t.rtt.ceiling + 1 := by
    split <;> omega
  omega

end TcpSpec.Work
