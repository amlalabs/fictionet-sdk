import TcpEngineSpec.SendHandlers
import Mathlib.Data.Int.Interval

/-!
# The send-side invariant through `step`

Continues `SendHandlers`: delivery, keep-alives and the timer poll; the
batching of `holdAcks`; the decoration and history bookkeeping of
`finishEffects` and `finalize`; every event of `stepCore`; and `step`.
-/

namespace TcpSpec.SendReach

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.Scoreboard (optionCells)

/-! ## Delivery, keep-alive and the poll -/

/-- Close `Side ∧ Out` on a literal effect list whose segments the engine
    builds without text or options, the state updating fields the invariant
    does not read. -/
macro "litout" : tactic => `(tactic|
  exact ⟨Side.of_view (by assumption) rfl, by simp,
    by simp [PlainEffect, PlainSeg, acknowledgment, message]⟩)

theorem deliver_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (deliver t).1 ∧ Out (S + 1) 3 (deliver t).2 := by
  unfold deliver
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨h, Out.nil _ _⟩
    | litout

theorem sendKeepAlive_side {S Y D : Nat} (t : Tcb) (c : Choice) (h : Side S Y D t) :
    Side S Y D (sendKeepAlive t c).1 ∧ Out (S + 1) 2 (sendKeepAlive t c).2 := by
  unfold sendKeepAlive
  split
  · exact ⟨flush_side t _ rfl h, Out.others _ (by simp) (by simp)⟩
  · refine ⟨h.of_view rfl, by simp, ?_⟩
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    subst he
    refine ⟨?_, by simp [message], by simp [message]⟩
    simp only [message]
    cases c.keepAliveByte <;> simp

/-- Clearing the SACK scoreboard (RFC 2018 section 5.1, on a timeout). -/
theorem clearSacks_side {S Y D : Nat} (t u : Tcb) (h : Side S Y D t)
    (e : view u = { view t with sacks := [] }) : Side S Y D u := by
  have o : Ok S Y D (view t) := h
  unfold Side
  rw [e]
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone,
    fun s => ⟨(o.synSent s).1, rfl⟩, o.order, o.flight, o.tsNodup, o.tsLen, by simp,
    o.sackHist, o.deferred, o.deferredLen, o.retained⟩

/-- Marking the head entry as sent by the timeout. -/
theorem markHead_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D { t with outstanding := match t.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest } := by
  have room := h.room
  have syns := h.syns
  have fins := h.fins
  have fnone := h.finNone
  have chain := h.chain
  have idle := h.idle
  cases e : t.outstanding with
  | nil => exact h.of_view (by simp only [view, e])
  | cons s rest =>
    rw [e] at room syns fins fnone chain idle
    refine side_out t _ h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only; simp only [dataCells] at room ⊢; omega
    · intro hold; exact chain hold
    · intro hold; cases idle hold
    · dsimp only; rw [synCount_cons] at syns ⊢; exact syns
    · dsimp only; rw [finCount_cons] at fins ⊢; exact fins
    · intro fn; dsimp only; have := fnone fn; rw [finCount_cons] at this ⊢; exact this

theorem poll_side {S Y D : Nat} (t : Tcb) (c : Choice) (h : Side S Y D t) :
    Side S Y D (poll t c).1 ∧ Out (S + 1) 2 (poll t c).2 := by
  have flushOut : Out (S + 1) 2 [Effect.error .timeout, .reset] := Out.others _ (by simp) (by simp)
  delta poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil
  · rw [ite_eq_left h0]
    exact ⟨flush_side t _ rfl h, flushOut⟩
  rw [ite_eq_right h0]
  by_cases h1 : due t.now t.applicationDeadline
  · rw [ite_eq_left h1]
    exact ⟨flush_side t _ rfl h, flushOut⟩
  rw [ite_eq_right h1]
  by_cases h2 : failureReady t ∧ due t.now t.userDeadline
  · rw [ite_eq_left h2]
    exact ⟨flush_side t _ rfl h, flushOut⟩
  rw [ite_eq_right h2]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil
  · rw [ite_eq_left h3]
    exact ⟨flush_side t _ rfl h, Out.others _ (by simp) (by simp)⟩
  rw [ite_eq_right h3]
  by_cases h4 : due t.now t.retransmitAt ∧ t.sndUna < t.sndNext
  · rw [ite_eq_left h4]
    dsimp only
    refine ⟨markHead_side _ (retransmitHead_side _ ?hv).1,
      (retransmitHead_side _ ?hv).2.mono (by omega)⟩
    case hv => exact clearSacks_side t _ h rfl
  rw [ite_eq_right h4]
  by_cases h5 : due t.now t.ackDue
  · rw [ite_eq_left h5]
    exact ⟨h, (Out.ack t).mono (by omega)⟩
  rw [ite_eq_right h5]
  by_cases h6 : persisting t ∧ due t.now t.probeAt
  · rw [ite_eq_left h6]
    have send : sending t = true := by
      have := h6.1
      simp only [persisting, Bool.and_eq_true] at this
      exact this.1.1.1
    have z := zeroWindowProbe_side t h send
    exact ⟨z.1, z.2.mono (by omega)⟩
  rw [ite_eq_right h6]
  by_cases h7 : due t.now t.overrideAt
  · rw [ite_eq_left h7]
    dsimp only
    refine ⟨Side.of_view (dispatch_side _ c _ ?hu).1 rfl, (dispatch_side _ c _ ?hu).2⟩
    case hu => exact h.of_view rfl
  rw [ite_eq_right h7]
  by_cases h8 : keepAliveEligible t ∧ due t.now t.keepAt
  · rw [ite_eq_left h8]
    exact sendKeepAlive_side t c h
  rw [ite_eq_right h8]
  exact ⟨h, Out.nil _ _⟩


/-! ## Batching of acknowledgments -/

theorem Side.widen {S Y D D' : Nat} {t : Tcb} (h : Side S Y D t) (len : t.deferredSegments.length ≤ D') :
    Side S Y D' t := by
  have o : Ok S Y D (view t) := h
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, o.tsNodup, o.tsLen, o.sackRange, o.sackHist, o.deferred, len, o.retained⟩

/-- New deferred segments of a reception batch. -/
theorem deferred_side {S Y D D' : Nat} (t u : Tcb) (d : List Segment) (h : Side S Y D t)
    (e : view u = { view t with deferred := d }) (plain : ∀ p ∈ d, PlainSeg (S + 1) p)
    (len : d.length ≤ D') : Side S Y D' u := by
  have o : Ok S Y D (view t) := h
  unfold Side
  rw [e]
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, o.tsNodup, o.tsLen, o.sackRange, o.sackHist, plain, len, o.retained⟩

theorem filterMap_plain {B : Nat} (es : List Effect) (o : ∀ e ∈ es, PlainEffect B e)
    (f : Effect → Option Segment) (hf : ∀ e p, f e = some p → e = .segment p) :
    (∀ p ∈ es.filterMap f, PlainSeg B p) ∧ (es.filterMap f).length ≤ es.length := by
  refine ⟨fun p hp => ?_, List.length_filterMap_le _ _⟩
  obtain ⟨e, he, fe⟩ := List.mem_filterMap.mp hp
  have := o e he
  rw [hf e p fe] at this
  exact this

theorem holdAcks_side {S Y D k : Nat} (more : Bool) (r : Tcb × List Effect × Bool)
    (h : Side S Y D r.1) (o : Out (S + 1) k r.2.1) :
    Side S Y (D + k) (holdAcks more r).1 ∧ Out (S + 1) (k + D) (holdAcks more r).2.1 := by
  have fm := filterMap_plain r.2.1 o.2 (fun
    | .segment s => if s.ack.isSome && !s.rst && !bareAck (.segment s) then some s else none
    | _ => none) (by
      intro e p fe
      cases e <;> simp_all)
  unfold holdAcks
  dsimp only
  split
  · refine ⟨deferred_side r.1 _ _ h rfl ?_ ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with e | e
      · exact h.deferred p e
      · exact fm.1 p e
    · rw [List.length_append]
      exact Nat.add_le_add h.deferredLen ((List.length_filterMap_le _ _).trans o.1)
    · refine ⟨(List.length_filter_le _ _).trans (by have := o.1; omega), fun e he => ?_⟩
      exact o.2 e (List.mem_of_mem_filter he)
  · refine ⟨deferred_side r.1 _ [] h rfl (by simp) (by simp), ?_, ?_⟩
    · rw [List.length_append, List.length_map]; have := h.deferredLen; have := o.1; omega
    · intro e he
      rcases List.mem_append.mp he with e1 | e1
      · obtain ⟨s, hs, es⟩ := List.mem_map.mp e1
        subst es
        exact h.deferred s hs
      · exact o.2 e e1

/-! ## Decoration and history -/

/-- The SACK blocks carried by a list of options. -/
def sackCount : List TcpOption → Nat
  | [] => 0
  | .sack bs :: rest => bs.length + sackCount rest
  | _ :: rest => sackCount rest

theorem sackCount_append (a b : List TcpOption) :
    sackCount (a ++ b) = sackCount a + sackCount b := by
  induction a with
  | nil => simp [sackCount]
  | cons o rest ih => cases o <;> (simp only [List.cons_append, sackCount, ih]; try omega)

theorem sackCount_filter (f : TcpOption → Bool) (os : List TcpOption) :
    sackCount (os.filter f) ≤ sackCount os := by
  induction os with
  | nil => simp [sackCount]
  | cons o rest ih =>
    simp only [List.filter_cons]
    split <;> cases o <;> simp only [sackCount] <;> omega

theorem sackCount_plain (os : List TcpOption) (h : os.all plainOpt = true) : sackCount os = 0 := by
  induction os with
  | nil => rfl
  | cons o rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases o <;> simp_all [sackCount, plainOpt]

theorem flatMap_sack {α : Type} (g : TcpOption → List α)
    (hg : ∀ o, (g o).length ≤ sackCount [o]) (os : List TcpOption) :
    (os.flatMap g).length ≤ sackCount os := by
  induction os with
  | nil => simp
  | cons o rest ih =>
    simp only [List.flatMap_cons, List.length_append]
    have := hg o
    have e : sackCount (o :: rest) = sackCount [o] + sackCount rest := by
      rw [← sackCount_append]; rfl
    omega

theorem reportBlocks_length (t : Tcb) (w : Bool) : (reportBlocks t w).length ≤ 4 := by
  unfold reportBlocks
  split
  · simp
  · dsimp only
    refine (List.length_take_le _ _).trans ?_
    exact (Nat.min_le_right _ _).trans (by split <;> omega)

theorem decorate_sack (before t : Tcb) (p : Segment) :
    sackCount (decorate before t p).options ≤ sackCount p.options + 4 := by
  have rb := reportBlocks_length t
  unfold decorate
  dsimp only
  split_ifs <;>
    (try simp only [sackCount_append, sackCount, List.length_map, Nat.add_zero]) <;>
    first
      | omega
      | exact (sackCount_filter _ _).trans (Nat.le_add_right _ _)
      | exact Nat.add_le_add_left (rb _) _
      | exact Nat.add_le_add (sackCount_filter _ _) (rb _)


/-- Distinct positions in `(a, b]` number at most `b - a`. -/
theorem nodup_window (l : List Int) (a b : Int) (nd : l.Nodup) (hin : ∀ x ∈ l, a < x ∧ x ≤ b) :
    l.length ≤ (b - a).toNat := by
  rw [← List.toFinset_card_of_nodup nd, ← Int.card_Ioc]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset] at hx
  simp only [Finset.mem_Ioc]
  exact hin x hx

/-- The timestamp history after `finishEffects` records one more segment:
    its ends are distinct and lie in the flight, so they number at most
    the flight. -/
theorem history_insert {S : Nat} (hist new : List (UInt32 × Tick × Int)) (E una nxt : Int)
    (nd : (hist.map (fun h => h.2.2)).Nodup) (hnew : ∀ x ∈ new, x.2.2 = E)
    (one : new.length ≤ 1) (fl : (nxt - una).toNat ≤ S + 2) :
    (((new ++ hist.filter (fun h => h.2.2 != E)).filter
        (fun h => decide (una < h.2.2 ∧ h.2.2 ≤ nxt))).map (fun h => h.2.2)).Nodup ∧
      ((new ++ hist.filter (fun h => h.2.2 != E)).filter
        (fun h => decide (una < h.2.2 ∧ h.2.2 ≤ nxt))).length ≤ S + 2 := by
  have ndAll : ((new ++ hist.filter (fun h => h.2.2 != E)).map (fun h => h.2.2)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, nodup_filter_map _ _ _ nd, ?_⟩
    · match new, one with
      | [], _ => simp
      | [x], _ => simp
    · intro a ha b hb
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, ey⟩ := List.mem_map.mp hb
      have e1 := hnew x hx
      have e2 := (List.mem_filter.mp hy).2
      simp only [bne_iff_ne, ne_eq] at e2
      intro eq
      subst ex ey
      exact e2 (eq.symm.trans e1)
  have nd' := nodup_filter_map (fun h : UInt32 × Tick × Int => h.2.2)
    (fun h => decide (una < h.2.2 ∧ h.2.2 ≤ nxt)) _ ndAll
  refine ⟨nd', ?_⟩
  have := nodup_window _ una nxt nd' (by
    intro x hx
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp hx
    have := (List.mem_filter.mp hy).2
    simp only [decide_eq_true_eq] at this
    rw [← ey]; exact this)
  rw [List.length_map] at this
  omega

/-- A new history and reported-block record. -/
theorem hist_side {S Y D : Nat} (t u : Tcb) (T : List (UInt32 × Tick × Int))
    (K : List (Int × Int)) (h : Side S Y D t)
    (e : view u = { view t with ts := T, sackHist := K })
    (nd : (T.map (fun h => h.2.2)).Nodup) (len : T.length ≤ S + 2) (k : K.length ≤ 4) :
    Side S Y D u := by
  have o : Ok S Y D (view t) := h
  unfold Side
  rw [e]
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, nd, len, o.sackRange, k, o.deferred, o.deferredLen, o.retained⟩

theorem foldl_mem_keeps {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α)
    (step : ∀ b a, a ∈ l → P b → P (f b a)) (init : β) (start : P init) :
    P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact start
  | cons a rest ih =>
    exact ih (fun b x hx => step b x (List.mem_cons_of_mem a hx)) (f init a)
      (step init a (List.mem_cons_self) start)


/-- The state `finishEffects` decorates a segment against. -/
def wire (before a : Tcb) (raw : Segment) : Tcb :=
  if raw.rst && !holdsSequence a.state then
    { a with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
  else a

/-- The timestamp send history after `finishEffects` records `p`. -/
def histAfter (a : Tcb) (p : Segment) : List (UInt32 × Tick × Int) :=
  if p.rst || segmentLength p = 0 then a.tsHistory else
    (p.timestamps.toList.map (fun v => (v.1, a.now, liftSeq a.sndNext p.seq + segmentLength p)) ++
      a.tsHistory.filter (fun h => h.2.2 != liftSeq a.sndNext p.seq + segmentLength p)).filter
      (fun h => decide (a.sndUna < h.2.2 ∧ h.2.2 ≤ a.sndNext))

/-- The reported-block record after `finishEffects` sends `p`. -/
def sacksAfter (a : Tcb) (p : Segment) : List (Int × Int) :=
  if !p.rst && !p.syn && p.ack.isSome then
    p.options.flatMap (fun
      | .sack blocks => blocks.map (fun b => (liftSeq a.rcvNext b.left, liftSeq a.rcvNext b.right))
      | _ => [])
  else a.sackHistory

theorem histAfter_ok {S Y D : Nat} (a : Tcb) (p : Segment) (h : Side S Y D a) :
    ((histAfter a p).map (fun h => h.2.2)).Nodup ∧ (histAfter a p).length ≤ S + 2 := by
  unfold histAfter
  split
  · exact ⟨h.tsNodup, h.tsLen⟩
  · refine history_insert _ _ _ _ _ h.tsNodup ?_ (by cases p.timestamps <;> simp) h.flight
    intro x hx
    obtain ⟨v, _, e⟩ := List.mem_map.mp hx
    rw [← e]

theorem sacksAfter_ok {S Y D : Nat} (before a : Tcb) (raw : Segment) (h : Side S Y D a)
    (plain : PlainSeg (S + 1) raw) :
    (sacksAfter a (decorate before (wire before a raw) raw)).length ≤ 4 := by
  unfold sacksAfter
  split
  · refine (flatMap_sack _ ?_ _).trans ?_
    · intro o; cases o <;> simp [sackCount]
    · have := decorate_sack before (wire before a raw) raw
      rw [sackCount_plain _ plain.2.2] at this
      omega
  · exact h.sackHist

theorem finishEffects_side {S Y D : Nat} (before t : Tcb) (effects : List Effect)
    (h : Side S Y D t) (plain : ∀ e ∈ effects, PlainEffect (S + 1) e) :
    Side S Y D (finishEffects before t effects).1 := by
  unfold finishEffects
  dsimp only
  have plain' : ∀ e ∈ (if effects.any (fun
      | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
      | _ => false) then effects.filter (fun e => !bareAck e) else effects),
      PlainEffect (S + 1) e := by
    split
    · exact fun e he => plain e (List.mem_of_mem_filter he)
    · exact plain
  apply foldl_mem_keeps (fun acc : Tcb × List Effect => Side S Y D acc.1) _ _ _ _ h
  intro acc eff mem hacc
  cases eff with
  | segment raw =>
    have hraw : PlainSeg (S + 1) raw := plain' _ mem
    have ha := histAfter_ok acc.1 (decorate before (wire before acc.1 raw) raw) hacc
    exact hist_side acc.1 _ (histAfter acc.1 (decorate before (wire before acc.1 raw) raw))
      (sacksAfter acc.1 (decorate before (wire before acc.1 raw) raw)) hacc rfl ha.1 ha.2
      (sacksAfter_ok before acc.1 raw hacc hraw)
  | _ => exact hacc

end TcpSpec.SendReach
