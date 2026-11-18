import TcpEngineSpec.SendSide

/-!
# Every receive, acknowledgment and timer handler keeps `Side`

Continues `SendSide`: the handlers of `step` above the send primitives keep
the send-side invariant and emit plain effects, with their output counts.
-/

namespace TcpSpec.SendReach

set_option autoImplicit false
set_option pp.structureInstances false

open TcpSpec.Scoreboard (optionCells)

/-- `Side` for a handler result whose invariant fields are unchanged. -/
macro "vrfl" : tactic => `(tactic| (unfold view; rfl))

/-- A view equality through every branch of a handler that updates only
    fields the invariant does not read. -/
macro "vbranches" : tactic => `(tactic| ((try dsimp only); repeat' split) <;> rfl)

theorem Out.ack {B : Nat} (t : Tcb) : Out B 1 [acknowledgment t] :=
  Out.single (acknowledgment_plain t)

theorem Out.others {B k : Nat} (es : List Effect) (len : es.length ≤ k)
    (none : ∀ e ∈ es, ∀ p, e ≠ .segment p) : Out B k es :=
  ⟨len, fun e he => plain_other (none e he)⟩

/-- Close an output obligation on a literal list of non-segment effects or
    acknowledgments. -/
macro "olit" : tactic => `(tactic| first
  | exact Out.nil _ _
  | exact Out.ack _
  | (refine Out.others _ (by simp) ?_; intro e he p; simp at he; rcases he with h | h | h | h <;> simp [h])
  | (refine Out.others _ (by simp) ?_; intro e he p; simp at he; subst he; simp))

/-! ## Handlers that touch no field of the invariant -/

theorem updateRecent_view (t : Tcb) (p : Segment) : view (updateRecent t p) = view t := by
  unfold updateRecent; vbranches

theorem takeSample_view (t : Tcb) (ack : Int) : view (takeSample t ack) = view t := by
  unfold takeSample; vbranches

theorem takeTimestampSample_view (t : Tcb) (p : Segment) (ack : Int) :
    view (takeTimestampSample t p ack) = view t := by
  unfold takeTimestampSample
  split
  · rfl
  split
  · exact takeSample_view t ack
  split
  · exact takeSample_view t ack
  split
  · exact takeSample_view t ack
  · rfl

theorem takeTimestampSample_state (t : Tcb) (p : Segment) (ack : Int) :
    (takeTimestampSample t p ack).state = t.state := by
  have := congrArg SV.holds (takeTimestampSample_view t p ack)
  unfold takeTimestampSample
  split
  · rfl
  split
  · unfold takeSample; vbranches
  split
  · unfold takeSample; vbranches
  split
  · unfold takeSample; vbranches
  · rfl

theorem finishHandshake_view (t : Tcb) (c : Choice) : view (finishHandshake t c) = view t := by
  unfold finishHandshake; vbranches

theorem finishHandshake_state (t : Tcb) (c : Choice) : (finishHandshake t c).state = t.state := by
  unfold finishHandshake; vbranches

theorem ackWindow_view (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    view (ackWindow t p ack u) = view u := by
  unfold ackWindow; vbranches

theorem ackWindow_state (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).state = u.state := by
  unfold ackWindow; vbranches

theorem reactEcn_view (before after : Tcb) (p : Segment) :
    view (reactEcn before after p) = view after := by
  unfold reactEcn; vbranches

theorem reactEcn_state (before after : Tcb) (p : Segment) :
    (reactEcn before after p).state = after.state := by
  unfold reactEcn; vbranches

/-- Close `Side ∧ Out` for a branch that updates only fields the invariant
    does not read and emits no segment or a bare acknowledgment. -/
macro "leafout" : tactic => `(tactic| first
  | exact ⟨Side.of_view (by assumption) rfl, Out.nil _ _⟩
  | exact ⟨Side.of_view (by assumption) rfl, Out.ack _⟩
  | exact ⟨Side.of_view (by assumption) rfl, Out.others _ (by simp) (by simp)⟩)

theorem challenge_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (challenge t).1 ∧ Out (S + 1) 1 (challenge t).2 := by
  unfold challenge
  dsimp only
  repeat' split
  all_goals leafout

theorem acknowledge_side {S Y D : Nat} (t : Tcb) (c : Choice) (need : AckNeed) (h : Side S Y D t) :
    Side S Y D (acknowledge t c need).1 ∧ Out (S + 1) 1 (acknowledge t c need).2 := by
  unfold acknowledge
  repeat' split
  all_goals leafout

theorem receiveReset_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (receiveReset t).1 ∧ Out (S + 1) 2 (receiveReset t).2 := by
  unfold receiveReset
  repeat' split
  all_goals first
    | exact ⟨returnToListen_side t h, Out.nil _ _⟩
    | exact ⟨flush_side t _ rfl h, Out.others _ (by simp) (by simp)⟩

theorem receiveIcmp_side {S Y D : Nat} (t : Tcb) (e : IcmpError) (h : Side S Y D t) :
    Side S Y D (receiveIcmp t e).1 ∧ Out (S + 1) 3 (receiveIcmp t e).2 := by
  unfold receiveIcmp
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨h, Out.nil _ _⟩
    | exact ⟨h, Out.others _ (by simp) (by simp)⟩
    | exact ⟨flush_side t _ rfl h, Out.others _ (by simp) (by simp)⟩

theorem updatePath_view (t : Tcb) (mtu : Nat) : view (updatePath t mtu) = view t := rfl

theorem negotiate_view (t : Tcb) (c : Choice) (p : Segment) : view (negotiate t c p) = view t := rfl


/-- A change of state that keeps whether sequence space is held and does
    not enter SYN-SENT, with the invariant's other fields as they were. -/
theorem samestate_side {S Y D : Nat} (t u : Tcb) (h : Side S Y D t)
    (hold : holdsSequence u.state = holdsSequence t.state)
    (sent : u.state = .synSent → t.state = .synSent)
    (cap : u.sendCapacity = t.sendCapacity) (unsent : u.unsent = t.unsent)
    (out : u.outstanding = t.outstanding) (una : u.sndUna = t.sndUna) (nxt : u.sndNext = t.sndNext)
    (finSeq : u.finSeq = t.finSeq) (ts : u.tsHistory = t.tsHistory)
    (sacks : u.peerSacks = t.peerSacks) (hist : u.sackHistory = t.sackHistory)
    (deferred : u.deferredSegments = t.deferredSegments) (retained : u.retainedSyn = t.retainedSyn) :
    Side S Y D u :=
  Side.make (cap.trans h.capacity) (by rw [unsent, out]; exact h.room)
    (fun e => by rw [out, una, nxt]; exact h.chain (hold ▸ e))
    (fun e => by rw [out]; exact h.idle (hold ▸ e))
    (by rw [out]; exact h.syns) (by rw [out]; exact h.fins)
    (fun e => by rw [out]; exact h.finNone (finSeq ▸ e))
    (fun e => by rw [una, nxt, sacks]; exact h.synSent (sent e))
    (by rw [una, nxt]; exact h.order) (by rw [una, nxt]; exact h.flight)
    (by rw [ts]; exact h.tsNodup) (by rw [ts]; exact h.tsLen)
    (by rw [ts, nxt]; exact h.tsUpper)
    (by rw [sacks, una, nxt]; exact h.sackRange) (by rw [hist]; exact h.sackHist)
    (by rw [deferred]; exact h.deferred) (by rw [deferred]; exact h.deferredLen) (by rw [retained]; exact h.retained)

/-! ## Receive text, urgent data and FIN -/

theorem receiveUrgent_view (t : Tcb) (p : Segment) : view (receiveUrgent t p).1 = view t := by
  unfold receiveUrgent; vbranches

theorem receiveUrgent_side {S Y D : Nat} (t : Tcb) (p : Segment) (h : Side S Y D t) :
    Side S Y D (receiveUrgent t p).1 := h.of_view (receiveUrgent_view t p)

theorem receiveUrgent_out {B : Nat} (t : Tcb) (p : Segment) : Out B 1 (receiveUrgent t p).2 := by
  unfold receiveUrgent
  dsimp only
  repeat' split
  all_goals first | exact Out.nil _ _ | exact Out.others _ (by simp) (by simp)

theorem receiveText_view (t : Tcb) (p : Segment) : view (receiveText t p).1 = view t := by
  unfold receiveText; vbranches

theorem receiveText_side {S Y D : Nat} (t : Tcb) (p : Segment) (h : Side S Y D t) :
    Side S Y D (receiveText t p).1 := h.of_view (receiveText_view t p)

theorem settleFin_side {S Y D : Nat} (u : Tcb) (h : Side S Y D u) : Side S Y D (settleFin u) := by
  unfold settleFin
  split
  · rename_i e
    exact enterTimeWait_side u (by rw [e]; rfl) h
  · exact h

theorem takeFin_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) : Side S Y D (takeFin t) := by
  have mid : Side S Y D { t with
      peerFin := true, heldFin := none, rcvNext := t.rcvNext + 1, rcvWindow := t.rcvWindow - 1,
      state := match t.state with
        | .established => .closeWait
        | .finWaitOne => .closing
        | .finWaitTwo => .timeWait
        | state => state } := by
    refine samestate_side t _ h ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · dsimp only; cases t.state <;> simp [holdsSequence]
    · dsimp only; cases t.state <;> simp
  unfold takeFin
  exact settleFin_side _ mid

theorem receiveFin_side {S Y D : Nat} (t : Tcb) (p : Segment) (h : Side S Y D t) :
    Side S Y D (receiveFin t p).1 ∧ Out (S + 1) 1 (receiveFin t p).2.1 := by
  have tf := takeFin_side t h
  unfold receiveFin
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨tf.of_view rfl, Out.others _ (by simp) (by simp)⟩
    | exact ⟨h, Out.nil _ _⟩
    | exact ⟨enterTimeWait_side t (by simp_all [holdsSequence]) h, Out.nil _ _⟩


theorem primeFin_view (t : Tcb) (p : Segment) (u : Tcb) :
    view (Work.primeFin t p u).1 = view u := by
  unfold Work.primeFin; split <;> rfl

theorem receiveData_side {S Y D : Nat} (t : Tcb) (p : Segment) (h : Side S Y D t) :
    Side S Y D (receiveData t p).1 ∧ Out (S + 1) 2 (receiveData t p).2.1 := by
  rw [← Work.receiveDataW_result]
  unfold Work.receiveDataW
  dsimp only
  rw [Work.receiveTextW_result]
  have hp : Side S Y D (Work.primeFin t p (receiveUrgent t p).1).1 :=
    (receiveUrgent_side t p h).of_view (primeFin_view t p _)
  have hw := receiveFin_side _ p (receiveText_side _ p hp)
  exact ⟨hw.1, Out.append (receiveUrgent_out t p) hw.2⟩

theorem retainedData_side {S Y D : Nat} (t : Tcb) (ack : Int) (u : Tcb) (h : Side S Y D u) :
    Side S Y D (retainedData t ack u).1 ∧ Out (S + 1) 2 (retainedData t ack u).2.1 := by
  unfold retainedData
  split
  · split
    · exact ⟨h, Out.nil _ _⟩
    · refine receiveData_side _ _ ?_
      refine Side.make h.capacity h.room h.chain h.idle h.syns h.fins h.finNone h.synSent
        h.order h.flight h.tsNodup h.tsLen h.tsUpper h.sackRange h.sackHist h.deferred h.deferredLen ?_
      intro q e; cases e
  · exact ⟨h, Out.nil _ _⟩


/-! ## Acknowledgment -/

/-- Fields of `ackAdvance` through every branch. -/
macro "ackfield" : tactic => `(tactic|
  (unfold ackAdvance; dsimp only; repeat' split) <;> first
    | rfl
    | exact congrArg SV.cap (takeTimestampSample_view _ _ _)
    | exact congrArg SV.unsent (takeTimestampSample_view _ _ _)
    | exact congrArg SV.nxt (takeTimestampSample_view _ _ _)
    | exact congrArg SV.finSeq (takeTimestampSample_view _ _ _)
    | exact congrArg SV.sackHist (takeTimestampSample_view _ _ _)
    | exact congrArg SV.deferred (takeTimestampSample_view _ _ _)
    | exact congrArg SV.retained (takeTimestampSample_view _ _ _)
    | exact takeTimestampSample_state _ _ _
    | (exfalso; contradiction))

section
variable (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
theorem ackAdvance_st : (ackAdvance t c p ack).state = t.state := by ackfield
theorem ackAdvance_cap : (ackAdvance t c p ack).sendCapacity = t.sendCapacity := by ackfield
theorem ackAdvance_uns : (ackAdvance t c p ack).unsent = t.unsent := by ackfield
theorem ackAdvance_nxt : (ackAdvance t c p ack).sndNext = t.sndNext := by ackfield
theorem ackAdvance_fs : (ackAdvance t c p ack).finSeq = t.finSeq := by ackfield
theorem ackAdvance_hist : (ackAdvance t c p ack).sackHistory = t.sackHistory := by ackfield
theorem ackAdvance_df : (ackAdvance t c p ack).deferredSegments = t.deferredSegments := by ackfield
theorem ackAdvance_rt : (ackAdvance t c p ack).retainedSyn = t.retainedSyn := by ackfield

variable {t c p ack}
theorem ackAdvance_una (adv : t.sndUna < ack ∧ ack ≤ t.sndNext) :
    (ackAdvance t c p ack).sndUna = ack := by ackfield
theorem ackAdvance_out (adv : t.sndUna < ack ∧ ack ≤ t.sndNext) :
    (ackAdvance t c p ack).outstanding = cut ack t.outstanding := by ackfield
theorem ackAdvance_ts (adv : t.sndUna < ack ∧ ack ≤ t.sndNext) :
    (ackAdvance t c p ack).tsHistory = t.tsHistory.filter (fun h => decide (ack < h.2.2)) := by
  ackfield
theorem ackAdvance_una' (adv : ¬(t.sndUna < ack ∧ ack ≤ t.sndNext)) :
    (ackAdvance t c p ack).sndUna = t.sndUna := by ackfield
theorem ackAdvance_out' (adv : ¬(t.sndUna < ack ∧ ack ≤ t.sndNext)) :
    (ackAdvance t c p ack).outstanding = t.outstanding := by ackfield
theorem ackAdvance_ts' (adv : ¬(t.sndUna < ack ∧ ack ≤ t.sndNext)) :
    (ackAdvance t c p ack).tsHistory = t.tsHistory := by ackfield
end

theorem nodup_filter_map {α β : Type} (f : α → β) (q : α → Bool) (l : List α)
    (h : (l.map f).Nodup) : ((l.filter q).map f).Nodup :=
  h.sublist ((List.filter_sublist).map f)

theorem ackAdvance_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Side S Y D t) (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    Side S Y D (ackAdvance t c p ack) := by
  have st := ackAdvance_st t c p ack
  have cap := ackAdvance_cap t c p ack
  have uns := ackAdvance_uns t c p ack
  have nxt := ackAdvance_nxt t c p ack
  have fs := ackAdvance_fs t c p ack
  have hist := ackAdvance_hist t c p ack
  have df := ackAdvance_df t c p ack
  have rt := ackAdvance_rt t c p ack
  have range := Scoreboard.ackAdvance_range t c p ack
  have room := h.room
  have syns := h.syns
  have fins := h.fins
  by_cases adv : t.sndUna < ack ∧ ack ≤ t.sndNext
  · have una := ackAdvance_una (c := c) (p := p) adv
    have out := ackAdvance_out (c := c) (p := p) adv
    have ts := ackAdvance_ts (c := c) (p := p) adv
    have chain := chain_cut _ _ ack _ (h.chain holds) (by omega) adv.2
    have dc := cut_data ack t.outstanding
    have sc := cut_syn ack t.outstanding
    have fc := cut_fin ack t.outstanding
    have fl := flight_of chain (S := S) (unsent := t.unsent) (by omega) (by omega) (by omega)
    refine Side.make (cap.trans h.capacity) (by rw [uns, out]; omega)
      (fun _ => by rw [una, nxt, out]; exact chain)
      (fun e => by rw [st, holds] at e; cases e) (by rw [out]; omega) (by rw [out]; omega)
      (fun e => by rw [out]; have := h.finNone (fs ▸ e); omega) (fun e => absurd (st ▸ e) notSent)
      (by rw [una, nxt]; exact fl.1) (by rw [una, nxt]; exact fl.2)
      (by rw [ts]; exact nodup_filter_map _ _ _ h.tsNodup)
      (by rw [ts]; exact (List.length_filter_le _ _).trans h.tsLen)
      (by rw [ts, nxt]; exact fun x hx => h.tsUpper x (List.mem_of_mem_filter hx)) range
      (by rw [hist]; exact h.sackHist) (by rw [df]; exact h.deferred) (by rw [df]; exact h.deferredLen) (by rw [rt]; exact h.retained)
  · have una := ackAdvance_una' (c := c) (p := p) adv
    have out := ackAdvance_out' (c := c) (p := p) adv
    have ts := ackAdvance_ts' (c := c) (p := p) adv
    refine Side.make (cap.trans h.capacity) (by rw [uns, out]; exact h.room)
      (fun _ => by rw [una, nxt, out]; exact h.chain holds) (fun e => by rw [st, holds] at e; cases e)
      (by rw [out]; exact h.syns) (by rw [out]; exact h.fins)
      (fun e => by rw [out]; exact h.finNone (fs ▸ e)) (fun e => absurd (st ▸ e) notSent)
      (by rw [una, nxt]; exact h.order) (by rw [una, nxt]; exact h.flight)
      (by rw [ts]; exact h.tsNodup) (by rw [ts]; exact h.tsLen)
      (by rw [ts, nxt]; exact h.tsUpper) range
      (by rw [hist]; exact h.sackHist) (by rw [df]; exact h.deferred) (by rw [df]; exact h.deferredLen) (by rw [rt]; exact h.retained)

theorem ackFin_side {S Y D : Nat} (t : Tcb) (ack : Int) (u : Tcb) (h : Side S Y D u)
    (holds : holdsSequence u.state = true) : Side S Y D (ackFin t ack u) := by
  unfold ackFin
  repeat' split
  all_goals first
    | exact h
    | exact flush_side u _ rfl h
    | exact enterTimeWait_side u holds h

theorem ackFin_state (t : Tcb) (ack : Int) (u : Tcb) :
    (ackFin t ack u).state = u.state ∨ holdsSequence (ackFin t ack u).state = false ∨
      ((ackFin t ack u).state ≠ .synSent ∧ holdsSequence (ackFin t ack u).state = true) := by
  unfold ackFin
  repeat' split
  all_goals simp [flush, enterTimeWait, holdsSequence]


theorem receiveAck_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Side S Y D t) (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    Side S Y D (receiveAck t c p ack).1 ∧ Out (S + 1) 5 (receiveAck t c p ack).2 := by
  have ha : Side S Y D (reactEcn t (ackAdvance t c p ack) p) :=
    (ackAdvance_side t c p ack h holds notSent).of_view (reactEcn_view _ _ p)
  have hast : (reactEcn t (ackAdvance t c p ack) p).state = t.state :=
    (reactEcn_state _ _ p).trans (ackAdvance_st t c p ack)
  have hw : Side S Y D (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)) :=
    ha.of_view (ackWindow_view _ _ _ _)
  have hu := ackFin_side t ack _ hw (by rw [ackWindow_state, hast]; exact holds)
  unfold receiveAck
  extract_lets advanced u effects result
  have he : Out (S + 1) 2 effects := by
    refine Out.others _ ?_ ?_ <;> simp only [effects] <;> split <;> simp
  have hres : Side S Y D result.1 ∧ Out (S + 1) 3 result.2 := by
    simp only [result]
    split
    · exact ⟨(retransmitHead_side u hu).1, Out.append he (retransmitHead_side u hu).2⟩
    · exact ⟨hu, he.mono (by omega)⟩
  split
  · exact ⟨(dispatch_side _ c _ hres.1).1, Out.append hres.2 (dispatch_side _ c _ hres.1).2⟩
  · exact ⟨hres.1, hres.2.mono (by omega)⟩

theorem ackStart_side {S Y D : Nat} (t : Tcb) (c : Choice) (ack : Int) (h : Side S Y D t)
    (holds : holdsSequence t.state = true) (notSent : t.state ≠ .synSent) :
    Side S Y D (ackStart t c ack) ∧ holdsSequence (ackStart t c ack).state = true ∧
      (ackStart t c ack).state ≠ .synSent := by
  have init : Side S Y D (if t.state = .synReceived then
        { t with state := if t.closeQueued then .finWaitOne else .established } else t) ∧
      holdsSequence (if t.state = .synReceived then
        { t with state := if t.closeQueued then State.finWaitOne else .established } else t).state
          = true ∧
      (if t.state = .synReceived then
        { t with state := if t.closeQueued then State.finWaitOne else .established } else t).state
          ≠ .synSent := by
    split
    · refine ⟨state_side t _ h holds ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩ <;>
        dsimp only <;> split <;> simp [holdsSequence]
    · exact ⟨h, holds, notSent⟩
  unfold ackStart
  dsimp only
  split
  · exact ⟨init.1.of_view (finishHandshake_view _ c), by rw [finishHandshake_state]; exact init.2.1,
      by rw [finishHandshake_state]; exact init.2.2⟩
  · exact init

theorem synchronized_facts {st : State} (h : synchronized st = true) :
    holdsSequence st = true ∧ st ≠ .synSent := by
  cases st <;> simp_all [synchronized, holdsSequence]

theorem completeAck_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ack : Int)
    (h : Side S Y D t) (sync : synchronized t.state = true) :
    Side S Y D (completeAck t c p ack).1 ∧ Out (S + 1) 11 (completeAck t c p ack).2.1 := by
  obtain ⟨holds, notSent⟩ := synchronized_facts sync
  obtain ⟨hs, hs1, hs2⟩ := ackStart_side t c ack h holds notSent
  unfold completeAck
  extract_lets started started' u retained v w
  have hs' : Side S Y D started' ∧ holdsSequence started'.state = true ∧
      started'.state ≠ .synSent := by
    simp only [started']
    split
    · exact ⟨hs.of_view rfl, hs1, hs2⟩
    · exact ⟨hs, hs1, hs2⟩
  have hu := receiveAck_side started' c p ack hs'.1 hs'.2.1 hs'.2.2
  have hr := retainedData_side t ack u.1 hu.1
  have hv := receiveData_side retained.1 p hr.1
  have hw := acknowledge_side v.1 c (retained.2.2.join v.2.2) hv.1
  refine ⟨hw.1, ?_⟩
  have h1 : Out (S + 1) 1 (if completes t ack then [Effect.established] else []) := by
    split
    · exact Out.others _ (by simp) (by simp)
    · exact Out.nil _ _
  exact Out.append (Out.append (Out.append (Out.append h1 hu.2) hr.2) hv.2) hw.2

theorem receiveAccepted_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment)
    (h : Side S Y D t) (sync : synchronized t.state = true) :
    Side S Y D (receiveAccepted t c p).1 ∧ Out (S + 1) 11 (receiveAccepted t c p).2.1 := by
  unfold receiveAccepted
  split
  · exact ⟨h, Out.nil _ _⟩
  · split
    · exact ⟨h, (Out.ack t).mono (by omega)⟩
    · exact ⟨h, (resetReply_out p).mono (by omega)⟩
    all_goals exact completeAck_side t c p _ h sync

theorem updateRecent_side {S Y D : Nat} (t : Tcb) (p : Segment) (h : Side S Y D t) :
    Side S Y D (updateRecent t p) := h.of_view (updateRecent_view t p)

theorem updateRecent_state (t : Tcb) (p : Segment) : (updateRecent t p).state = t.state := by
  unfold updateRecent; vbranches

theorem receiveSynchronized_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : Side S Y D t) (sync : synchronized t.state = true) :
    Side S Y D (receiveSynchronized t c p ce).1 ∧
      Out (S + 1) 11 (receiveSynchronized t c p ce).2.1 := by
  have hr := updateRecent_side t p h
  have rs := updateRecent_state t p
  have accepted : ∀ u : Tcb, Side S Y D u → u.state = t.state →
      Side S Y D (receiveAccepted u c (trimSyn t p)).1 ∧
        Out (S + 1) 11 (receiveAccepted u c (trimSyn t p)).2.1 :=
    fun u hu st => receiveAccepted_side u c _ hu (st ▸ sync)
  have reset := receiveReset_side t h
  have chal := challenge_side t h
  unfold receiveSynchronized quiet
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨h, Out.nil _ _⟩
    | exact ⟨h, (Out.ack t).mono (by omega)⟩
    | exact ⟨reset.1, reset.2.mono (by omega)⟩
    | exact ⟨chal.1, chal.2.mono (by omega)⟩
    | exact ⟨returnToListen_side t h, Out.nil _ _⟩
    | exact accepted _ (hr.of_view rfl) rs
    | exact ⟨enterTimeWait_side _ (by rw [rs]; simp_all [holdsSequence]) hr,
        (Out.ack _).mono (by omega)⟩

theorem reject_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (reject t).1 ∧ Out (S + 1) 3 (reject t).2 := by
  refine ⟨flush_side t _ rfl h, ?_⟩
  unfold reject
  dsimp only
  have tail : Out (S + 1) 2 [Effect.error .refused, .reset] := Out.others _ (by simp) (by simp)
  cases t.retainedSyn with
  | none => exact (Out.append (Out.nil _ 0) tail).mono (by omega)
  | some syn =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Out.append (resetReply_out syn) tail


theorem abort_side {S Y D : Nat} (t : Tcb) (h : Side S Y D t) :
    Side S Y D (abort t).1 ∧ Out (S + 1) 3 (abort t).2 := by
  unfold abort
  split
  · exact ⟨h, Out.others _ (by simp) (by simp)⟩
  · exact reject_side t h
  all_goals exact ⟨flush_side t _ rfl h, by simp, by simp [PlainEffect, PlainSeg, message]⟩

/-! ## Arrivals -/

/-- Retaining the peer's SYN (RFC 9293 sections 3.10.7.2 and 3.10.7.3). -/
theorem retained_side {S Y D : Nat} (t u : Tcb) (p : Segment) (h : Side S Y D t)
    (small : p.data.length + optionCells p ≤ Y) (e : view u = { view t with retained := some p }) :
    Side S Y D u := by
  have o : Ok S Y D (view t) := h
  unfold Side
  rw [e]
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, o.tsNodup, o.tsLen, o.tsUpper, o.sackRange, o.sackHist, o.deferred, o.deferredLen,
    fun q hq => by cases hq; exact small⟩

/-- Every entry of a chain ends at or before its end. -/
theorem chain_stop (lo hi : Int) (l : List Sent) (h : Chain lo hi l) :
    ∀ s ∈ l, s.start + s.length ≤ hi := by
  induction l generalizing lo with
  | nil => intro s hs; cases hs
  | cons x rest ih =>
    obtain ⟨xs, xp, tail⟩ := h
    have sum := chain_sum _ _ _ tail
    intro s hs
    rcases List.mem_cons.mp hs with e | e
    · subst e; omega
    · exact ih _ tail s e

/-- SYN-SENT on an acceptable SYN,ACK (RFC 9293 section 3.10.7.3): the SYN
    is acknowledged, so the queue empties and nothing is in flight. -/
theorem established_side {S Y D : Nat} (t u : Tcb) (a : Int) (h : Side S Y D t)
    (sent : t.state = .synSent) (lt : t.sndUna < a) (le : a ≤ t.sndNext)
    (st : u.state = .established ∨ u.state = .finWaitOne)
    (cap : u.sendCapacity = t.sendCapacity) (uns : u.unsent = t.unsent) (una : u.sndUna = a)
    (nxt : u.sndNext = t.sndNext)
    (out : u.outstanding = t.outstanding.filter (fun s => decide (a < s.start + s.length)))
    (ts : u.tsHistory = t.tsHistory) (ps : u.peerSacks = t.peerSacks)
    (hist : u.sackHistory = t.sackHistory) (df : u.deferredSegments = t.deferredSegments)
    (rt : u.retainedSyn = none) : Side S Y D u := by
  obtain ⟨one, empty⟩ := h.synSent sent
  have chain := h.chain (by rw [sent]; rfl)
  have stops := chain_stop _ _ _ chain
  have eq : a = t.sndNext := by omega
  have none : t.outstanding.filter (fun s => decide (a < s.start + s.length)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    have := stops s hs
    simp only [decide_eq_true_eq]
    omega
  have hold : holdsSequence u.state = true := by rcases st with e | e <;> rw [e] <;> rfl
  have ns : u.state ≠ .synSent := by rcases st with e | e <;> rw [e] <;> simp
  have room := h.room
  refine Side.make (cap.trans h.capacity) (by rw [uns, out, none]; simp only [dataCells]; omega)
    (fun _ => by rw [out, none, una, nxt]; exact eq) (fun e => by rw [hold] at e; cases e)
    (by rw [out, none]; simp [synCount]) (by rw [out, none]; simp [finCount])
    (fun _ => by rw [out, none]; rfl) (fun e => absurd e ns) (by omega) (by omega)
    (by rw [ts]; exact h.tsNodup) (by rw [ts]; exact h.tsLen)
    (by rw [ts, nxt]; exact h.tsUpper)
    (by rw [ps, empty]; simp) (by rw [hist]; exact h.sackHist) (by rw [df]; exact h.deferred) (by rw [df]; exact h.deferredLen)
    (by rw [rt]; intro q hq; cases hq)

theorem receiveSegment_side {S Y D : Nat} (t : Tcb) (c : Choice) (p : Segment) (iss : Int)
    (ce : Bool) (h : Side S Y D t) (small : p.data.length + optionCells p ≤ Y) :
    Side S Y D (receiveSegment t c p iss ce).1 ∧
      Out (S + 1) 11 (receiveSegment t c p iss ce).2.1 := by
  unfold receiveSegment quiet
  split
  · split
    · have hu : Side S Y D { (negotiate (flush t .listen) c p) with
          rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window,
          maxWindow := p.window, sndWl1 := p.seq.toNat, retainedSyn := some p } :=
        retained_side (flush t .listen) _ p (flush_side t _ rfl h) small rfl
      exact ⟨(startSyn_side _ iss true hu).1, (startSyn_side _ iss true hu).2.mono (by omega)⟩
    · exact ⟨h, Out.nil _ _⟩
  · split
    · exact ⟨h, (resetReply_out p).mono (by omega)⟩
    · exact ⟨h, Out.nil _ _⟩
    · rename_i hs
      have hu : Side S Y D { (negotiate t c p) with
          rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
          sndWl1 := p.seq.toNat, retainedSyn := some p } :=
        retained_side t _ p h small rfl
      split
      · exact ⟨h, Out.nil _ _⟩
      split
      · exact ⟨h, (resetReply_out p).mono (by omega)⟩
      split
      · exact ⟨(startSyn_side _ iss true hu).1, (startSyn_side _ iss true hu).2.mono (by omega)⟩
      · exact ⟨h, Out.nil _ _⟩
    · rename_i hs
      have hu : Side S Y D { (negotiate t c p) with
          rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
          sndWl1 := p.seq.toNat, retainedSyn := some p } :=
        retained_side t _ p h small rfl
      dsimp only
      split
      · exact ⟨h, (resetReply_out p).mono (by omega)⟩
      rename_i good
      split
      · split
        · exact ⟨flush_side t _ rfl h, Out.others _ (by simp) (by simp)⟩
        · exact ⟨h, Out.nil _ _⟩
      split
      · split
        · rename_i heq
          have hr : Side S Y D { (negotiate t c p) with
              rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
              sndWl1 := p.seq.toNat, retainedSyn := some p, state := .synReceived,
              passive := false } :=
            state_side _ _ hu (by rw [show (negotiate t c p).state = t.state from rfl, hs]; rfl)
              rfl (by simp) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          exact ⟨(retransmitHead_side _ hr).1, (retransmitHead_side _ hr).2.mono (by omega)⟩
        · rename_i a heq
          split
          · rename_i lt
            have le : a ≤ t.sndNext := by
              rw [heq] at good
              simp only [Option.any_some, decide_eq_true_eq, not_or, Int.not_le, Int.not_lt] at good
              omega
            have tv := takeTimestampSample_view { (negotiate t c p) with
              rcvNext := (p.seq.toNat : Int) + 1, sndWindow := p.window, maxWindow := p.window,
              sndWl1 := p.seq.toNat, retainedSyn := some p } p a
            refine ⟨(receiveData_side _ p ?hv).1, (Out.append (Out.append
              (Out.others (k := 1) [Effect.established] (by simp) (by simp)) (receiveData_side _ p ?hv).2)
              (Out.ack _)).mono (by omega)⟩
            case hv =>
            apply established_side t _ a h hs lt le
            all_goals first
              | (rw [finishHandshake_state]; dsimp only; split <;> simp)
              | exact (congrArg SV.cap (finishHandshake_view _ c)).trans (congrArg SV.cap tv)
              | exact (congrArg SV.unsent (finishHandshake_view _ c)).trans (congrArg SV.unsent tv)
              | exact congrArg SV.una (finishHandshake_view _ c)
              | exact (congrArg SV.nxt (finishHandshake_view _ c)).trans (congrArg SV.nxt tv)
              | exact congrArg SV.out (finishHandshake_view _ c)
              | exact (congrArg SV.ts (finishHandshake_view _ c)).trans (congrArg SV.ts tv)
              | exact (congrArg SV.sacks (finishHandshake_view _ c)).trans (congrArg SV.sacks tv)
              | exact (congrArg SV.sackHist (finishHandshake_view _ c)).trans
                  (congrArg SV.sackHist tv)
              | exact (congrArg SV.deferred (finishHandshake_view _ c)).trans
                  (congrArg SV.deferred tv)
              | exact congrArg SV.retained (finishHandshake_view _ c)
          · exact ⟨h, Out.nil _ _⟩
      · exact ⟨h, Out.nil _ _⟩
    · rename_i n1 n2 n3 n4
      have sync : synchronized t.state = true := by
        cases hs : t.state <;> simp_all [synchronized]
      exact receiveSynchronized_side t c p ce h sync

end TcpSpec.SendReach
