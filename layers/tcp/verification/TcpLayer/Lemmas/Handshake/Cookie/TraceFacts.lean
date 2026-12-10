import TcpLayer.Lemmas.Handshake.Cookie.TraceBase
import TcpLayer.Lemmas.Handshake.Cookie.TraceState

/-!
# A cookie open: what the endpoint rules read at the three entries

The values the endpoint rules read before each of the rebuilt <SYN>, the
rebuilt <SYN,ACK> and the <ACK>: nothing is outstanding before our SYN, a
<SYN,ACK> without text is no keep-alive, no bare ACK and no new octets, the
<ACK> is the last entry of the log, no FIN has been sent, and the listener's
calls leave the route, the TTL and the passive OPEN as they were.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type}

/-! ## The protocol log -/

section Proj

variable {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e)
  (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore)

include clean

theorem proj_r : proj (tr ++ [Entry.received r rm]) = [.received r] := by
  rw [proj_listen_append clean]; rfl

theorem proj_rs : proj (tr ++ [Entry.received r rm, .sent s sm]) = [.received r, .sent s] := by
  rw [proj_listen_append clean]; rfl

theorem proj_rsy :
    proj (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) = [.received r, .sent s, .received y] := by
  rw [proj_listen_append clean]; rfl

/-- No congestion record before any index of the opened log. -/
theorem noCongestion_take (i : Nat) :
    ∀ t c, Entry.congestion t c ∉ (tr ++ [Entry.received r rm, .sent s sm, .received y ym]).take i := by
  intro t c h
  rcases mem3.mp (List.mem_of_mem_take h) with h | h | h | h
  · exact absurd (clean _ h) (by simp [ListenEntry])
  all_goals cases h

/-- No loss detected before any index of the opened log. -/
theorem noLoss_take (i : Nat) :
    ∀ t z, Entry.lossDetected t z ∉ (tr ++ [Entry.received r rm, .sent s sm, .received y ym]).take i := by
  intro t z h
  rcases mem3.mp (List.mem_of_mem_take h) with h | h | h | h
  · exact absurd (clean _ h) (by simp [ListenEntry])
  all_goals cases h

end Proj

theorem sum_map_zero (l : List Nat) (f : Nat → Nat) (h : ∀ k ∈ l, f k = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons k rest ih =>
    rw [List.map_cons, List.sum_cons, h k List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

/-! ## Before our SYN -/

theorem outstanding_init (y : UInt32) : outstanding SndState.init y = false := rfl

theorem keepAliveForm_init (seg : Segment) : keepAliveForm SndState.init seg = false := rfl

theorem txs_r (r : Rx) : txs [Event.received r] = [] := rfl

theorem ourSyns_r (r : Rx) : ourSyns [Event.received r] = [] := rfl

theorem retransmits_r (a : Agreed) (r : Rx) (seg : Segment) (z : UInt32) :
    retransmits a [.received r] seg z = false := by
  unfold retransmits
  rw [sndState_r, outstanding_init]
  simp

theorem established_nil (a : Agreed) : established a [] = false := rfl

theorem phase_nil (a : Agreed) : phase a [] = .start := by
  simp [phase, established_nil, peerSyn_nil, ourSyns, txs]

theorem timeWait_nil (a : Agreed) : timeWait a [] = false := by
  simp [timeWait, ourFinAcked, ourFinSeq, txs]

variable {r : Rx} {s : Tx} {y : Rx}

theorem timeWait_rs (a : Agreed) (sh : Shape r s y) : timeWait a [.received r, .sent s] = false := by
  simp [timeWait, ourFinAcked, ourFinSeq_rs sh]

theorem peerInitialSyn_r (sh : Shape r s y) : peerInitialSyn [.received r] = some r.seg := by
  simp [peerInitialSyn, rxs, Event.rx?, Segment.isInitialSyn, sh.r_flags, Cookie.synOnly,
    sh.r_taken]

theorem s_syn (sh : Shape r s y) : s.seg.header.flags.syn = true := by
  rw [sh.s_flags]; rfl

theorem s_fin (sh : Shape r s y) : s.seg.header.flags.fin = false := by
  rw [sh.s_flags]; rfl

theorem s_rst (sh : Shape r s y) : s.seg.header.flags.rst = false := by
  rw [sh.s_flags]; rfl

theorem s_isSynAck (sh : Shape r s y) : s.seg.isSynAck = true := by
  simp [Segment.isSynAck, sh.s_flags, Cookie.synAckOnly]

theorem s_isInitialSyn (sh : Shape r s y) : s.seg.isInitialSyn = false := by
  simp [Segment.isInitialSyn, sh.s_flags, Cookie.synAckOnly]

theorem r_ece (sh : Shape r s y) : r.seg.header.flags.ece = false := by
  rw [sh.r_flags]; rfl

theorem r_isInitialSyn (sh : Shape r s y) : r.seg.isInitialSyn = true := by
  simp [Segment.isInitialSyn, sh.r_flags, Cookie.synOnly]

theorem r_isSyn (sh : Shape r s y) : r.seg.isSyn = true := by
  simp [Segment.isSyn, sh.r_flags, Cookie.synOnly]

/-! ## A segment without text, with SYN -/

theorem newOctets_noData (a : Agreed) (p : List Event) {seg : Segment} (h : seg.data = []) :
    newOctets a p seg = 0 := by
  unfold newOctets
  split <;> simp [h]

theorem bareAck_syn (a : Agreed) (p : List Event) {seg : Segment} (h : seg.header.flags.syn = true) :
    bareAck a p seg = false := by
  simp [bareAck, h]

theorem retryAckForm_syn (a : Agreed) (p : List Event) {seg : Segment}
    (h : seg.header.flags.syn = true) (rs : List Reply) : retryAckForm a p seg rs = false := by
  unfold retryAckForm
  split
  · simp [bareAck_syn a p h]
  · rfl

/-! ## The last entry -/

theorem reactionEnd_last (tr : List (Entry Message)) (a b c : Entry Message) :
    reactionEnd (tr ++ [a, b, c]) (tr.length + 2) = tr.length + 3 := by
  have hd : (tr ++ [a, b, c]).drop (tr.length + 2 + 1) = [] :=
    List.drop_eq_nil_of_le (by simp)
  unfold reactionEnd
  rw [hd]
  rfl

/-! ## The listener's calls -/

/-- In a log of listener entries and a received segment no call is an active
OPEN, so there is no user route. -/
theorem userRoute_listen {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) (x : Rx)
    (m : RecvMore) : userRoute (tr ++ [.received x m]) = none := by
  unfold userRoute lastCall
  rw [(List.filterMap_eq_nil_iff).mpr]
  · rfl
  intro e he
  rw [List.mem_reverse, List.mem_append] at he
  rcases he with he | he
  · have hl := clean e he
    cases e with
    | user t c => cases c <;> simp_all [ListenEntry, UserCall.isSetting]
    | _ => rfl
  · simp only [List.mem_singleton] at he
    subst he
    rfl

/-- A received segment with no return route adds none. -/
theorem returnRoutes_listen {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) {x : Rx}
    (m : RecvMore) (route : x.arrival.returnRoute = none) : returnRoutes (tr ++ [.received x m]) = [] := by
  unfold returnRoutes
  rw [List.filterMap_eq_nil_iff]
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · have hl := clean e he
    cases e with
    | received x' m' => exact hl.elim
    | _ => rfl
  · simp only [List.mem_singleton] at he
    subst he
    simp [route]

theorem ttlNow_received (cfg : EndpointConfig) (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    ttlNow cfg (tr ++ [.received x m]) = ttlNow cfg tr := by
  unfold ttlNow settingsNow
  rw [Settings.read_append, Settings.read_of_noSettings _ [.received x m] (by simp [Entry.setting])]

/-- Two readings of the calls that pick out the same calls, the second
false wherever the first is true, agree on the last of them. -/
theorem lastCall_flip (tr : List (Entry Message)) (f1 f2 : UserCall → Option Bool)
    (h : ∀ c, f1 c = some true → f2 c = some false) (hn : ∀ c, f1 c = none → f2 c = none)
    (h1 : lastCall tr f1 = some true) : lastCall tr f2 = some false := by
  unfold lastCall at *
  generalize tr.reverse = l at *
  induction l with
  | nil => simp at h1
  | cons e rest ih =>
    cases e with
    | user t c =>
      simp only [List.filterMap_cons] at h1 ⊢
      cases hc : f1 c with
      | none =>
        rw [hc] at h1
        rw [hn c hc]
        exact ih h1
      | some v =>
        rw [hc] at h1
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        rw [h c hc]
        rfl
    | _ =>
      simp only [List.filterMap_cons] at h1 ⊢
      exact ih h1

/-- A log that awaits a <SYN> after a passive OPEN did not open actively. -/
theorem openedActively_of_listening {tr : List (Entry Message)} (h : listening tr = true) :
    openedActively tr = false := by
  unfold listening at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold openedActively
  rw [lastCall_flip tr _ _ ?_ ?_ h.1.1.1]
  · rfl
  · intro c hc
    cases c <;> simp_all
  · intro c hc
    cases c <;> simp_all

/-- No listener entry is an ABORT or a reclaim. -/
theorem any_abortCall_listen {tr : List (Entry Message)} (clean : ∀ e ∈ tr, ListenEntry e) :
    tr.any Entry.abortCall = false := by
  rw [List.any_eq_false]
  intro e he
  have hl := clean e he
  cases e with
  | user t c => cases c <;> simp_all [ListenEntry, UserCall.isSetting, Entry.abortCall]
  | _ => simp_all [ListenEntry, Entry.abortCall]

end TcpLayerCookieTrace
