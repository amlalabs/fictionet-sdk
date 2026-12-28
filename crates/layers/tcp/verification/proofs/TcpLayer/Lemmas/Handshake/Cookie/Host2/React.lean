import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Handshake.Cookie.TraceBase
import TcpLayer.Lemmas.Log.ProbeTimedOut

/-!
# The reaction entries of a cookie connection's confirming <ACK>

RFC 4987 §3.6: a record in LISTEN whose log is `tr` (listener entries only)
opens from a confirming <ACK> `y`: its log becomes `tr` with the rebuilt
<SYN> `r`, the rebuilt <SYN,ACK> `s` and the <ACK>. The <ACK> then logs its
own reactions, as the SYN-RECEIVED go step does on any first establishing
ACK: the urgent report when it carries URG (RFC 9293 §3.10.7.4, sixth check,
MUST-32) and the connection's first congestion record (RFC 5681 §3.1). There
is no RTT sample (the cookie <SYN,ACK> owes none, RFC 4987 §3.6, and none is
timed), and no window cut (the cookie connection agrees no ECN).

`cookie_react`: the endpoint rules of the log after the <ACK> carry to the
log with those reactions, at any flags (in particular `cookie := true`, where
part (b)'s `react` premise needs them). The reactions' own obligations are the
go step's: the urgent report's justification (`urgent`) and the congestion
record's (`record`); the record is the first, so it charges no growth and no
repair (no congestion record before it).

Native check (`cookie_seat_fact.rs`): 210,698 seated
confirmations; every one with URG (70,058) queues the urgent report and none
without; the congestion record is within the initial window with SMSS the
send MSS; no RTT sample.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataProcBurst (optEntry reactionEnd_append_head_all_react)
open TcpLayerTopDataProcTail (take_append_head_react)

set_option autoImplicit false

namespace TcpLayerCookieHost2

variable {Message : Type}

/-- The cookie <ACK>'s reaction entries: the urgent report, if any, then the
first congestion record. -/
def cookieEs (t : Nat) (optUrg : Option Nat) (cv : CongestionVars) : List (Entry Message) :=
  optEntry optUrg (fun n => Entry.report t (.urgent n)) ++ [Entry.congestion t cv]

theorem sum_zero_le {α : Type} (l : List α) (f : α → Nat) (h : ∀ a ∈ l, f a = 0) (b : Nat) :
    (l.map f).sum ≤ b := by
  have : (l.map f).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
  omega

/-- The last entry of `tr ++ head :: rs` is `head` or one of `rs`. -/
theorem last_cases {tr rs : List (Entry Message)} {head e : Entry Message} {i : Nat}
    (hi : i + 1 = (tr ++ head :: rs).length) (he : (tr ++ head :: rs)[i]? = some e) :
    e = head ∨ e ∈ rs := by
  simp only [List.length_append, List.length_cons] at hi
  rw [List.getElem?_append_right (by omega)] at he
  rcases hrs : rs.length with _ | k
  · have hi' : i - tr.length = 0 := by omega
    rw [hi', List.getElem?_cons_zero, Option.some.injEq] at he
    exact Or.inl he.symm
  · have hi' : i - tr.length = k + 1 := by omega
    rw [hi', List.getElem?_cons_succ] at he
    exact Or.inr (List.mem_of_getElem? he)

/-- A cookie connection's log before the <ACK>'s reactions has no CLOSE call,
no timer expiry, no expiry of the probes' timer, no congestion record and no
idle restart. -/
structure Quiet (tr : List (Entry Message)) : Prop where
  no_close : ∀ e ∈ tr, ∀ t, e ≠ .user t .close
  no_timer : ∀ e ∈ tr, ∀ t, e ≠ .timerExpired t
  no_probe : ∀ e ∈ tr, ∀ t, e ≠ .probeExpired t
  no_cong : ∀ e ∈ tr, ∀ t c, e ≠ .congestion t c
  no_idle : ∀ e ∈ tr, ∀ t c, e ≠ .idleRestart t c

theorem Quiet.append {tr tr' : List (Entry Message)} (h : Quiet tr) (h' : Quiet tr') :
    Quiet (tr ++ tr') where
  no_close e he := (List.mem_append.mp he).elim (h.no_close e) (h'.no_close e)
  no_timer e he := (List.mem_append.mp he).elim (h.no_timer e) (h'.no_timer e)
  no_probe e he := (List.mem_append.mp he).elim (h.no_probe e) (h'.no_probe e)
  no_cong e he := (List.mem_append.mp he).elim (h.no_cong e) (h'.no_cong e)
  no_idle e he := (List.mem_append.mp he).elim (h.no_idle e) (h'.no_idle e)

theorem Quiet.take {tr : List (Entry Message)} (h : Quiet tr) (k : Nat) : Quiet (tr.take k) where
  no_close e he := h.no_close e (List.mem_of_mem_take he)
  no_timer e he := h.no_timer e (List.mem_of_mem_take he)
  no_probe e he := h.no_probe e (List.mem_of_mem_take he)
  no_cong e he := h.no_cong e (List.mem_of_mem_take he)
  no_idle e he := h.no_idle e (List.mem_of_mem_take he)

theorem quiet_listen {tr : List (Entry Message)} (clean : ∀ e ∈ tr, TcpLayerCookieTrace.ListenEntry e) :
    Quiet tr where
  no_close e he t eq := by
    subst eq; have := clean _ he; simp [TcpLayerCookieTrace.ListenEntry, UserCall.isSetting] at this
  no_timer e he t eq := by subst eq; exact clean _ he
  no_probe e he t eq := by subst eq; exact clean _ he
  no_cong e he t c eq := by subst eq; exact clean _ he
  no_idle e he t c eq := by subst eq; exact clean _ he

theorem quiet_of_forall {tr : List (Entry Message)}
    (h : ∀ e ∈ tr, (∃ x m, e = .received x m) ∨ (∃ x m, e = .sent x m) ∨ (∃ t r, e = .report t r)) :
    Quiet tr where
  no_close e he t eq := by
    subst eq; rcases h _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  no_timer e he t eq := by
    subst eq; rcases h _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  no_probe e he t eq := by
    subst eq; rcases h _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  no_cong e he t c eq := by
    subst eq; rcases h _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  no_idle e he t c eq := by
    subst eq; rcases h _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem Quiet.congestionNow {tr : List (Entry Message)} (h : Quiet tr) : congestionNow tr = none :=
  TcpLayerCookieTrace.congestionNow_none tr (fun t c he => h.no_cong _ he t c rfl)
    (fun t c he => h.no_idle _ he t c rfl)

/-- The urgent report's justification, as the go step states it on the log
`tr` before the <ACK> `y`. -/
def UrgentOk (a : Agreed) (tr : List (Entry Message)) (y : Rx) (optUrg : Option Nat) : Prop :=
  ∀ n, optUrg = some n →
    let p := proj tr
    phase a (p ++ [Event.received y]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
    let consumed := (receivedStream tr).length
    ∃ uOff, rxUrgentOffset a p y = some uOff ∧ consumed < uOff ∧
      (match rcvUpOffset a p with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
      n = uOff - consumed

section Snoc

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {reopened : Bool}
  {offer : Nat → List (Option Bool)} {handed cookie : Bool}

/-- Appending a report or a congestion record after an arrival `head` and
reports `rs`, on a log with no CLOSE call and no timer expiry: the
boundary obligations at the tail of the log are met. -/
theorem snoc_react {tr rs : List (Entry Message)} {x : Rx} {m : RecvMore} {e : Entry Message}
    (he : IsNonWireReactEntry e) (hnot_rtt : ∀ t r, e ≠ .rtt t r) (hact : x.d.action = .process)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ Entry.received x m :: rs)
      reopened offer handed cookie)
    (quiet : Quiet tr) (hrs : ∀ r ∈ rs, ∃ t rep, r = Entry.report t rep)
    (htime : ∀ y ∈ tr ++ Entry.received x m :: rs, y.time ≤ e.time)
    (hcong_new : ∀ t c, e = .congestion t c →
      CongestionRecordOk (cfgOf secret) net a (tr ++ Entry.received x m :: rs) c)
    (hcong_none : ∀ k, k ≤ (tr ++ Entry.received x m :: rs).length →
      congestionNow (((tr ++ Entry.received x m :: rs) ++ [e]).take k) = none)
    (hrep_sound : ∀ t n, e = .report t (.urgent n) →
      ∃ j x' m', j < (tr ++ Entry.received x m :: rs).length ∧
        (tr ++ Entry.received x m :: rs).length <
          reactionEnd ((tr ++ Entry.received x m :: rs) ++ [e]) j ∧
        (tr ++ Entry.received x m :: rs)[j]? = some (.received x' m') ∧
        x'.d.action = .process ∧
        let p := proj ((tr ++ Entry.received x m :: rs).take j)
        phase a (p ++ [.received x']) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
        let consumed := (receivedStream ((tr ++ Entry.received x m :: rs).take j)).length
        ∃ uOff, rxUrgentOffset a p x' = some uOff ∧ consumed < uOff ∧
          (match rcvUpOffset a p with
           | none => true
           | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
          n = uOff - consumed)
    (hrep_urgent : ∀ t rep, e = .report t rep → ∃ n, rep = .urgent n) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a ((tr ++ Entry.received x m :: rs) ++ [e])
      reopened offer handed cookie := by
  set T := tr ++ Entry.received x m :: rs with hT
  have quietT : Quiet T :=
    quiet.append (quiet_of_forall (fun e' he' => by
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Or.inl ⟨x, m, rfl⟩
      · obtain ⟨t, rep, rfl⟩ := hrs e' he'; exact Or.inr (Or.inr ⟨t, rep, rfl⟩)))
  have hlast : ∀ i e', i + 1 = T.length → T[i]? = some e' → e' = .received x m ∨ ∃ t rep, e' = .report t rep :=
    fun i e' hi he' => (last_cases hi he').imp id (hrs e')
  have hcong0 : ∀ k, k ≤ T.length → congestionNow (T.take k) = none := by
    intro k hk
    have := hcong_none k hk
    rwa [List.take_append_of_le_length hk] at this
  refine endpointTraceUntimed_snoc_nonWireReact he htr htime
    (fun i hi => ⟨fun x0 m0 h hr => ?_, fun t0 c0 h _ => ?_⟩)
    (fun i t0 ic hi h _ _ _ => ?_) (fun i t0 hi h => ?_)
    (fun i t0 _ h => h.expired.elim (fun h' => (quietT.no_timer _ (List.mem_of_getElem? h') t0 rfl).elim)
      fun h' => (quietT.no_probe _ (List.mem_of_getElem? h') t0 rfl).elim)
    (fun i t0 h => absurd h (fun h' => quietT.no_close _ (List.mem_of_getElem? h') t0 rfl))
    (fun i t0 h => absurd h (fun h' => h'.elim
      (fun h' => quietT.no_timer _ (List.mem_of_getElem? h') t0 rfl)
      (fun h' => quietT.no_probe _ (List.mem_of_getElem? h') t0 rfl)))
    (fun i t0 hi h => ?_)
    (fun t r h => absurd h (hnot_rtt t r))
    hcong_new ?_ ?_ ?_
    (fun t ipv6 typ code h => by
      obtain ⟨n, hn⟩ := hrep_urgent t _ h; cases hn)
    (fun t r h => ?_)
  · rcases hlast i _ hi h with h1 | ⟨_, _, h1⟩ <;> cases h1
    rw [hact] at hr; cases hr
  · rcases hlast i _ hi h with h1 | ⟨_, _, h1⟩ <;> cases h1
  · rcases hlast i _ hi h with h1 | ⟨_, _, h1⟩ <;> cases h1
  · rcases hlast i _ hi h with h1 | ⟨_, _, h1⟩ <;> cases h1
  · rcases hlast i _ hi h with h1 | ⟨_, _, h1⟩ <;> cases h1
  · intros
    refine sum_zero_le _ _ (fun k hk => ?_) _
    have hk' := (List.mem_filter.mp hk).2
    simp only [decide_eq_true_eq] at hk'
    rw [hcong_none k hk'.2]
    split <;> simp_all
  · intro t c _ i x0 m0 _ _ _ _ _ _ pc hpc
    rw [← List.take_length (l := T), hcong0 _ (Nat.le_refl _)] at hpc
    cases hpc
  · intros
    refine sum_zero_le _ _ (fun k hk => ?_) _
    have hk' := (List.mem_filter.mp hk).2
    simp only [decide_eq_true_eq] at hk'
    rw [hcong_none k hk'.2]
    split <;> simp_all
  · obtain ⟨n, rfl⟩ := hrep_urgent t r h
    exact hrep_sound t n h

end Snoc

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {reopened : Bool}
  {offer : Nat → List (Option Bool)} {handed cookie : Bool}

/-- **The cookie <ACK>'s reactions keep the endpoint rules.** The record's
log in LISTEN `tr` holds listener entries only; the cookie open appended the
rebuilt <SYN> `r`, the rebuilt <SYN,ACK> `s` and the processed <ACK> `y`, all
at `y.t` or before. The <ACK>'s urgent report (when `optUrg = some n`) has
the go step's justification `urgent`, and its first congestion record `cv`
is a valid record after the arrival and the report (`record`). Then the
endpoint rules of the log after the <ACK> carry to the log with the
reactions `cookieEs y.t optUrg cv`, at any flags. -/
theorem cookie_react {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore}
    {y : Rx} {ym : RecvMore} {optUrg : Option Nat} {cv : CongestionVars}
    (clean : ∀ e ∈ tr, TcpLayerCookieTrace.ListenEntry e)
    (before : ∀ e ∈ tr, e.time ≤ y.t) (synAt : r.t = y.t) (synAckAt : s.t = y.t)
    (hact : y.d.action = .process)
    (urgent : UrgentOk a (tr ++ [.received r rm, .sent s sm]) y optUrg)
    (record : CongestionRecordOk (cfgOf secret) net a
      (tr ++ [.received r rm, .sent s sm] ++ Entry.received y ym ::
        optEntry optUrg (fun n => Entry.report y.t (.urgent n))) cv)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.received r rm, .sent s sm, .received y ym]) reopened offer handed cookie) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.received r rm, .sent s sm, .received y ym] ++ cookieEs y.t optUrg cv)
      reopened offer handed cookie := by
  set tr0 := tr ++ [Entry.received r rm, .sent s sm] with htr0
  have quiet0 : Quiet tr0 :=
    (quiet_listen clean).append (quiet_of_forall (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)))
  have htime0 : ∀ e ∈ tr0, e.time ≤ y.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact before e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp [Entry.time, synAt]
      · simp [Entry.time, synAckAt]
  have hshape : tr ++ [Entry.received r rm, .sent s sm, .received y ym] = tr0 ++ Entry.received y ym :: [] := by
    simp [tr0]
  rw [hshape] at htr
  unfold cookieEs
  generalize hus : optEntry optUrg (fun n => Entry.report (Message := Message) y.t (.urgent n)) = us at record ⊢
  have hus_rep : ∀ e ∈ us, ∃ t rep, e = Entry.report t rep := by
    intro e he
    subst hus
    cases hu : optUrg with
    | none => simp [hu] at he
    | some n => simp [hu] at he; exact ⟨_, _, he⟩
  have hus_time : ∀ e ∈ us, e.time = y.t := by
    intro e he
    subst hus
    cases hu : optUrg with
    | none => simp [hu] at he
    | some n => simp [hu] at he; subst he; rfl
  have htime1 : ∀ e ∈ tr0 ++ Entry.received y ym :: us, e.time ≤ y.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact htime0 e he
    · rcases List.mem_cons.mp he with rfl | he
      · exact Nat.le_refl _
      · exact Nat.le_of_eq (hus_time e he)
  have quiet1 : Quiet (tr0 ++ Entry.received y ym :: us) :=
    quiet0.append (quiet_of_forall (fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inr (hus_rep e he))))
  -- the urgent report
  have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr0 ++ Entry.received y ym :: us)
      reopened offer handed cookie := by
    cases hu : optUrg with
    | none =>
      rw [hu] at hus
      subst hus
      exact htr
    | some n =>
      rw [hu] at hus
      subst hus
      rw [show tr0 ++ Entry.received y ym :: optEntry (some n) (fun n => Entry.report y.t (.urgent n)) =
        (tr0 ++ Entry.received y ym :: []) ++ [Entry.report y.t (.urgent n)] by simp]
      refine snoc_react (Or.inr (Or.inr ⟨_, _, rfl⟩)) (fun _ _ h => by cases h) hact htr quiet0 (fun _ h => by cases h)
        (fun e he => htime1 e (by
          rcases List.mem_append.mp he with h | h
          · exact List.mem_append_left _ h
          · rcases List.mem_cons.mp h with rfl | h
            · simp
            · cases h))
        (fun _ _ h => by cases h)
        (fun k hk => ?_)
        (fun t n' h => ?_)
        (fun t rep h => ⟨n, (Entry.report.inj h).2.symm⟩)
      · rw [show (tr0 ++ Entry.received y ym :: []) ++ [Entry.report y.t (.urgent n)] =
          tr0 ++ Entry.received y ym :: optEntry (some n) (fun n => Entry.report y.t (.urgent n)) by simp]
        exact (quiet1.take k).congestionNow
      · obtain ⟨-, hn⟩ := Entry.report.inj h
        cases hn
        obtain ⟨hest, hfin, uOff, hu', hlt_u, hup, hn⟩ := urgent n hu
        refine ⟨tr0.length, y, ym, by simp, ?_, by simp, hact, ?_⟩
        · rw [show (tr0 ++ Entry.received y ym :: []) ++ [Entry.report y.t (.urgent n)] =
            tr0 ++ Entry.received y ym :: [Entry.report y.t (.urgent n)] by simp,
            reactionEnd_append_head_all_react (by simp [Entry.isReaction])]
          simp
        · rw [take_append_head_react]
          exact ⟨hest, hfin, uOff, hu', hlt_u, hup, hn⟩
  -- the congestion record
  have htr2 := snoc_react (e := Entry.congestion y.t cv) (Or.inr (Or.inl ⟨_, _, rfl⟩)) (fun _ _ h => by cases h) hact htr1
    quiet0 hus_rep htime1
    (fun t c h => by
      obtain ⟨rfl, rfl⟩ := Entry.congestion.inj h
      exact record)
    (fun k hk => by
      rw [List.take_append_of_le_length hk]
      exact (quiet1.take k).congestionNow)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  rw [show tr ++ [Entry.received r rm, .sent s sm, .received y ym] ++ (us ++ [Entry.congestion y.t cv]) =
      (tr0 ++ Entry.received y ym :: us) ++ [Entry.congestion y.t cv] by simp [tr0]]
  exact htr2

#print axioms cookie_react

end TcpLayerCookieHost2
