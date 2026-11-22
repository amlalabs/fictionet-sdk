import TcpModel.Times

/-! # The end of a connection's log

`rfc/tcp`'s rules about how a connection ends, over every RFC log the model
keeps:

* `CloseReportOk` (RFC 9293 §3.6, MUST-12): a reset by the peer is followed
  by the report of an abort, and the deletion that ends the FIN handshake
  by the report of a normal close;
* `AbortCallOk` (§§3.9.1.6, 3.10.5): after the application's ABORT, this
  side sends nothing but the reset, takes no segment, and the deletion is
  the abort's.

A record's log never holds an ABORT, a segment that reset the connection,
or a deletion (`Live`): only the step that deletes the record makes them,
and then the log ends. Every step but those two adds only such entries
(`LiveExt`), and the two that end the log end it as the rules ask
(`arrive_reset`, `abort_log`). The model puts each report in the entry
right after what it reports (`CloseReportNext`), which is in the response
`CloseReportOk` asks for (`closeReportOk_of_next`). -/

namespace TcpModel.Ends

open TcpProtoSpec TcpModel.LogFacts TcpModel.Inv TcpModel.Steps TcpModel.Reach TcpModel.Times

/-- An entry a live record's log may hold: no ABORT, no segment that reset
the connection, no deletion. -/
def liveB : Entry Message → Bool
  | .user _ .abort => false
  | .reclaimed _ => false
  | .received x _ => x.d.action != .reset
  | .wire (.closed _ _) => false
  | _ => true

def Live (e : Entry Message) : Prop := liveB e = true

/-- A log grown by such entries. -/
def LiveExt (l l' : Log) : Prop := ∃ L, l' = l ++ L ∧ ∀ e ∈ L, Live e

theorem lv_refl (l : Log) : LiveExt l l := ⟨[], by simp, by simp⟩

theorem lv_snoc {l l' : Log} (e : Entry Message) (h : LiveExt l l') (he : Live e) : LiveExt l (l' ++ [e]) := by
  obtain ⟨L, rfl, hL⟩ := h
  refine ⟨L ++ [e], by simp, ?_⟩
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hL x hx
  · exact he

theorem lv_trans {l1 l2 l3 : Log} (h1 : LiveExt l1 l2) (h2 : LiveExt l2 l3) : LiveExt l1 l3 := by
  obtain ⟨L1, rfl, h1⟩ := h1
  obtain ⟨L2, rfl, h2⟩ := h2
  refine ⟨L1 ++ L2, by simp, ?_⟩
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem lv_say (now : Nat) (r : TcpModel.Report) (t : Tcb) (l : Log) (h : LiveExt l t.log) :
    LiveExt l (t.say now r).log := by
  unfold Tcb.say
  split
  · exact lv_snoc _ h (by rfl)
  · exact h

theorem lv_emit (cfg : Config) (now : Nat) (s : Segment) (t : Tcb) (l : Log) (h : LiveExt l t.log) :
    LiveExt l (t.emit cfg now s).log := lv_snoc _ h (by rfl)

/-! ## The connection's steps -/

theorem lv_takeAck (cfg : Config) (now : Nat) (ack : UInt32) (t : Tcb) :
    LiveExt t.log (Tcb.takeAck cfg now ack t).log := by
  have h2 : ∀ u, LiveExt u.log (Tcb.sampleRtt cfg now ack u).log := by
    intro u; unfold Tcb.sampleRtt; split
    · split
      · rw [log_note, log_measure]; exact lv_snoc _ (lv_refl _) (by rfl)
      · exact lv_refl _
    · exact lv_refl _
  have h3 : ∀ n u, LiveExt u.log (Tcb.growCwnd cfg now n u).log := by
    intro n u; unfold Tcb.growCwnd; split
    · rw [log_congest]; exact lv_snoc _ (lv_refl _) (by rfl)
    · rw [log_congest]; exact lv_snoc _ (lv_refl _) (by rfl)
  have h4 : ∀ u, (Tcb.restartTimer now u).log = u.log := by
    intro u; unfold Tcb.restartTimer; dsimp only; split
    · rfl
    · rw [log_arm]
  unfold Tcb.takeAck
  rw [h4]
  split
  · exact lv_trans (h2 (Tcb.ackedBy ack t)) (h3 _ _)
  · exact h2 (Tcb.ackedBy ack t)

theorem lv_urgent (now : Nat) (t : Tcb) (s : Segment) : LiveExt t.log (Tcb.urgent now t s).1.log := by
  unfold Tcb.urgent
  dsimp only
  repeat' split
  all_goals dsimp only
  all_goals first
    | exact lv_say _ _ _ _ (lv_refl _)
    | exact lv_refl _

theorem lv_textAndFin (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) (tells : List Tell) :
    LiveExt t.log (fateTcb (Tcb.textAndFin cfg now t s tells).fate).log := by
  have hu := lv_urgent now t s
  generalize hst : Tcb.textAndFin cfg now t s tells = st
  unfold Tcb.textAndFin at hst
  dsimp only at hst
  generalize Tcb.urgent now t s = u at hu hst
  repeat' split at hst
  all_goals subst hst
  all_goals first
    | (rw [takeFin_log]; exact hu)
    | exact hu

theorem lv_establish (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    LiveExt t.log (Tcb.establish cfg now t s).log := by
  unfold Tcb.establish
  rw [log_congest]
  refine lv_snoc _ ?_ (by rfl)
  rw [log_takeWindow]
  exact lv_takeAck cfg now _ t

theorem lv_otherProcess (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    LiveExt t.log (fateTcb (Tcb.otherProcess cfg now t s).fate).log := by
  have h1 : LiveExt t.log (if t.phase = .synReceived then Tcb.establish cfg now t s else t).log := by
    split
    · exact lv_establish cfg now t s
    · exact lv_refl _
  generalize hst : Tcb.otherProcess cfg now t s = st
  unfold Tcb.otherProcess at hst
  dsimp only at hst
  generalize (if t.phase = .synReceived then Tcb.establish cfg now t s else t) = t1 at h1 hst
  have h2 : LiveExt t.log (Tcb.takeWindow s (if Tcb.ackAcceptable t1 s.header.ack then
      Tcb.takeAck cfg now s.header.ack t1 else t1)).log := by
    rw [log_takeWindow]
    split
    · exact lv_trans h1 (lv_takeAck cfg now _ t1)
    · exact h1
  generalize Tcb.takeWindow s (if Tcb.ackAcceptable t1 s.header.ack then
      Tcb.takeAck cfg now s.header.ack t1 else t1) = t2 at h2 hst
  split at hst
  · subst hst; exact h2
  · subst hst
    have := lv_textAndFin cfg now (Tcb.finAckedStep cfg now t2) s
      ((if t.phase = .synReceived then [Tell.opened] else []) ++ (if t2.room > t1.room then [.writable t2.room] else []))
    rw [(finAckedStep_facts cfg now t2).1] at this
    exact lv_trans h2 this

theorem lv_synSentProcess (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    LiveExt t.log (fateTcb (Tcb.synSentProcess cfg now t s).fate).log := by
  unfold Tcb.synSentProcess
  split
  · have h1 := lv_takeAck cfg now s.header.ack (Tcb.synTaken t s)
    have := lv_textAndFin cfg now (Tcb.congest cfg now { Tcb.takeAck cfg now s.header.ack (Tcb.synTaken t s) with phase := .established, cwnd := Tcb.initialWindow (Tcb.effMss cfg (Tcb.takeAck cfg now s.header.ack (Tcb.synTaken t s))) }) s [.opened]
    rw [log_congest] at this
    exact lv_trans h1 (lv_trans (lv_snoc _ (lv_refl _) (by rfl)) this)
  · exact lv_refl _

/-! ## The send pass -/

theorem lv_sendData (cfg : Config) (now : Nat) :
    ∀ (fuel : Nat) (t : Tcb) (acc : List Segment), LiveExt t.log (Tcb.sendData cfg now fuel t acc).tcb.log := by
  intro fuel
  induction fuel with
  | zero => intro t acc; exact lv_refl _
  | succ f ih =>
    intro t acc
    unfold Tcb.sendData
    dsimp only
    split
    · exact lv_refl _
    · refine lv_trans ?_ (ih _ _)
      rw [log_arm]
      exact lv_emit cfg now _ t _ (lv_refl _)

theorem lv_output (cfg : Config) (now : Nat) (t : Tcb) : LiveExt t.log (Tcb.output cfg now t).tcb.log := by
  unfold Tcb.output
  split
  · show LiveExt t.log (Tcb.arm now _).log
    rw [log_arm]
    exact lv_emit cfg now _ t _ (lv_refl _)
  · split
    · exact lv_refl _
    · have h1 := lv_sendData cfg now t.sndBuf.length t []
      generalize Tcb.sendData cfg now t.sndBuf.length t [] = o at h1
      have h2 : LiveExt t.log (Tcb.finOut cfg now o).tcb.log := by
        unfold Tcb.finOut
        dsimp only
        split
        · show LiveExt t.log (Tcb.arm now _).log
          rw [log_arm]
          exact lv_emit cfg now _ _ _ h1
        · exact h1
      generalize Tcb.finOut cfg now o = o2 at h2
      unfold Tcb.ackOut
      dsimp only
      have h3 : LiveExt t.log (if o2.tcb.sndOff < o2.tcb.sndBuf.length && o2.tcb.flight = 0 then
          Tcb.arm now o2.tcb else o2.tcb).log := by
        split
        · rw [log_arm]; exact h2
        · exact h2
      generalize (if o2.tcb.sndOff < o2.tcb.sndBuf.length && o2.tcb.flight = 0 then
          Tcb.arm now o2.tcb else o2.tcb) = t3 at h3
      split
      · exact lv_emit cfg now _ _ _ h3
      · exact h3

/-! ## Calls and timers -/

theorem lv_send (now count : Nat) (urgent push : Bool) (t : Tcb) :
    LiveExt t.log (fateTcb (Tcb.send now count urgent push t).fate).log := by
  unfold Tcb.send
  dsimp only
  repeat' split
  all_goals exact lv_snoc _ (lv_refl _) (by rfl)

theorem lv_receive (now count : Nat) (t : Tcb) :
    LiveExt t.log (fateTcb (Tcb.receive now count t).fate).log := by
  unfold Tcb.receive
  split
  · exact lv_snoc _ (lv_refl _) (by rfl)
  · dsimp only [fateTcb, Tcb.Step.keep]
    split <;> exact lv_snoc _ (lv_refl _) (by rfl)

theorem lv_close (now : Nat) (t : Tcb) : LiveExt t.log (fateTcb (Tcb.close now t).fate).log := by
  unfold Tcb.close
  dsimp only
  repeat' split
  all_goals exact lv_snoc _ (lv_refl _) (by rfl)

theorem lv_retransmit (cfg : Config) (now : Nat) (t : Tcb) :
    LiveExt t.log (fateTcb (Tcb.retransmit cfg now t).1.fate).log := by
  have h0 : LiveExt t.log (t.note (.timerExpired now)).log := lv_snoc _ (lv_refl _) (by rfl)
  unfold Tcb.retransmit
  split
  · dsimp only
    split
    · show LiveExt t.log (Tcb.say now .ExcessiveRetransmission (t.note (.timerExpired now))).log
      exact lv_say _ _ _ _ h0
    · have hb : LiveExt t.log (Tcb.backoff cfg now (t.note (.timerExpired now))).log := by
        unfold Tcb.backoff
        dsimp only
        split
        · rw [log_congest]; exact lv_snoc _ h0 (by rfl)
        · exact h0
      have h1 : LiveExt t.log (if (t.note (.timerExpired now)).sends + 1 = cfg.r1 then
          Tcb.adviseR1 now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          else Tcb.backoff cfg now (t.note (.timerExpired now))).log := by
        split
        · unfold Tcb.adviseR1
          exact lv_say _ _ _ _ (lv_snoc _ hb (by rfl))
        · exact hb
      generalize (if (t.note (.timerExpired now)).sends + 1 = cfg.r1 then
          Tcb.adviseR1 now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          else Tcb.backoff cfg now (t.note (.timerExpired now))) = t' at h1
      show LiveExt t.log (Tcb.arm now (t'.emit cfg now _)).log
      rw [log_arm]
      exact lv_emit cfg now _ _ _ h1
  · split
    · dsimp only [fateTcb, Tcb.Step.keep]
      rw [log_arm]
      exact lv_emit cfg now _ _ _ (lv_refl _)
    · exact lv_refl _

theorem lv_tick (cfg : Config) (now : Nat) (t : Tcb) :
    LiveExt t.log (fateTcb (Tcb.tick cfg now t).1.fate).log := by
  unfold Tcb.tick
  repeat' split
  all_goals first
    | exact lv_refl _
    | exact lv_retransmit cfg now t


/-! ## An arrival -/

/-- An arrival whose decision is not a reset by the peer adds only live
entries. -/
theorem lv_arrive (cfg : Config) (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets) (m : RecvMore)
    (hr : Tcb.action t e.segment ≠ .reset) :
    LiveExt t.log (fateTcb (Tcb.arrive cfg now t e bytes m).fate).log := by
  unfold Tcb.arrive
  dsimp only
  generalize Tcb.action t e.segment = act at hr
  cases act with
  | dropSilent => exact lv_snoc _ (lv_refl _) (by rfl)
  | replyAck =>
    dsimp only [fateTcb, Tcb.Step.keep]
    split <;> exact lv_snoc _ (lv_refl _) (by rfl)
  | replyRst => exact lv_emit cfg now _ _ _ (lv_snoc _ (lv_refl _) (by rfl))
  | reset => exact absurd rfl hr
  | toListen => exact lv_snoc _ (lv_refl _) (by rfl)
  | rstClose => exact lv_snoc _ (lv_refl _) (by rfl)
  | reopen => exact lv_snoc _ (lv_refl _) (by rfl)
  | process =>
    have h0 : LiveExt t.log (t.note (.received (Tcb.rxOf now t e bytes .process) m)).log :=
      lv_snoc _ (lv_refl _) (by rfl)
    dsimp only
    split
    · exact lv_trans h0 (lv_synSentProcess cfg now _ e.segment)
    · exact lv_trans h0 (lv_otherProcess cfg now _ e.segment)

/-- A reset by the peer: the segment, then the report of the abort, and
the record is deleted. -/
theorem arrive_reset (cfg : Config) (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets) (m : RecvMore)
    (hr : Tcb.action t e.segment = .reset) :
    ∃ x, x.d.action = .reset ∧ (Tcb.arrive cfg now t e bytes m).fate =
      .gone ((t.note (.received x m)).say now .Aborted) .reset := by
  unfold Tcb.arrive
  dsimp only
  rw [hr]
  exact ⟨_, rfl, rfl⟩

/-! ## ABORT -/

/-- ABORT: the call, the reset in the synchronized states and
SYN-RECEIVED, and the record is deleted for the abort. -/
theorem abort_log (cfg : Config) (now : Nat) (t : Tcb) :
    ∃ t' R, (Tcb.abort cfg now t).fate = .gone t' (.closed .abort) ∧
      t'.log = t.log ++ [.user now .abort] ++ R ∧
      ∀ e ∈ R, ∃ x m, e = .sent x m ∧ x.seg.header.flags.rst = true := by
  unfold Tcb.abort
  dsimp only
  split
  · exact ⟨_, [], rfl, by simp, by simp⟩
  · exact ⟨_, [], rfl, by simp, by simp⟩
  · exact ⟨_, [], rfl, by simp, by simp⟩
  · exact ⟨_, [], rfl, by simp, by simp⟩
  · exact ⟨_, [], rfl, by simp, by simp⟩
  · refine ⟨_, [_], rfl, rfl, ?_⟩
    intro x hx
    rw [List.mem_singleton] at hx
    exact ⟨_, _, hx, rfl⟩

/-! ## `CloseReportOk` and `AbortCallOk`, one entry further -/

/-- `CloseReportOk` with each report in the entry right after what it
reports, where the model makes it. It gives `rfc/tcp`'s `CloseReportOk`,
which asks for the report in the response (`closeReportOk_of_next`). -/
def CloseReportNext (tr : Log) : Prop :=
  ∀ i, i + 1 < tr.length →
    (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
      ∃ t, tr[i + 1]? = some (.report t .aborted)) ∧
    (∀ t c, tr[i]? = some (.wire (.closed t c)) → (c = .finished ∨ c = .timeWaitDone) →
      ∃ t', tr[i + 1]? = some (.report t' .closedNormally))

theorem closeReportOk_of_next (tr : Log) (h : CloseReportNext tr) : CloseReportOk tr := by
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  refine ⟨fun x m hx ha => ?_, fun t c hx hc => ?_⟩
  · obtain ⟨t, ht⟩ := h1 x m hx ha
    exact ⟨i + 1, t, inResponse_next tr i, ht⟩
  · obtain ⟨t', ht⟩ := h2 t c hx hc
    exact ⟨i + 1, t', inResponse_next tr i, ht⟩

/-- What `CloseReportNext` asks of two entries in a row. -/
def Adj (y z : Entry Message) : Prop :=
  (∀ x m, y = .received x m → x.d.action = .reset → ∃ t, z = .report t .aborted) ∧
  (∀ t c, y = .wire (.closed t c) → (c = .finished ∨ c = .timeWaitDone) →
    ∃ t', z = .report t' .closedNormally)

theorem closeReportNext_iff (tr : Log) :
    CloseReportNext tr ↔ ∀ i y z, tr[i]? = some y → tr[i + 1]? = some z → Adj y z := by
  constructor
  · intro h i y z hy hz
    have hi : i + 1 < tr.length := (List.getElem?_eq_some_iff.mp hz).1
    obtain ⟨h1, h2⟩ := h i hi
    refine ⟨fun x m hx ha => ?_, fun t c hc hcc => ?_⟩
    · subst hx
      obtain ⟨t, ht⟩ := h1 x m hy ha
      rw [hz, Option.some.injEq] at ht
      exact ⟨t, ht⟩
    · subst hc
      obtain ⟨t', ht⟩ := h2 t c hy hcc
      rw [hz, Option.some.injEq] at ht
      exact ⟨t', ht⟩
  · intro h i hi
    have hy : tr[i]? = some tr[i] := List.getElem?_eq_getElem (by omega)
    have hz : tr[i + 1]? = some tr[i + 1] := List.getElem?_eq_getElem hi
    obtain ⟨a1, a2⟩ := h i _ _ hy hz
    refine ⟨fun x m hx ha => ?_, fun t c hx hc => ?_⟩
    · rw [hy, Option.some.injEq] at hx
      obtain ⟨t, ht⟩ := a1 x m hx ha
      exact ⟨t, by rw [hz, ht]⟩
    · rw [hy, Option.some.injEq] at hx
      obtain ⟨t', ht⟩ := a2 t c hx hc
      exact ⟨t', by rw [hz, ht]⟩

theorem closeReportNext_snoc (tr : Log) (x : Entry Message) (h : CloseReportNext tr)
    (hx : ∀ y, tr.getLast? = some y → Adj y x) : CloseReportNext (tr ++ [x]) := by
  rw [closeReportNext_iff] at h ⊢
  intro i y z hy hz
  have hlen : i + 1 < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hz).1
    simpa using this
  by_cases hi : i + 1 < tr.length
  · rw [List.getElem?_append_left (by omega)] at hy
    rw [List.getElem?_append_left hi] at hz
    exact h i y z hy hz
  · have hi' : i + 1 = tr.length := by omega
    rw [List.getElem?_append_left (by omega)] at hy
    rw [List.getElem?_append_right (by omega), hi', Nat.sub_self] at hz
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
    subst hz
    apply hx
    rw [List.getLast?_eq_getElem?, show tr.length - 1 = i by omega]
    exact hy

theorem adj_of_live {y : Entry Message} (hy : Live y) (z : Entry Message) : Adj y z := by
  refine ⟨fun x m hx ha => ?_, fun t c hx _ => ?_⟩
  · subst hx
    simp [Live, liveB, ha] at hy
  · subst hx
    simp [Live, liveB] at hy

theorem closeReportNext_live (L : Log) (h : ∀ e ∈ L, Live e) : CloseReportNext L := by
  rw [closeReportNext_iff]
  intro i y z hy _
  exact adj_of_live (h y (List.mem_of_getElem? hy)) z

/-- What `AbortCallOk` asks of an entry after an ABORT. -/
def AbortBody : Entry Message → Prop
  | .sent x _ => x.seg.header.flags.rst = true
  | .received _ _ => False
  | .wire (.closed _ c) => c = .abort
  | _ => True

theorem abortCallOk_snoc (tr : Log) (x : Entry Message) (h : AbortCallOk tr)
    (hx : tr.any Entry.abortCall = true → AbortBody x) : AbortCallOk (tr ++ [x]) := by
  unfold AbortCallOk at h ⊢
  rw [prefixes_concat]
  intro pe hpe
  rw [List.mem_append, List.mem_singleton] at hpe
  rcases hpe with hpe | rfl
  · exact h pe hpe
  · intro ha
    have := hx ha
    unfold AbortBody at this
    split <;> simp_all

theorem any_abort_live (L : Log) (h : ∀ e ∈ L, Live e) : L.any Entry.abortCall = false := by
  rw [List.any_eq_false]
  intro e he
  have := h e he
  unfold Live liveB at this
  unfold Entry.abortCall
  split <;> simp_all

theorem abortCallOk_live (L : Log) (h : ∀ e ∈ L, Live e) : AbortCallOk L := by
  intro pe hpe ha
  exfalso
  -- `pe.1` is a prefix of `L`.
  have hpre : ∀ (acc : Log) (l : Log) (pe : Log × Entry Message), pe ∈ prefixesAux acc l →
      ∃ k, pe.1 = acc ++ l.take k := by
    intro acc l
    induction l generalizing acc with
    | nil => intro pe hpe; simp [prefixesAux] at hpe
    | cons x r ih =>
      intro pe hpe
      simp only [prefixesAux, List.mem_cons] at hpe
      rcases hpe with rfl | hpe
      · exact ⟨0, by simp⟩
      · obtain ⟨k, hk⟩ := ih (acc ++ [x]) pe hpe
        exact ⟨k + 1, by simp [hk]⟩
  obtain ⟨k, hk⟩ := hpre [] L pe hpe
  rw [hk, List.nil_append] at ha
  rw [any_abort_live (L.take k) (fun e he => h e (List.mem_of_mem_take he))] at ha
  cases ha

/-! ## The logs that end -/

theorem live_append {L : Log} {e : Entry Message} (hL : ∀ x ∈ L, Live x) (he : Live e) :
    ∀ x ∈ L ++ [e], Live x := by
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hL x hx
  · exact he

theorem last_live {L : Log} (hL : ∀ x ∈ L, Live x) (z : Entry Message) :
    ∀ y, L.getLast? = some y → Adj y z :=
  fun y hy => adj_of_live (hL y (List.mem_of_getLast? hy)) z

/-- A live log ended by a deletion and its report. -/
theorem ends_gone (L : Log) (hL : ∀ x ∈ L, Live x) (now : Nat) (t : Tcb) (why : Gone) :
    AbortCallOk (L ++ Host.goneEntries now t why) ∧ CloseReportNext (L ++ Host.goneEntries now t why) := by
  cases why with
  | reset => simpa [Host.goneEntries, Host.goneReports] using ⟨abortCallOk_live L hL, closeReportNext_live L hL⟩
  | closed c =>
    have hA0 := abortCallOk_live L hL
    have hC0 := closeReportNext_live L hL
    have hN0 := any_abort_live L hL
    have hA1 : AbortCallOk (L ++ [(Entry.wire (.closed now c) : Entry Message)]) :=
      abortCallOk_snoc _ _ hA0 (fun h => by rw [hN0] at h; cases h)
    have hC1 : CloseReportNext (L ++ [(Entry.wire (.closed now c) : Entry Message)]) :=
      closeReportNext_snoc _ _ hC0 (last_live hL _)
    have hN1 : (L ++ [(Entry.wire (.closed now c) : Entry Message)]).any Entry.abortCall = false := by
      rw [List.any_append, hN0]; rfl
    unfold Host.goneEntries
    simp only [List.singleton_append]
    rw [show ∀ (R : Log), L ++ Entry.wire (.closed now c) :: R = (L ++ [Entry.wire (.closed now c)]) ++ R
      from fun R => by simp]
    -- The reports after the deletion.
    cases c with
    | finished | timeWaitDone =>
      simp only [Host.goneReports, List.filterMap_cons, List.filterMap_nil, rfcReport, List.map_cons,
        List.map_nil]
      refine ⟨abortCallOk_snoc _ _ hA1 (fun h => by rw [hN1] at h; cases h), closeReportNext_snoc _ _ hC1 ?_⟩
      intro y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hy
      subst hy
      unfold Adj
      refine ⟨?_, ?_⟩
      · intro x m hx; cases hx
      · intro t' c' _ _; exact ⟨now, rfl⟩
    | userClose =>
      simp only [Host.goneReports]
      split
      · simp only [List.filterMap_nil, List.map_nil, List.append_nil]
        exact ⟨hA1, hC1⟩
      · simp only [List.filterMap_cons, List.filterMap_nil, rfcReport, List.map_cons, List.map_nil]
        refine ⟨abortCallOk_snoc _ _ hA1 (fun h => by rw [hN1] at h; cases h), closeReportNext_snoc _ _ hC1 ?_⟩
        intro y hy
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hy
        subst hy
        unfold Adj
        refine ⟨?_, ?_⟩
        · intro x m hx; cases hx
        · intro t' c' hc hcc
          injection hc with h1
          injection h1 with h2 h3
          subst h3
          rcases hcc with h | h <;> cases h
    | abort | timeout =>
      simp only [Host.goneReports, List.filterMap_nil, List.map_nil, List.append_nil]
      exact ⟨hA1, hC1⟩

/-- An entry neither a reset by the peer nor a deletion that ends the FIN
handshake: `CloseReportNext` asks nothing after it. -/
structure Quiet' (y : Entry Message) : Prop where
  rx : ∀ x m, y = .received x m → x.d.action ≠ .reset
  closed : ∀ t c, y = .wire (.closed t c) → c ≠ .finished ∧ c ≠ .timeWaitDone

theorem adj_of_quiet' {y : Entry Message} (hy : Quiet' y) (z : Entry Message) : Adj y z :=
  ⟨fun x m hx ha => absurd ha (hy.1 x m hx), fun t c hx hc => by
    rcases hc with hc | hc
    · exact absurd hc (hy.2 t c hx).1
    · exact absurd hc (hy.2 t c hx).2⟩

theorem closeReportNext_quiet' (L : Log) (h : ∀ y ∈ L, Quiet' y) : CloseReportNext L := by
  rw [closeReportNext_iff]
  intro i y z hy _
  exact adj_of_quiet' (h y (List.mem_of_getElem? hy)) z

theorem quiet'_of_live {y : Entry Message} (hy : Live y) : Quiet' y :=
  ⟨fun x m hx ha => by subst hx; simp [Live, liveB, ha] at hy, fun t c hx => by subst hx; simp [Live, liveB] at hy⟩

/-- A live log ended by the peer's reset and the report of the abort. -/
theorem ends_reset (L : Log) (hL : ∀ x ∈ L, Live x) (x : Rx) (m : RecvMore) (now : Nat) :
    AbortCallOk (L ++ [.received x m, .report now .aborted]) ∧
      CloseReportNext (L ++ [.received x m, .report now .aborted]) := by
  rw [show L ++ [.received x m, .report now .aborted] = (L ++ [.received x m]) ++ [.report now .aborted]
    from by simp]
  have hN0 := any_abort_live L hL
  refine ⟨abortCallOk_snoc _ _ (abortCallOk_snoc _ _ (abortCallOk_live L hL)
      (fun h => by rw [hN0] at h; cases h)) (fun h => by rw [List.any_append, hN0] at h; cases h), ?_⟩
  refine closeReportNext_snoc _ _ (closeReportNext_snoc _ _ (closeReportNext_live L hL) (last_live hL _)) ?_
  intro y hy
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hy
  subst hy
  unfold Adj
  refine ⟨?_, ?_⟩
  · intro x' m' hx' _; exact ⟨now, rfl⟩
  · intro t c hc; cases hc

/-- A live log ended by ABORT: the call, the resets, the deletion. -/
theorem ends_abort (L : Log) (hL : ∀ x ∈ L, Live x) (now : Nat) (R : Log)
    (hR : ∀ e ∈ R, ∃ x m, e = .sent x m ∧ x.seg.header.flags.rst = true) (t : Tcb) :
    AbortCallOk (L ++ [.user now .abort] ++ R ++ Host.goneEntries now t (.closed .abort)) ∧
      CloseReportNext (L ++ [.user now .abort] ++ R ++ Host.goneEntries now t (.closed .abort)) := by
  have hg : Host.goneEntries now t (.closed .abort) = [.wire (.closed now .abort)] := by
    simp [Host.goneEntries, Host.goneReports]
  rw [hg]
  refine ⟨?_, ?_⟩
  · have hN0 := any_abort_live L hL
    have h1 : AbortCallOk (L ++ [.user now .abort]) :=
      abortCallOk_snoc _ _ (abortCallOk_live L hL) (fun h => by rw [hN0] at h; cases h)
    have h2 : ∀ R' : Log, (∀ e ∈ R', ∃ x m, e = .sent x m ∧ x.seg.header.flags.rst = true) →
        AbortCallOk (L ++ [Entry.user now .abort] ++ R') := by
      intro R' hR'
      induction R' using List.reverseRecOn with
      | nil => simpa using h1
      | append_singleton R' e ih =>
        rw [← List.append_assoc]
        refine abortCallOk_snoc _ _ (ih fun e' he' => hR' e' (List.mem_append_left _ he')) (fun _ => ?_)
        obtain ⟨x, m, rfl, hrst⟩ := hR' e (List.mem_append_right _ (List.mem_singleton_self e))
        exact hrst
    exact abortCallOk_snoc _ _ (h2 R hR) (fun _ => rfl)
  · apply closeReportNext_quiet'
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with ((hy | rfl) | hy) | rfl
    · exact quiet'_of_live (hL y hy)
    · exact ⟨fun x m hx => (by cases hx), fun t c hx => (by cases hx)⟩
    · obtain ⟨x, m, rfl, -⟩ := hR y hy
      exact ⟨fun x m hx => (by cases hx), fun t c hx => (by cases hx)⟩
    · refine ⟨fun x m hx => (by cases hx), fun t c hx => ?_⟩
      injection hx with h1
      injection h1 with h2 h3
      subst h3
      exact ⟨by decide, by decide⟩

/-! ## In every reachable state -/

theorem live_of_ext {l l' : Log} (h : ∀ e ∈ l, Live e) (hx : LiveExt l l') : ∀ e ∈ l', Live e := by
  obtain ⟨L, rfl, hL⟩ := hx
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · exact h e he
  · exact hL e he

/-- How a record's step leaves its log: grown by live entries, or ended by
the peer's reset or by ABORT. -/
def StepEnds (now : Nat) (log : Log) (st : Tcb.Step) : Prop :=
  LiveExt log (fateTcb st.fate).log ∨
  (∃ x m t', st.fate = .gone t' .reset ∧ t'.log = log ++ [.received x m, .report now .aborted]) ∨
  (∃ t' R, st.fate = .gone t' (.closed .abort) ∧ t'.log = log ++ [Entry.user now .abort] ++ R ∧
    ∀ e ∈ R, ∃ x m, e = .sent x m ∧ x.seg.header.flags.rst = true)

/-- Every live record's log live, every ended log meeting `AbortCallOk` and
`CloseReportNext`. -/
def HE (s : Host) : Prop :=
  (∀ p ∈ s.slots, ∀ e ∈ p.2.tcb.log, Live e) ∧ (∀ l ∈ s.finished, AbortCallOk l ∧ CloseReportNext l)

theorem apply_ends {s : Host} {now : Nat} {h : Handle} {r : Record} {st : Tcb.Step}
    (hs : HE s) (hr : ∀ e ∈ r.tcb.log, Live e) (hst : StepEnds now r.tcb.log st) :
    HE (s.apply now h r st) := by
  unfold Host.apply
  split
  · rename_i t ht
    rcases hst with hst | ⟨x, m, t', hf, -⟩ | ⟨t', R, hf, -⟩
    · rw [ht] at hst
      refine ⟨fun p hp => ?_, hs.2⟩
      rcases mem_setSlot hp with ⟨hp, -⟩ | hp
      · exact hs.1 p hp
      · rw [hp]
        exact live_of_ext (live_of_ext hr hst) (lv_output s.cfg.conn now t)
    · rw [ht] at hf; cases hf
    · rw [ht] at hf; cases hf
  · rename_i t ht
    rcases hst with hst | ⟨x, m, t', hf, -⟩ | ⟨t', R, hf, -⟩
    · rw [ht] at hst
      have hl := live_of_ext hr hst
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases mem_setSlot hp with ⟨hp, -⟩ | hp
        · exact hs.1 p hp
        · rw [hp]; intro e he; simp [Tcb.fresh] at he
      · intro l hl'
        simp only [Host.setSlot, List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | rfl
        · exact hs.2 l hl'
        · exact ⟨abortCallOk_live _ hl, closeReportNext_live _ hl⟩
    · rw [ht] at hf; cases hf
    · rw [ht] at hf; cases hf
  · rename_i t why ht
    refine ⟨fun p hp => hs.1 p (mem_dropSlot hp).1, ?_⟩
    intro l hl'
    simp only [Host.dropSlot, List.mem_append, List.mem_singleton] at hl'
    rcases hl' with hl' | rfl
    · exact hs.2 l hl'
    · rcases hst with hst | ⟨x, m, t', hf, hlog⟩ | ⟨t', R, hf, hlog, hR⟩
      · rw [ht] at hst
        exact ends_gone _ (live_of_ext hr hst) now t why
      · rw [ht] at hf
        injection hf with h1 h2
        subst h1 h2
        rw [hlog]
        simpa [Host.goneEntries, Host.goneReports] using ends_reset _ hr x m now
      · rw [ht] at hf
        injection hf with h1 h2
        subst h1 h2
        rw [hlog]
        exact ends_abort _ hr now R hR t

theorem setSlot_ends {s : Host} {h : Handle} {r : Record} (hs : HE s) (hr : ∀ e ∈ r.tcb.log, Live e) :
    HE (s.setSlot h r) :=
  ⟨fun p hp => by
    rcases mem_setSlot hp with ⟨hp, -⟩ | hp
    · exact hs.1 p hp
    · rw [hp]; exact hr, hs.2⟩

theorem segment_ends {s : Host} {now : Nat} {d : Datagram} {l r : Socket} {seg : Segment}
    (hs : HE s) : HE (s.segment now d l r seg) := by
  unfold Host.segment
  dsimp only
  split
  · rename_i h rc hc
    have hl := hs.1 _ (List.mem_of_find?_eq_some hc)
    apply apply_ends hs hl
    by_cases hres : Tcb.action rc.tcb (dgArrival d seg).segment = .reset
    · obtain ⟨x, -, hf⟩ := arrive_reset s.cfg.conn now rc.tcb (dgArrival d seg) (dgBytes d) (Host.recvMore l) hres
      exact Or.inr (Or.inl ⟨x, Host.recvMore l, _, hf, by simp [Tcb.say, rfcReport, Tcb.note]⟩)
    · exact Or.inl (lv_arrive _ _ _ _ _ _ hres)
  · split
    · rename_i h rc hc
      have hl := hs.1 _ (List.mem_of_find?_eq_some hc)
      have h0 : ∀ act, act ≠ .reset → ∀ e ∈ (rc.tcb.note (.received (Tcb.rxOf now rc.tcb (dgArrival d seg)
          (dgBytes d) act) (Host.recvMore l))).log, Live e := by
        intro act hact
        apply live_of_ext hl
        refine lv_snoc _ (lv_refl _) ?_
        show (act != .reset) = true
        simpa using hact
      split
      · exact setSlot_ends hs (h0 _ (by decide))
      · split
        · exact setSlot_ends hs (live_of_ext (h0 _ (by decide)) (lv_snoc _ (lv_refl _) (by rfl)))
        · split
          · exact apply_ends hs (h0 _ (by decide)) (Or.inl (lv_refl _))
          · exact setSlot_ends hs (h0 _ (by decide))
    · split
      · exact hs
      · exact hs

theorem fromIp_ends {s : Host} {now : Nat} (hs : HE s) (x : IpUp) : HE (s.fromIp now x) := by
  unfold Host.fromIp
  split
  · split
    · exact hs
    · dsimp only
      split
      · exact hs
      · exact segment_ends hs
  · exact hs

theorem tick_ends {s : Host} {now : Nat} (hs : HE s) : HE (s.tick now) := by
  unfold Host.tick
  suffices ∀ (L : List (Handle × Record)) (acc : Host), HE acc →
      HE (L.foldl (fun acc p =>
        match acc.find p.1 with
        | none => acc
        | some rc =>
          match Tcb.tick acc.cfg.conn now rc.tcb with
          | (st, advise) =>
            Host.apply (if advise then { acc with down := acc.down ++
              [.Query (.Advise false rc.tcb.local'.address rc.tcb.remote.address (u8 rc.tcb.diffserv))] }
              else acc) now p.1 rc st) acc) from this s.slots s hs
  intro L
  induction L with
  | nil => intro acc h; exact h
  | cons p L ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hacc
    · rename_i rc hf
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hl : ∀ e ∈ rc.tcb.log, Live e := by rw [← hqr]; exact hacc.1 q hq
      have hst := lv_tick acc.cfg.conn now rc.tcb
      generalize Tcb.tick acc.cfg.conn now rc.tcb = pr at hst
      obtain ⟨st, adv⟩ := pr
      dsimp only
      split
      · exact apply_ends hacc hl (Or.inl hst)
      · exact apply_ends hacc hl (Or.inl hst)

theorem opening_ends {s : Host} {now : Nat} (hs : HE s) (o : Opening) : HE (s.opening now o) := by
  cases o with
  | Open e recv send =>
    simp only [Host.opening]
    cases hr : e.remote with
    | none => exact hs
    | some r =>
      dsimp only
      split
      · exact hs
      · split
        · exact hs
        · have hlog : ∀ x ∈ Host.openLog now e (Host.localOf s e r), Live x := by
            intro x hx
            unfold Host.openLog at hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with rfl | hx
            · rfl
            · cases ha : e.address with
              | some _ => rw [ha] at hx; simp at hx
              | none =>
                rw [ha] at hx
                simp only [List.mem_singleton] at hx
                subst hx
                rfl
          apply apply_ends _ hlog (Or.inl (lv_refl _))
          refine ⟨fun p hp => ?_, hs.2⟩
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hs.1 p hp
          · exact hlog
  | Listen e recv send =>
    refine ⟨fun p hp => ?_, hs.2⟩
    simp only [Host.opening, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hs.1 p hp
    · intro x hx
      simp only [Tcb.fresh, List.mem_singleton] at hx
      subst hx
      rfl

theorem command_ends {s : Host} {now : Nat} (hs : HE s) (c : Command) : HE (s.command now c) := by
  cases c with
  | Stream h c =>
    simp only [Host.command]
    cases hf : s.find h with
    | none => exact hs
    | some rc =>
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hl : ∀ e ∈ rc.tcb.log, Live e := by rw [← hqr]; exact hs.1 q hq
      dsimp only
      apply apply_ends hs hl
      cases c with
      | Send n p => exact Or.inl (lv_send now _ _ _ rc.tcb)
      | Receive n => exact Or.inl (lv_receive now _ rc.tcb)
      | Close => exact Or.inl (lv_close now rc.tcb)
      | Abort =>
        obtain ⟨t', R, hf', hlog, hR⟩ := abort_log s.cfg.conn now rc.tcb
        exact Or.inr (Or.inr ⟨t', R, hf', hlog, hR⟩)
  | Status h =>
    simp only [Host.command]
    cases s.find h with
    | none => exact hs
    | some rc => exact hs
  | Set h ch =>
    simp only [Host.command]
    cases hf : s.find h with
    | none => exact hs
    | some rc =>
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hl : ∀ e ∈ rc.tcb.log, Live e := by rw [← hqr]; exact hs.1 q hq
      apply setSlot_ends hs
      dsimp only
      have h1 : ∀ e ∈ (match ch.diffserv with
          | some d => Tcb.setDiffserv now (show Aeneas.Std.U8 from d).val rc.tcb
          | none => rc.tcb).log, Live e := by
        split
        · exact live_of_ext hl (lv_snoc _ (lv_refl _) (by rfl))
        · exact hl
      cases ch.ttl with
      | some v => exact live_of_ext h1 (lv_snoc _ (lv_refl _) (by rfl))
      | none => exact h1

theorem fromApp_ends {s : Host} {now : Nat} (hs : HE s) (w : FromApp) : HE (s.fromApp now w) := by
  cases w with
  | opening o => exact opening_ends hs o
  | command c => exact command_ends hs c

theorem write_ends {s : Host} (hs : HE s) (h : Handle) (bs : Octets) : HE (s.write h bs) := by
  unfold Host.write
  split
  · rename_i rc hf
    obtain ⟨q, hq, hqr⟩ := mem_find hf
    have hl : ∀ e ∈ rc.tcb.log, Live e := by rw [← hqr]; exact hs.1 q hq
    exact setSlot_ends hs hl
  · exact hs

theorem reachable_ends (cfg : HostConfig) {s : Host} (h : Reachable cfg s) : HE s := by
  induction h with
  | init => exact ⟨fun p hp => by simp [Host.init] at hp, fun l hl => by simp [Host.init] at hl⟩
  | @stepBelow s now xs _ ih =>
    unfold stepBelow
    dsimp only
    have h0 := tick_ends (now := max now s.clock) (s := { s with clock := max now s.clock }) ih
    generalize Host.tick _ _ = s0 at h0
    induction xs generalizing s0 with
    | nil => exact h0
    | cons x xs ih' => exact ih' _ (fromIp_ends h0 x)
  | @stepAbove s now ws _ ih =>
    unfold stepAbove
    dsimp only
    have h0 := tick_ends (now := max now s.clock) (s := { s with clock := max now s.clock }) ih
    generalize Host.tick _ _ = s0 at h0
    induction ws generalizing s0 with
    | nil => exact h0
    | cons w ws ih' => exact ih' _ (fromApp_ends h0 w)
  | written h bs _ ih => exact write_ends ih h bs
  | upTaken _ ih => exact ih
  | downTaken _ ih => exact ih

/-- RFC 9293 §3.6 (MUST-12), §§3.9.1.6 and 3.10.5: in every state the model
reaches, every record's RFC log and every ended log meets `rfc/tcp`'s
`CloseReportOk` (a reset by the peer is reported as an abort, the end of
the FIN handshake as a normal close) and `AbortCallOk` (after ABORT only
the reset is sent, no segment is taken, and the deletion is the abort's). -/
theorem ends_reachable (cfg : HostConfig) {s : Host} (h : Reachable cfg s) :
    (∀ p ∈ s.slots, CloseReportOk p.2.tcb.log ∧ AbortCallOk p.2.tcb.log) ∧
      (∀ l ∈ s.finished, CloseReportOk l ∧ AbortCallOk l) :=
  let he := reachable_ends cfg h
  ⟨fun p hp => ⟨closeReportOk_of_next _ (closeReportNext_live _ (he.1 p hp)), abortCallOk_live _ (he.1 p hp)⟩,
    fun l hl => ⟨closeReportOk_of_next _ (he.2 l hl).2, (he.2 l hl).1⟩⟩

#print axioms ends_reachable

end TcpModel.Ends
