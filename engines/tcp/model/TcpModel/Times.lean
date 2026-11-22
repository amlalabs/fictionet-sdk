import TcpModel.Reach

/-! # Entries stamped with the step's time, none a bare segment event

Every entry a step of the model adds to a log carries the step's time and
is not a `.wire (.sent _)` or `.wire (.received _)` entry (segments go in
the log as `.sent` and `.received` with their values). Since the host's
clock never goes back, this gives `rfc/tcp`'s `ShapeOk` and `EntryTimesOk`
of every record's log and every ended log in every reachable state
(`shapeOk_reachable`, `entryTimesOk_reachable`). -/

namespace TcpModel.Times

open TcpProtoSpec TcpModel.LogFacts TcpModel.Inv TcpModel.Steps TcpModel.Reach

/-- An entry the model makes: `ShapeOk` allows it, and it is none of the
entries for events the model has no part in (an RTT estimate cleared, an
ICMP error, which the model does not take). -/
def ShapeEntry : Entry Message → Prop
  | .wire (.sent _) | .wire (.received _) => False
  | .rttCleared _ => False
  | .icmp _ _ => False
  | _ => True

theorem mem_of_prefixesAux {α : Type} (acc l : List α) (pe : List α × α) (h : pe ∈ prefixesAux acc l) :
    pe.2 ∈ l := by
  induction l generalizing acc with
  | nil => simp [prefixesAux] at h
  | cons x r ih =>
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem mem_of_prefixes {α : Type} (l : List α) (pe : List α × α) (h : pe ∈ prefixes l) : pe.2 ∈ l :=
  mem_of_prefixesAux [] l pe h

theorem shapeOk_of (tr : Log) (h : ∀ e ∈ tr, ShapeEntry e) : ShapeOk tr := by
  intro e he
  have := h e he
  unfold ShapeEntry at this
  split <;> simp_all

/-- No RTT estimate cleared: `RttClearOk` asks nothing. -/
theorem rttClearOk_of (p : RtoProfile) (a : Agreed) (tr : Log) (h : ∀ e ∈ tr, ShapeEntry e) :
    RttClearOk p a tr := by
  intro pe hpe
  have := h _ (mem_of_prefixes tr pe hpe)
  split
  · rename_i heq
    rw [heq] at this
    exact absurd this id
  · trivial

/-- No ICMP error taken: `IcmpOk` asks nothing. -/
theorem icmpOk_of (cfg : EndpointConfig) (a : Agreed) (tr : Log) (h : ∀ e ∈ tr, ShapeEntry e) :
    IcmpOk cfg a tr := by
  intro i t e hi
  have := h _ (List.mem_of_getElem? hi)
  exact absurd this id

/-- An entry made at `now` that `ShapeOk` allows. -/
def Stamp (now : Nat) (e : Entry Message) : Prop := e.time = now ∧ ShapeEntry e

/-- A log grown by entries made at `now`. -/
def Stamped (now : Nat) (l l' : Log) : Prop := ∃ L, l' = l ++ L ∧ ∀ e ∈ L, Stamp now e

theorem st_refl (now : Nat) (l : Log) : Stamped now l l := ⟨[], by simp, by simp⟩

theorem st_snoc {now : Nat} {l l' : Log} (e : Entry Message) (h : Stamped now l l') (he : Stamp now e) :
    Stamped now l (l' ++ [e]) := by
  obtain ⟨L, rfl, hL⟩ := h
  refine ⟨L ++ [e], by simp, ?_⟩
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hL x hx
  · exact he

theorem st_trans {now : Nat} {l1 l2 l3 : Log} (h1 : Stamped now l1 l2) (h2 : Stamped now l2 l3) :
    Stamped now l1 l3 := by
  obtain ⟨L1, rfl, h1⟩ := h1
  obtain ⟨L2, rfl, h2⟩ := h2
  refine ⟨L1 ++ L2, by simp, ?_⟩
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

theorem st_eq {now : Nat} {l l' : Log} (h : l' = l) : Stamped now l l' := by rw [h]; exact st_refl now l

theorem st_say (now : Nat) (r : TcpModel.Report) (t : Tcb) (l : Log) (h : Stamped now l t.log) :
    Stamped now l (t.say now r).log := by
  unfold Tcb.say
  split
  · exact st_snoc _ h ⟨by rfl, by trivial⟩
  · exact h

theorem st_emit (cfg : Config) (now : Nat) (s : Segment) (t : Tcb) (l : Log) (h : Stamped now l t.log) :
    Stamped now l (t.emit cfg now s).log := st_snoc _ h ⟨by rfl, by trivial⟩

/-! ## The connection's steps -/

theorem st_takeAck (cfg : Config) (now : Nat) (ack : UInt32) (t : Tcb) :
    Stamped now t.log (Tcb.takeAck cfg now ack t).log := by
  have h2 : ∀ u, Stamped now u.log (Tcb.sampleRtt cfg now ack u).log := by
    intro u; unfold Tcb.sampleRtt; split
    · split
      · rw [log_note, log_measure]; exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
      · exact st_refl _ _
    · exact st_refl _ _
  have h3 : ∀ n u, Stamped now u.log (Tcb.growCwnd cfg now n u).log := by
    intro n u; unfold Tcb.growCwnd; split
    · rw [log_congest]; exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
    · rw [log_congest]; exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
  have h4 : ∀ u, (Tcb.restartTimer now u).log = u.log := by
    intro u; unfold Tcb.restartTimer; dsimp only; split
    · rfl
    · rw [log_arm]
  unfold Tcb.takeAck
  rw [h4]
  split
  · exact st_trans (h2 (Tcb.ackedBy ack t)) (h3 _ _)
  · exact h2 (Tcb.ackedBy ack t)

theorem st_urgent (now : Nat) (t : Tcb) (s : Segment) : Stamped now t.log (Tcb.urgent now t s).1.log := by
  unfold Tcb.urgent
  dsimp only
  repeat' split
  all_goals dsimp only
  all_goals first
    | exact st_say _ _ _ _ (st_refl _ _)
    | exact st_refl _ _

theorem takeFin_log (cfg : Config) (now : Nat) (t : Tcb) (tells : List Tell) :
    (fateTcb (Tcb.takeFin cfg now t tells).fate).log = t.log := by
  generalize hst : Tcb.takeFin cfg now t tells = st
  unfold Tcb.takeFin at hst
  simp only [say_closing] at hst
  repeat' split at hst
  all_goals subst hst
  all_goals first
    | rfl
    | (cases t.finAcked <;> rfl)

theorem st_textAndFin (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) (tells : List Tell) :
    Stamped now t.log (fateTcb (Tcb.textAndFin cfg now t s tells).fate).log := by
  have hu := st_urgent now t s
  generalize hst : Tcb.textAndFin cfg now t s tells = st
  unfold Tcb.textAndFin at hst
  dsimp only at hst
  generalize Tcb.urgent now t s = u at hu hst
  repeat' split at hst
  all_goals subst hst
  all_goals first
    | (rw [takeFin_log]; exact hu)
    | exact hu

theorem st_establish (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    Stamped now t.log (Tcb.establish cfg now t s).log := by
  unfold Tcb.establish
  rw [log_congest]
  refine st_snoc _ ?_ ⟨by rfl, by trivial⟩
  rw [log_takeWindow]
  exact st_takeAck cfg now _ t

theorem st_finAckedStep (cfg : Config) (now : Nat) (t : Tcb) :
    (Tcb.finAckedStep cfg now t).log = t.log := (finAckedStep_facts cfg now t).1

theorem st_otherProcess (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    Stamped now t.log (fateTcb (Tcb.otherProcess cfg now t s).fate).log := by
  have h1 : Stamped now t.log (if t.phase = .synReceived then Tcb.establish cfg now t s else t).log := by
    split
    · exact st_establish cfg now t s
    · exact st_refl _ _
  generalize hst : Tcb.otherProcess cfg now t s = st
  unfold Tcb.otherProcess at hst
  dsimp only at hst
  generalize (if t.phase = .synReceived then Tcb.establish cfg now t s else t) = t1 at h1 hst
  have h2 : Stamped now t.log (Tcb.takeWindow s (if Tcb.ackAcceptable t1 s.header.ack then
      Tcb.takeAck cfg now s.header.ack t1 else t1)).log := by
    rw [log_takeWindow]
    split
    · exact st_trans h1 (st_takeAck cfg now _ t1)
    · exact h1
  generalize Tcb.takeWindow s (if Tcb.ackAcceptable t1 s.header.ack then
      Tcb.takeAck cfg now s.header.ack t1 else t1) = t2 at h2 hst
  split at hst
  · subst hst; exact h2
  · subst hst
    have := st_textAndFin cfg now (Tcb.finAckedStep cfg now t2) s
      ((if t.phase = .synReceived then [Tell.opened] else []) ++ (if t2.room > t1.room then [.writable t2.room] else []))
    rw [st_finAckedStep] at this
    exact st_trans h2 this

theorem st_synSentProcess (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    Stamped now t.log (fateTcb (Tcb.synSentProcess cfg now t s).fate).log := by
  unfold Tcb.synSentProcess
  split
  · have h1 := st_takeAck cfg now s.header.ack (Tcb.synTaken t s)
    have := st_textAndFin cfg now (Tcb.congest cfg now { Tcb.takeAck cfg now s.header.ack (Tcb.synTaken t s) with phase := .established, cwnd := Tcb.initialWindow (Tcb.effMss cfg (Tcb.takeAck cfg now s.header.ack (Tcb.synTaken t s))) }) s [.opened]
    rw [log_congest] at this
    exact st_trans h1 (st_trans (st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩) this)
  · exact st_refl _ _

theorem st_arrive (cfg : Config) (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets) (m : RecvMore) :
    Stamped now t.log (fateTcb (Tcb.arrive cfg now t e bytes m).fate).log := by
  unfold Tcb.arrive
  dsimp only
  generalize Tcb.action t e.segment = act
  have h0 : Stamped now t.log (t.note (.received (Tcb.rxOf now t e bytes act) m)).log :=
    st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
  cases act with
  | dropSilent => exact h0
  | replyAck => dsimp only [fateTcb, Tcb.Step.keep]; split <;> exact h0
  | replyRst => exact st_emit cfg now _ _ _ h0
  | reset =>
    show Stamped now t.log ((t.note (.received (Tcb.rxOf now t e bytes .reset) m)).say now .Aborted).log
    exact st_say _ _ _ _ h0
  | toListen => exact h0
  | rstClose => exact h0
  | reopen => exact h0
  | process =>
    dsimp only
    split
    · exact st_trans h0 (st_synSentProcess cfg now _ e.segment)
    · exact st_trans h0 (st_otherProcess cfg now _ e.segment)

/-! ## The send pass -/

theorem st_sendData (cfg : Config) (now : Nat) :
    ∀ (fuel : Nat) (t : Tcb) (acc : List Segment), Stamped now t.log (Tcb.sendData cfg now fuel t acc).tcb.log := by
  intro fuel
  induction fuel with
  | zero => intro t acc; exact st_refl _ _
  | succ f ih =>
    intro t acc
    unfold Tcb.sendData
    dsimp only
    split
    · exact st_refl _ _
    · refine st_trans ?_ (ih _ _)
      rw [log_arm]
      exact st_emit cfg now _ t _ (st_refl _ _)

theorem st_output (cfg : Config) (now : Nat) (t : Tcb) : Stamped now t.log (Tcb.output cfg now t).tcb.log := by
  unfold Tcb.output
  split
  · show Stamped now t.log (Tcb.arm now _).log
    rw [log_arm]
    exact st_emit cfg now _ t _ (st_refl _ _)
  · split
    · exact st_refl _ _
    · have h1 := st_sendData cfg now t.sndBuf.length t []
      generalize Tcb.sendData cfg now t.sndBuf.length t [] = o at h1
      have h2 : Stamped now t.log (Tcb.finOut cfg now o).tcb.log := by
        unfold Tcb.finOut
        dsimp only
        split
        · show Stamped now t.log (Tcb.arm now _).log
          rw [log_arm]
          exact st_emit cfg now _ _ _ h1
        · exact h1
      generalize Tcb.finOut cfg now o = o2 at h2
      unfold Tcb.ackOut
      dsimp only
      have h3 : Stamped now t.log (if o2.tcb.sndOff < o2.tcb.sndBuf.length && o2.tcb.flight = 0 then
          Tcb.arm now o2.tcb else o2.tcb).log := by
        split
        · rw [log_arm]; exact h2
        · exact h2
      generalize (if o2.tcb.sndOff < o2.tcb.sndBuf.length && o2.tcb.flight = 0 then
          Tcb.arm now o2.tcb else o2.tcb) = t3 at h3
      split
      · exact st_emit cfg now _ _ _ h3
      · exact h3

/-! ## Calls and timers -/

theorem st_send (now count : Nat) (urgent push : Bool) (t : Tcb) :
    Stamped now t.log (fateTcb (Tcb.send now count urgent push t).fate).log := by
  unfold Tcb.send
  dsimp only
  repeat' split
  all_goals exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩

theorem st_receive (now count : Nat) (t : Tcb) :
    Stamped now t.log (fateTcb (Tcb.receive now count t).fate).log := by
  unfold Tcb.receive
  split
  · exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
  · dsimp only [fateTcb, Tcb.Step.keep]
    split <;> exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩

theorem st_close (now : Nat) (t : Tcb) : Stamped now t.log (fateTcb (Tcb.close now t).fate).log := by
  unfold Tcb.close
  dsimp only
  repeat' split
  all_goals exact st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩

theorem st_abort (cfg : Config) (now : Nat) (t : Tcb) :
    Stamped now t.log (fateTcb (Tcb.abort cfg now t).fate).log := by
  have h0 : Stamped now t.log (t.note (.user now .abort)).log := st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
  unfold Tcb.abort
  dsimp only
  split
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact h0
  · exact st_emit cfg now _ _ _ h0

theorem st_retransmit (cfg : Config) (now : Nat) (t : Tcb) :
    Stamped now t.log (fateTcb (Tcb.retransmit cfg now t).1.fate).log := by
  have h0 : Stamped now t.log (t.note (.timerExpired now)).log := st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
  unfold Tcb.retransmit
  split
  · dsimp only
    split
    · show Stamped now t.log (Tcb.say now .ExcessiveRetransmission (t.note (.timerExpired now))).log
      exact st_say _ _ _ _ h0
    · have hb : Stamped now t.log (Tcb.backoff cfg now (t.note (.timerExpired now))).log := by
        unfold Tcb.backoff
        dsimp only
        split
        · rw [log_congest]; exact st_snoc _ h0 ⟨by rfl, by trivial⟩
        · exact h0
      have h1 : Stamped now t.log (if (t.note (.timerExpired now)).sends + 1 = cfg.r1 then
          Tcb.adviseR1 now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          else Tcb.backoff cfg now (t.note (.timerExpired now))).log := by
        split
        · unfold Tcb.adviseR1
          exact st_say _ _ _ _ (st_snoc _ hb ⟨by rfl, by trivial⟩)
        · exact hb
      generalize (if (t.note (.timerExpired now)).sends + 1 = cfg.r1 then
          Tcb.adviseR1 now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          else Tcb.backoff cfg now (t.note (.timerExpired now))) = t' at h1
      show Stamped now t.log (Tcb.arm now (t'.emit cfg now _)).log
      rw [log_arm]
      exact st_emit cfg now _ _ _ h1
  · split
    · dsimp only [fateTcb, Tcb.Step.keep]
      rw [log_arm]
      exact st_emit cfg now _ _ _ (st_refl _ _)
    · exact st_refl _ _

theorem st_tick (cfg : Config) (now : Nat) (t : Tcb) :
    Stamped now t.log (fateTcb (Tcb.tick cfg now t).1.fate).log := by
  unfold Tcb.tick
  repeat' split
  all_goals first
    | exact st_refl _ _
    | exact st_retransmit cfg now t

/-! ## Logs whose entries are in time order up to a bound -/

theorem entryTimesOk_iff (tr : Log) : EntryTimesOk tr ↔ tr.Pairwise (fun x y => x.time ≤ y.time) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    exact h i j hij _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  · intro h i j hij x y hx hy
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact h i j hi hj hij

/-- A log in time order, every entry made by `c`, every entry one
`ShapeOk` allows. -/
def Upto (c : Nat) (l : Log) : Prop := EntryTimesOk l ∧ (∀ e ∈ l, e.time ≤ c) ∧ ∀ e ∈ l, ShapeEntry e

theorem upto_nil (c : Nat) : Upto c [] :=
  ⟨by rw [entryTimesOk_iff]; exact List.Pairwise.nil, by simp, by simp⟩

theorem upto_mono {c c' : Nat} {l : Log} (h : Upto c l) (hc : c ≤ c') : Upto c' l :=
  ⟨h.1, fun e he => Nat.le_trans (h.2.1 e he) hc, h.2.2⟩

/-- Entries made at `now`, no earlier than the log's, keep it in order. -/
theorem upto_stamped {c now : Nat} {l l' : Log} (h : Upto c l) (hc : c ≤ now) (hs : Stamped now l l') :
    Upto now l' := by
  obtain ⟨L, rfl, hL⟩ := hs
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [entryTimesOk_iff] at h1 ⊢
    rw [List.pairwise_append]
    refine ⟨h1, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      rw [(hL _ (List.getElem_mem hi)).1, (hL _ (List.getElem_mem hj)).1]
    · intro x hx y hy
      rw [(hL y hy).1]
      exact Nat.le_trans (h2 x hx) hc
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact Nat.le_trans (h2 e he) hc
    · rw [(hL e he).1]
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact h3 e he
    · exact (hL e he).2

/-- Every record's log and every ended log in order up to `c`. -/
def HT (c : Nat) (s : Host) : Prop :=
  (∀ p ∈ s.slots, Upto c p.2.tcb.log) ∧ (∀ l ∈ s.finished, Upto c l)

theorem ht_mono {c c' : Nat} {s : Host} (h : HT c s) (hc : c ≤ c') : HT c' s :=
  ⟨fun p hp => upto_mono (h.1 p hp) hc, fun l hl => upto_mono (h.2 l hl) hc⟩

theorem st_goneEntries (now : Nat) (t : Tcb) (why : Gone) :
    Stamped now t.log (t.log ++ Host.goneEntries now t why) := by
  refine ⟨_, rfl, fun x hx => ?_⟩
  unfold Host.goneEntries at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · cases why with
    | closed c =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, trivial⟩
    | reset => simp at hx
  · rw [List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨rfl, trivial⟩

/-- A record's step carried out at `now`: its log grows by entries made at
`now`. -/
theorem apply_times {s : Host} {now : Nat} {h : Handle} {r : Record} {st : Tcb.Step}
    (hs : HT now s) (hr : Upto now r.tcb.log) (hst : Stamped now r.tcb.log (fateTcb st.fate).log) :
    HT now (s.apply now h r st) := by
  unfold Host.apply
  split
  · rename_i t ht
    rw [ht] at hst
    refine ⟨fun p hp => ?_, hs.2⟩
    rcases mem_setSlot hp with ⟨hp, -⟩ | hp
    · exact hs.1 p hp
    · rw [hp]
      exact upto_stamped hr (Nat.le_refl _) (st_trans hst (st_output s.cfg.conn now t))
  · rename_i t ht
    rw [ht] at hst
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases mem_setSlot hp with ⟨hp, -⟩ | hp
      · exact hs.1 p hp
      · rw [hp]; exact upto_nil now
    · intro l hl
      simp only [Host.setSlot, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hs.2 l hl
      · exact upto_stamped hr (Nat.le_refl _) hst
  · rename_i t why ht
    rw [ht] at hst
    refine ⟨fun p hp => hs.1 p (mem_dropSlot hp).1, ?_⟩
    intro l hl
    simp only [Host.dropSlot, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hs.2 l hl
    · exact upto_stamped hr (Nat.le_refl _) (st_trans hst (st_goneEntries now t why))

theorem setSlot_times {s : Host} {now : Nat} {h : Handle} {r : Record} (hs : HT now s) (hr : Upto now r.tcb.log) :
    HT now (s.setSlot h r) :=
  ⟨fun p hp => by
    rcases mem_setSlot hp with ⟨hp, -⟩ | hp
    · exact hs.1 p hp
    · rw [hp]; exact hr, hs.2⟩

theorem segment_times {s : Host} {now : Nat} {d : Datagram} {l r : Socket} {seg : Segment}
    (hs : HT now s) : HT now (s.segment now d l r seg) := by
  unfold Host.segment
  dsimp only
  split
  · rename_i h rc hc
    have hu := hs.1 _ (List.mem_of_find?_eq_some hc)
    exact apply_times hs hu (st_arrive s.cfg.conn now rc.tcb _ _ _)
  · split
    · rename_i h rc hc
      have hu := hs.1 _ (List.mem_of_find?_eq_some hc)
      have h0 : ∀ act, Stamped now rc.tcb.log
          (rc.tcb.note (.received (Tcb.rxOf now rc.tcb (dgArrival d seg) (dgBytes d) act) (Host.recvMore l))).log :=
        fun _ => st_snoc _ (st_refl _ _) ⟨by rfl, by trivial⟩
      split
      · exact setSlot_times hs (upto_stamped hu (Nat.le_refl _) (h0 _))
      · split
        · exact setSlot_times hs (upto_stamped hu (Nat.le_refl _) (st_snoc _ (h0 _) ⟨by rfl, by trivial⟩))
        · split
          · exact apply_times hs (upto_stamped hu (Nat.le_refl _) (h0 _)) (st_refl _ _)
          · exact setSlot_times hs (upto_stamped hu (Nat.le_refl _) (h0 _))
    · split
      · exact hs
      · exact hs

theorem fromIp_times {s : Host} {now : Nat} (hs : HT now s) (x : IpUp) : HT now (s.fromIp now x) := by
  unfold Host.fromIp
  split
  · split
    · exact hs
    · dsimp only
      split
      · exact hs
      · exact segment_times hs
  · exact hs

theorem tick_times {s : Host} {now : Nat} (hs : HT now s) : HT now (s.tick now) := by
  unfold Host.tick
  suffices ∀ (L : List (Handle × Record)) (acc : Host), HT now acc →
      HT now (L.foldl (fun acc p =>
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
      have hu : Upto now rc.tcb.log := by rw [← hqr]; exact hacc.1 q hq
      have hst := st_tick acc.cfg.conn now rc.tcb
      generalize Tcb.tick acc.cfg.conn now rc.tcb = pr at hst
      obtain ⟨st, adv⟩ := pr
      dsimp only
      split
      · exact apply_times hacc hu hst
      · exact apply_times hacc hu hst

theorem openLog_stamp (now : Nat) (e : Endpoint) (la : Address) :
    ∀ x ∈ Host.openLog now e la, Stamp now x := by
  intro x hx
  unfold Host.openLog at hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | hx
  · exact ⟨rfl, trivial⟩
  · cases ha : e.address with
    | some _ => rw [ha] at hx; simp at hx
    | none =>
      rw [ha] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, trivial⟩

theorem opening_times {s : Host} {now : Nat} (hs : HT now s) (o : Opening) : HT now (s.opening now o) := by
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
        · have hlog : Upto now (Host.openLog now e (Host.localOf s e r)) :=
            upto_stamped (upto_nil now) (Nat.le_refl _) ⟨_, rfl, openLog_stamp now e _⟩
          apply apply_times _ hlog (st_refl _ _)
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
    · exact upto_stamped (upto_nil now) (Nat.le_refl _) (st_snoc _ (st_refl _ _) ⟨rfl, trivial⟩)

theorem command_times {s : Host} {now : Nat} (hs : HT now s) (c : Command) : HT now (s.command now c) := by
  cases c with
  | Stream h c =>
    simp only [Host.command]
    cases hf : s.find h with
    | none => exact hs
    | some rc =>
      obtain ⟨q, hq, hqr⟩ := mem_find hf
      have hu : Upto now rc.tcb.log := by rw [← hqr]; exact hs.1 q hq
      dsimp only
      apply apply_times hs hu
      cases c with
      | Send n p => exact st_send now _ _ _ rc.tcb
      | Receive n => exact st_receive now _ rc.tcb
      | Close => exact st_close now rc.tcb
      | Abort => exact st_abort s.cfg.conn now rc.tcb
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
      have hu : Upto now rc.tcb.log := by rw [← hqr]; exact hs.1 q hq
      apply setSlot_times hs
      dsimp only
      have h1 : Upto now (match ch.diffserv with
          | some d => Tcb.setDiffserv now (show Aeneas.Std.U8 from d).val rc.tcb
          | none => rc.tcb).log := by
        split
        · exact upto_stamped hu (Nat.le_refl _) (st_snoc _ (st_refl _ _) ⟨rfl, trivial⟩)
        · exact hu
      cases ch.ttl with
      | some v => exact upto_stamped h1 (Nat.le_refl _) (st_snoc _ (st_refl _ _) ⟨rfl, trivial⟩)
      | none => exact h1

theorem fromApp_times {s : Host} {now : Nat} (hs : HT now s) (w : FromApp) : HT now (s.fromApp now w) := by
  cases w with
  | opening o => exact opening_times hs o
  | command c => exact command_times hs c

theorem write_times {s : Host} {c : Nat} (hs : HT c s) (h : Handle) (bs : Octets) : HT c (s.write h bs) := by
  unfold Host.write
  split
  · rename_i rc hf
    obtain ⟨q, hq, hqr⟩ := mem_find hf
    have hu : Upto c rc.tcb.log := by rw [← hqr]; exact hs.1 q hq
    exact ⟨fun p hp => by
      rcases mem_setSlot hp with ⟨hp, -⟩ | hp
      · exact hs.1 p hp
      · rw [hp]; exact hu, hs.2⟩
  · exact hs

theorem tick_clock (s : Host) (now : Nat) : (s.tick now).clock = s.clock := by
  unfold Host.tick
  suffices ∀ (L : List (Handle × Record)) (acc : Host), (L.foldl (fun acc p =>
        match acc.find p.1 with
        | none => acc
        | some rc =>
          match Tcb.tick acc.cfg.conn now rc.tcb with
          | (st, advise) =>
            Host.apply (if advise then { acc with down := acc.down ++
              [.Query (.Advise false rc.tcb.local'.address rc.tcb.remote.address (u8 rc.tcb.diffserv))] }
              else acc) now p.1 rc st) acc).clock = acc.clock from this s.slots s
  intro L
  induction L with
  | nil => intro acc; rfl
  | cons p L ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rfl
    · split
      · unfold Host.apply; split <;> rfl
      · unfold Host.apply; split <;> rfl

theorem apply_clock (s : Host) (now : Nat) (h : Handle) (r : Record) (st : Tcb.Step) :
    (s.apply now h r st).clock = s.clock := by
  unfold Host.apply; split <;> rfl

theorem segment_clock (s : Host) (now : Nat) (d : Datagram) (l r : Socket) (seg : Segment) :
    (s.segment now d l r seg).clock = s.clock := by
  unfold Host.segment
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | exact apply_clock _ _ _ _ _

theorem fromIp_clock (s : Host) (now : Nat) (x : IpUp) : (s.fromIp now x).clock = s.clock := by
  unfold Host.fromIp
  split
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · exact segment_clock _ _ _ _ _ _
  · rfl

theorem fromApp_clock (s : Host) (now : Nat) (w : FromApp) : (s.fromApp now w).clock = s.clock := by
  cases w with
  | opening o =>
    cases o with
    | Open e recv send =>
      simp only [Host.fromApp, Host.opening]
      repeat' split
      all_goals rfl
    | Listen e recv send => rfl
  | command c =>
    cases c with
    | Stream h c =>
      simp only [Host.fromApp, Host.command]
      split
      · rfl
      · exact apply_clock _ _ _ _ _
    | Status h => simp only [Host.fromApp, Host.command]; split <;> rfl
    | Set h ch => simp only [Host.fromApp, Host.command]; split <;> rfl

theorem stepBelow_times {s : Host} (hs : HT s.clock s) (now : Nat) (xs : List IpUp) :
    HT (stepBelow s now xs).clock (stepBelow s now xs) := by
  unfold stepBelow
  dsimp only
  have h0 : HT (max now s.clock) ({ s with clock := max now s.clock }.tick (max now s.clock)) :=
    tick_times (s := { s with clock := max now s.clock }) (ht_mono hs (Nat.le_max_right _ _))
  have hc0 : ({ s with clock := max now s.clock }.tick (max now s.clock)).clock = max now s.clock :=
    tick_clock _ _
  generalize ({ s with clock := max now s.clock }.tick (max now s.clock)) = s0 at h0 hc0
  induction xs generalizing s0 with
  | nil => rw [List.foldl_nil, hc0]; exact h0
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih _ (fromIp_times h0 x) (by rw [fromIp_clock, hc0])

theorem stepAbove_times {s : Host} (hs : HT s.clock s) (now : Nat) (ws : List FromApp) :
    HT (stepAbove s now ws).clock (stepAbove s now ws) := by
  unfold stepAbove
  dsimp only
  have h0 : HT (max now s.clock) ({ s with clock := max now s.clock }.tick (max now s.clock)) :=
    tick_times (s := { s with clock := max now s.clock }) (ht_mono hs (Nat.le_max_right _ _))
  have hc0 : ({ s with clock := max now s.clock }.tick (max now s.clock)).clock = max now s.clock :=
    tick_clock _ _
  generalize ({ s with clock := max now s.clock }.tick (max now s.clock)) = s0 at h0 hc0
  induction ws generalizing s0 with
  | nil => rw [List.foldl_nil, hc0]; exact h0
  | cons w ws ih =>
    rw [List.foldl_cons]
    exact ih _ (fromApp_times h0 w) (by rw [fromApp_clock, hc0])

theorem reachable_times (cfg : HostConfig) {s : Host} (h : Reachable cfg s) : HT s.clock s := by
  induction h with
  | init => exact ⟨fun p hp => by simp [Host.init] at hp, fun l hl => by simp [Host.init] at hl⟩
  | stepBelow now xs _ ih => exact stepBelow_times ih now xs
  | stepAbove now ws _ ih => exact stepAbove_times ih now ws
  | written h bs _ ih =>
    have := write_times ih h bs
    rwa [show (Host.write _ h bs).clock = _ from by unfold Host.write; split <;> rfl]
  | upTaken _ ih => exact ih
  | downTaken _ ih => exact ih

/-- `rfc/tcp`'s `ShapeOk` (segments are entered with their values) and
`EntryTimesOk` (times never go back) of every record's RFC log and every
ended log, in every state the model reaches. -/
theorem shape_times_reachable (cfg : HostConfig) {s : Host} (h : Reachable cfg s) :
    (∀ p ∈ s.slots, ShapeOk p.2.tcb.log ∧ EntryTimesOk p.2.tcb.log) ∧
      (∀ l ∈ s.finished, ShapeOk l ∧ EntryTimesOk l) :=
  let ht := reachable_times cfg h
  ⟨fun p hp => ⟨shapeOk_of _ (ht.1 p hp).2.2, (ht.1 p hp).1⟩,
    fun l hl => ⟨shapeOk_of _ (ht.2 l hl).2.2, (ht.2 l hl).1⟩⟩

/-- `RttClearOk` and `IcmpOk` of every log in every reachable state. Both
hold because the logs have no entry they speak of: the model never clears
its RTT estimate (RFC 6298 §5 makes clearing a MAY), and it drops every ICMP
error IP passes up without entering it (`Host.fromIp` takes only
`Transport` datagrams), so `IcmpOk` holds only vacuously and says nothing
of MUST-47 (report soft errors), which the model does not implement. -/
theorem rttClear_icmp_reachable (cfg : HostConfig) (p : RtoProfile) (ecfg : EndpointConfig) (a : Agreed)
    {s : Host} (h : Reachable cfg s) :
    (∀ q ∈ s.slots, RttClearOk p a q.2.tcb.log ∧ IcmpOk ecfg a q.2.tcb.log) ∧
      (∀ l ∈ s.finished, RttClearOk p a l ∧ IcmpOk ecfg a l) :=
  let ht := reachable_times cfg h
  ⟨fun q hq => ⟨rttClearOk_of p a _ (ht.1 q hq).2.2, icmpOk_of ecfg a _ (ht.1 q hq).2.2⟩,
    fun l hl => ⟨rttClearOk_of p a _ (ht.2 l hl).2.2, icmpOk_of ecfg a _ (ht.2 l hl).2.2⟩⟩

#print axioms rttClear_icmp_reachable
#print axioms shape_times_reachable

end TcpModel.Times
