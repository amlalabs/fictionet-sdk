import TcpModel.Invariant

/-! # Every step of a connection keeps its record's relation to its RFC log

`Good a t`: the record's view is related to its log (`Inv.Core`), and in
SYN-SENT and SYN-RECEIVED our SYN has gone out (`Settled`, which holds once
the host has carried out a step and sent what the windows allow). This
module shows each of the model's per-connection functions keeps it:
an arrival (`arrive_ok`), the application's calls, the timers, and the
send pass (`output_good`). -/

namespace TcpModel.Steps

open TcpProtoSpec TcpProtoSpec.SendStream TcpModel.LogFacts TcpModel.ReceiveSim TcpModel.Inv

/-- A record's view is related to its RFC log. -/
def Ok (a : Agreed) (t : Tcb) : Prop := Core a (view t) t.log

/-- In SYN-SENT and SYN-RECEIVED our SYN has gone out. -/
def Settled (t : Tcb) : Prop := (t.phase = .synSent ∨ t.phase = .synReceived) → t.synSent = true

def Good (a : Agreed) (t : Tcb) : Prop := Ok a t ∧ Settled t

/-- Entries that are no protocol event and no RECEIVE. -/
def Quiet (L : Log) : Prop := ∀ e ∈ L, e.event? = none ∧ quiet e = true

/-- A log grown by such entries. -/
def QuietExt (l l' : Log) : Prop := ∃ L, l' = l ++ L ∧ Quiet L

theorem qe_refl (l : Log) : QuietExt l l := ⟨[], by simp, by simp [Quiet]⟩

theorem qe_snoc {l l' : Log} (e : Entry Message) (h : QuietExt l l') (he : e.event? = none)
    (hq : quiet e = true) : QuietExt l (l' ++ [e]) := by
  obtain ⟨L, rfl, hL⟩ := h
  refine ⟨L ++ [e], by simp, ?_⟩
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hL x hx
  · exact ⟨he, hq⟩

theorem qe_trans {l1 l2 l3 : Log} (h1 : QuietExt l1 l2) (h2 : QuietExt l2 l3) : QuietExt l1 l3 := by
  obtain ⟨L1, rfl, h1⟩ := h1
  obtain ⟨L2, rfl, h2⟩ := h2
  refine ⟨L1 ++ L2, by simp, ?_⟩
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

/-- Peel quiet entries off the end of a log. -/
macro "qe" : tactic => `(tactic| repeat (first | exact qe_refl _ | refine qe_snoc _ ?_ rfl rfl))

theorem core_qe {a : Agreed} {v : View} {l l' : Log} (h : Core a v l) (he : QuietExt l l') : Core a v l' := by
  obtain ⟨L, rfl, hL⟩ := he
  exact core_quiet h L hL

/-! ## The view of the small steps -/

@[simp] theorem view_note (e : Entry Message) (t : Tcb) : view (t.note e) = view t := rfl
@[simp] theorem log_note (e : Entry Message) (t : Tcb) : (t.note e).log = t.log ++ [e] := rfl

@[simp] theorem view_arm (now : Nat) (t : Tcb) : view (Tcb.arm now t) = view t := by
  unfold Tcb.arm; split <;> rfl
@[simp] theorem log_arm (now : Nat) (t : Tcb) : (Tcb.arm now t).log = t.log := by
  unfold Tcb.arm; split <;> rfl

@[simp] theorem view_measure (cfg : Config) (r : Nat) (t : Tcb) : view (Tcb.measure cfg r t) = view t := rfl
@[simp] theorem log_measure (cfg : Config) (r : Nat) (t : Tcb) : (Tcb.measure cfg r t).log = t.log := rfl

@[simp] theorem view_congest (cfg : Config) (now : Nat) (t : Tcb) : view (Tcb.congest cfg now t) = view t :=
  rfl
@[simp] theorem log_congest (cfg : Config) (now : Nat) (t : Tcb) :
    (Tcb.congest cfg now t).log = t.log ++
      [.congestion now { cwnd := t.cwnd, ssthresh := t.ssthresh, smss := Tcb.effMss cfg t }] := rfl

@[simp] theorem view_say (now : Nat) (r : TcpModel.Report) (t : Tcb) : view (t.say now r) = view t := by
  unfold Tcb.say; split <;> rfl

theorem qe_say (now : Nat) (r : TcpModel.Report) (t : Tcb) (l : Log) (h : QuietExt l t.log) :
    QuietExt l (t.say now r).log := by
  unfold Tcb.say
  split
  · exact qe_snoc _ h rfl rfl
  · exact h

@[simp] theorem view_takeWindow (s : Segment) (t : Tcb) : view (Tcb.takeWindow s t) = view t := by
  unfold Tcb.takeWindow; split <;> rfl
@[simp] theorem log_takeWindow (s : Segment) (t : Tcb) : (Tcb.takeWindow s t).log = t.log := by
  unfold Tcb.takeWindow; split <;> rfl

/-! ## Taking an ACK -/

theorem view_takeAck (cfg : Config) (now : Nat) (ack : UInt32) (t : Tcb) :
    view (Tcb.takeAck cfg now ack t) = { view t with sndUna := ack, synAcked := true } := by
  have h1 : view (Tcb.ackedBy ack t) = { view t with sndUna := ack, synAcked := true } := rfl
  have h2 : ∀ u, view (Tcb.sampleRtt cfg now ack u) = view u := by
    intro u; unfold Tcb.sampleRtt; split
    · split <;> rfl
    · rfl
  have h3 : ∀ n u, view (Tcb.growCwnd cfg now n u) = view u := by
    intro n u; unfold Tcb.growCwnd; split <;> rfl
  have h4 : ∀ u, view (Tcb.restartTimer now u) = view u := by
    intro u; unfold Tcb.restartTimer; dsimp only; split
    · rfl
    · rw [view_arm]; rfl
  unfold Tcb.takeAck
  rw [h4]
  split
  · rw [h3, h2, h1]
  · rw [h2, h1]

theorem qe_takeAck (cfg : Config) (now : Nat) (ack : UInt32) (t : Tcb) :
    QuietExt t.log (Tcb.takeAck cfg now ack t).log := by
  have h2 : ∀ u, QuietExt u.log (Tcb.sampleRtt cfg now ack u).log := by
    intro u; unfold Tcb.sampleRtt; split
    · split
      · rw [log_note, log_measure]; exact qe_snoc _ (qe_refl _) rfl rfl
      · exact qe_refl _
    · exact qe_refl _
  have h3 : ∀ n u, QuietExt u.log (Tcb.growCwnd cfg now n u).log := by
    intro n u; unfold Tcb.growCwnd; split
    · rw [log_congest]; exact qe_snoc _ (qe_refl _) rfl rfl
    · rw [log_congest]; exact qe_snoc _ (qe_refl _) rfl rfl
  have h4 : ∀ u, (Tcb.restartTimer now u).log = u.log := by
    intro u; unfold Tcb.restartTimer; dsimp only; split
    · rfl
    · rw [log_arm]
  unfold Tcb.takeAck
  rw [h4]
  split
  · exact qe_trans (h2 (Tcb.ackedBy ack t)) (h3 _ _)
  · exact h2 (Tcb.ackedBy ack t)

/-! ## URG, the text and the FIN -/

theorem urgent_facts (now : Nat) (t : Tcb) (s : Segment) :
    view (Tcb.urgent now t s).1 = view t ∧ QuietExt t.log (Tcb.urgent now t s).1.log := by
  unfold Tcb.urgent
  dsimp only
  repeat' split
  all_goals dsimp only
  all_goals first
    | exact ⟨by rw [view_say]; rfl, qe_say _ _ _ _ (qe_refl _)⟩
    | exact ⟨rfl, qe_refl _⟩

theorem say_closing (now : Nat) (t : Tcb) : Tcb.say now .ConnectionClosing t = t := rfl

/-- The FIN taken in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: RCV.NXT moves
over it, and the state is CLOSE-WAIT, CLOSING or TIME-WAIT. -/
theorem takeFin_spec (cfg : Config) (now : Nat) (t : Tcb) (tells : List Tell)
    (hph : t.phase = .established ∨ t.phase = .finWait1 ∨ t.phase = .finWait2) :
    ∃ t', (Tcb.takeFin cfg now t tells).fate = .stays t' ∧ t'.log = t.log ∧
      (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .timeWait) ∧
      view t' = { view t with rcvNxt := t.rcvNxt + 1, peerFin := true, phase := t'.phase } := by
  unfold Tcb.takeFin
  simp only [say_closing]
  rcases hph with h | h | h
  · simp only [h]
    exact ⟨_, rfl, rfl, Or.inl rfl, rfl⟩
  · simp only [h]
    by_cases hf : t.finAcked = true
    · simp only [hf, ↓reduceIte]
      exact ⟨_, rfl, rfl, Or.inr (Or.inr rfl), rfl⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, Or.inr (Or.inl rfl), rfl⟩
  · simp only [h]
    exact ⟨_, rfl, rfl, Or.inr (Or.inr rfl), rfl⟩

theorem takeFin_eq {cfg : Config} {now : Nat} {t : Tcb} {tells : List Tell} {st : Tcb.Step}
    (hst : Tcb.takeFin cfg now t tells = st)
    (hph : t.phase = .established ∨ t.phase = .finWait1 ∨ t.phase = .finWait2) :
    ∃ t', st.fate = .stays t' ∧ t'.log = t.log ∧
      (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .timeWait) ∧
      view t' = { view t with rcvNxt := t.rcvNxt + 1, peerFin := true, phase := t'.phase } := by
  subst hst
  exact takeFin_spec cfg now t tells hph

theorem off_succ (N : UInt32) (k : Nat) : N + UInt32.ofNat k + 1 = N + UInt32.ofNat (k + 1) := by
  rw [show (1 : UInt32) = UInt32.ofNat 1 from rfl, off_add]

/-- URG, text and FIN in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 before the
peer's FIN: the octets `textCount` says are taken, and the FIN with them
when it is in order and in the window. -/
theorem textAndFin_takes (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) (tells : List Tell)
    (hph : t.phase = .established ∨ t.phase = .finWait1 ∨ t.phase = .finWait2)
    (hpf : t.peerFin = false) :
    ∃ t', (Tcb.textAndFin cfg now t s tells).fate = .stays t' ∧ QuietExt t.log t'.log ∧
      t'.synAcked = t.synAcked ∧ t'.iss = t.iss ∧ t'.sndUna = t.sndUna ∧ t'.sndNxt = t.sndNxt ∧
      t'.synSent = t.synSent ∧ t'.irs = t.irs ∧ t'.rcvCap = t.rcvCap ∧
      t'.rcvNxt = t.rcvNxt + UInt32.ofNat ((Tcb.textCount t.rcvNxt t.rcvWnd s).1 +
        if (Tcb.textCount t.rcvNxt t.rcvWnd s).2 = true then 1 else 0) ∧
      t'.rcvBuf = t.rcvBuf ++ (s.data.drop (t.rcvNxt - s.firstDataSeq).toNat).take
        (Tcb.textCount t.rcvNxt t.rcvWnd s).1 ∧
      t'.peerFin = (Tcb.textCount t.rcvNxt t.rcvWnd s).2 ∧ t'.phase.synchronized = true ∧
      (t'.peerFin = true ↔
        (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .lastAck ∨ t'.phase = .timeWait)) := by
  obtain ⟨hv, hq⟩ := urgent_facts now t s
  have hph' : (Tcb.urgent now t s).1.phase = t.phase := congrArg View.phase hv
  have hn : (Tcb.urgent now t s).1.rcvNxt = t.rcvNxt := congrArg View.rcvNxt hv
  have hb : (Tcb.urgent now t s).1.rcvBuf = t.rcvBuf := congrArg View.rcvBuf hv
  have hcap : (Tcb.urgent now t s).1.rcvCap = t.rcvCap := congrArg View.rcvCap hv
  have hw : (Tcb.urgent now t s).1.rcvWnd = t.rcvWnd := by simp only [Tcb.rcvWnd, hb, hcap]
  have htakes : ((Tcb.urgent now t s).1.phase = .established || (Tcb.urgent now t s).1.phase = .finWait1 ||
      (Tcb.urgent now t s).1.phase = .finWait2) = true := by
    rw [hph']; rcases hph with h | h | h <;> simp [h]
  generalize hst : Tcb.textAndFin cfg now t s tells = st
  unfold Tcb.textAndFin at hst
  simp only [htakes, ↓reduceIte, Tcb.takeText, hn, hw, hb] at hst
  generalize hu : Tcb.urgent now t s = u at hv hq hph' hn hb hcap hw hst
  have hv' := hv
  simp only [view, View.mk.injEq] at hv'
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, -, -, e11⟩ := hv'
  split at hst
  · -- The FIN is taken.
    rename_i hc
    simp only [e11, hpf, Bool.not_false, Bool.and_true] at hc
    obtain ⟨t', hf, hl, hph2, hv2⟩ := takeFin_eq hst (by dsimp only; rw [e1]; exact hph)
    simp only [view] at hv2
    injection hv2 with f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    refine ⟨t', hf, by rw [hl]; exact hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f2, e2]
    · rw [f3, e3]
    · rw [f4, e4]
    · rw [f5, e5]
    · rw [f6, e6]
    · rw [f7, e7]
    · rw [f10, hcap]
    · rw [f8, hc, off_succ]; rfl
    · rw [f9]
    · rw [f11, hc]
    · rcases hph2 with h | h | h <;> rw [h] <;> rfl
    · rw [f11]
      rcases hph2 with h | h | h <;> simp [h]
  · split at hst
    · rename_i _ hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [e1] at hc
      rcases hph with h | h | h <;> rw [h] at hc <;> simp at hc
    · rename_i hc _
      simp only [e11, hpf, Bool.not_false, Bool.and_true, Bool.not_eq_true] at hc
      subst hst
      refine ⟨_, rfl, hq, e2, e3, e4, e5, e6, e7, hcap, ?_, rfl, ?_, ?_, ?_⟩
      · simp [hc]
      · simp [e11, hpf, hc]
      · simp only [e1]; rcases hph with h | h | h <;> rw [h] <;> rfl
      · simp only [e11, hpf, e1, Bool.false_eq_true, false_iff]
        rcases hph with h | h | h <;> simp [h]

/-- URG, text and FIN past the peer's FIN: the text is ignored, the receive
side as it was. -/
theorem textAndFin_frozen (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) (tells : List Tell)
    (hph : t.phase = .closeWait ∨ t.phase = .closing ∨ t.phase = .lastAck ∨ t.phase = .timeWait) :
    ∃ t', (Tcb.textAndFin cfg now t s tells).fate = .stays t' ∧ QuietExt t.log t'.log ∧
      view t' = view t := by
  obtain ⟨hv, hq⟩ := urgent_facts now t s
  have hph' : (Tcb.urgent now t s).1.phase = t.phase := congrArg View.phase hv
  have htakes : ((Tcb.urgent now t s).1.phase = .established || (Tcb.urgent now t s).1.phase = .finWait1 ||
      (Tcb.urgent now t s).1.phase = .finWait2) = false := by
    rw [hph']; rcases hph with h | h | h | h <;> simp [h]
  generalize hst : Tcb.textAndFin cfg now t s tells = st
  unfold Tcb.textAndFin at hst
  simp only [htakes, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hst
  generalize Tcb.urgent now t s = u at hv hq hst
  split at hst
  · subst hst; exact ⟨_, rfl, hq, hv⟩
  · subst hst; exact ⟨_, rfl, hq, hv⟩

/-! ## The fifth check's ACK -/

theorem establish_facts (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) :
    view (Tcb.establish cfg now t s) =
        { view t with sndUna := s.header.ack, synAcked := true,
                      phase := (Tcb.establish cfg now t s).phase } ∧
      ((Tcb.establish cfg now t s).phase = .established ∨ (Tcb.establish cfg now t s).phase = .finWait1) ∧
      (Tcb.establish cfg now t s).sndUna = s.header.ack ∧
      QuietExt t.log (Tcb.establish cfg now t s).log := by
  have hv := view_takeAck cfg now s.header.ack t
  have hq := qe_takeAck cfg now s.header.ack t
  unfold Tcb.establish
  simp only [view_congest]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := view_takeWindow s (Tcb.takeAck cfg now s.header.ack t)
    rw [hv] at this
    simp only [view] at this ⊢
    injection this with f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    simp only [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    rfl
  · simp only [Tcb.congest, Tcb.note]
    split <;> simp
  · have := congrArg View.sndUna (view_takeWindow s (Tcb.takeAck cfg now s.header.ack t))
    rw [hv] at this
    exact this
  · rw [log_congest]
    refine qe_snoc _ ?_ rfl rfl
    rw [log_takeWindow]
    exact hq

theorem finAckedStep_facts (cfg : Config) (now : Nat) (t : Tcb) :
    (Tcb.finAckedStep cfg now t).log = t.log ∧
      view (Tcb.finAckedStep cfg now t) = { view t with phase := (Tcb.finAckedStep cfg now t).phase } ∧
      ((t.phase = .established ∨ t.phase = .finWait1 ∨ t.phase = .finWait2) →
        ((Tcb.finAckedStep cfg now t).phase = .established ∨ (Tcb.finAckedStep cfg now t).phase = .finWait1 ∨
          (Tcb.finAckedStep cfg now t).phase = .finWait2)) ∧
      ((t.phase = .closeWait ∨ t.phase = .closing ∨ t.phase = .lastAck ∨ t.phase = .timeWait) →
        ((Tcb.finAckedStep cfg now t).phase = .closeWait ∨ (Tcb.finAckedStep cfg now t).phase = .closing ∨
          (Tcb.finAckedStep cfg now t).phase = .lastAck ∨ (Tcb.finAckedStep cfg now t).phase = .timeWait)) := by
  unfold Tcb.finAckedStep
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨rfl, rfl, fun _ => Or.inr (Or.inr rfl), fun hp => ?_⟩
    rcases hp with hp | hp | hp | hp <;> rw [hp] at h <;> cases h.1
  · split
    · rename_i _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨rfl, rfl, fun hp => ?_, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
      rcases hp with hp | hp | hp <;> rw [hp] at h <;> cases h.1
    · exact ⟨rfl, rfl, id, id⟩

/-- An acceptable ACK taken and the send window updated, once our SYN is
acknowledged: only SND.UNA moves in the view. -/
theorem ackStage_facts (cfg : Config) (now : Nat) (t : Tcb) (s : Segment) (hsa : t.synAcked = true) :
    view (Tcb.takeWindow s (if Tcb.ackAcceptable t s.header.ack then Tcb.takeAck cfg now s.header.ack t else t)) =
        { view t with sndUna := (Tcb.takeWindow s (if Tcb.ackAcceptable t s.header.ack then
            Tcb.takeAck cfg now s.header.ack t else t)).sndUna } ∧
      QuietExt t.log (Tcb.takeWindow s (if Tcb.ackAcceptable t s.header.ack then
        Tcb.takeAck cfg now s.header.ack t else t)).log := by
  rw [view_takeWindow, log_takeWindow]
  split
  · refine ⟨?_, qe_takeAck cfg now s.header.ack t⟩
    have hv := view_takeAck cfg now s.header.ack t
    have hu : (Tcb.takeWindow s (Tcb.takeAck cfg now s.header.ack t)).sndUna = s.header.ack := by
      have := congrArg View.sndUna (view_takeWindow s (Tcb.takeAck cfg now s.header.ack t))
      rw [hv] at this
      exact this
    rw [hu, hv]
    simp only [view, hsa]
  · refine ⟨?_, qe_refl _⟩
    have hu : (Tcb.takeWindow s t).sndUna = t.sndUna := congrArg View.sndUna (view_takeWindow s t)
    rw [hu]
    rfl

/-- The receive-side fields and ISS of two records agree. -/
structure RecvSame (t u : Tcb) : Prop where
  iss : u.iss = t.iss
  irs : u.irs = t.irs
  rcvNxt : u.rcvNxt = t.rcvNxt
  rcvBuf : u.rcvBuf = t.rcvBuf
  rcvCap : u.rcvCap = t.rcvCap
  peerFin : u.peerFin = t.peerFin

theorem recvSame_of_fields {t u : Tcb} {W : View} (h : view u = W) (h1 : W.iss = t.iss)
    (h2 : W.irs = t.irs) (h3 : W.rcvNxt = t.rcvNxt) (h4 : W.rcvBuf = t.rcvBuf) (h5 : W.rcvCap = t.rcvCap)
    (h6 : W.peerFin = t.peerFin) : RecvSame t u :=
  ⟨(congrArg View.iss h).trans h1, (congrArg View.irs h).trans h2, (congrArg View.rcvNxt h).trans h3,
    (congrArg View.rcvBuf h).trans h4, (congrArg View.rcvCap h).trans h5,
    (congrArg View.peerFin h).trans h6⟩

theorem recvSame_trans {t u w : Tcb} (h1 : RecvSame t u) (h2 : RecvSame u w) : RecvSame t w :=
  ⟨h2.iss.trans h1.iss, h2.irs.trans h1.irs, h2.rcvNxt.trans h1.rcvNxt, h2.rcvBuf.trans h1.rcvBuf,
    h2.rcvCap.trans h1.rcvCap, h2.peerFin.trans h1.peerFin⟩

theorem RecvSame.rcvWnd {t u : Tcb} (h : RecvSame t u) : u.rcvWnd = t.rcvWnd := by
  simp only [Tcb.rcvWnd, h.rcvBuf, h.rcvCap]

/-- A segment that passed the first five checks in SYN-RECEIVED, ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2: our SYN is acknowledged, and the octets and FIN
`textCount` says are taken. -/
theorem otherProcess_inorder (cfg : Config) (now : Nat) (t : Tcb) (s : Segment)
    (hph : t.phase = .synReceived ∨ t.phase = .established ∨ t.phase = .finWait1 ∨ t.phase = .finWait2)
    (hpf : t.peerFin = false) (hsa : t.phase ≠ .synReceived → t.synAcked = true) :
    ∃ t', (Tcb.otherProcess cfg now t s).fate = .stays t' ∧ QuietExt t.log t'.log ∧
      t'.synAcked = true ∧ t'.iss = t.iss ∧ t'.irs = t.irs ∧ t'.rcvCap = t.rcvCap ∧
      t'.rcvNxt = t.rcvNxt + UInt32.ofNat ((Tcb.textCount t.rcvNxt t.rcvWnd s).1 +
        if (Tcb.textCount t.rcvNxt t.rcvWnd s).2 = true then 1 else 0) ∧
      t'.rcvBuf = t.rcvBuf ++ (s.data.drop (t.rcvNxt - s.firstDataSeq).toNat).take
        (Tcb.textCount t.rcvNxt t.rcvWnd s).1 ∧
      t'.peerFin = (Tcb.textCount t.rcvNxt t.rcvWnd s).2 ∧ t'.phase.synchronized = true ∧
      (t'.peerFin = true ↔
        (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .lastAck ∨ t'.phase = .timeWait)) := by
  -- Stage one: SYN-RECEIVED is established.
  obtain ⟨t1, ht1, h1sa, h1ph, h1rs, h1q⟩ : ∃ t1,
      (if t.phase = .synReceived then Tcb.establish cfg now t s else t) = t1 ∧ t1.synAcked = true ∧
      (t1.phase = .established ∨ t1.phase = .finWait1 ∨ t1.phase = .finWait2) ∧ RecvSame t t1 ∧
      QuietExt t.log t1.log := by
    split
    · rename_i h
      obtain ⟨hv, hph1, -, hq⟩ := establish_facts cfg now t s
      refine ⟨_, rfl, congrArg View.synAcked hv, ?_, ?_, hq⟩
      · rcases hph1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · exact recvSame_of_fields hv rfl rfl rfl rfl rfl rfl
    · rename_i h
      refine ⟨_, rfl, hsa h, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, qe_refl _⟩
      rcases hph with h' | h' | h' | h'
      · exact absurd h' h
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  -- Stage two: the ACK taken and the window.
  obtain ⟨hv2, h2q⟩ := ackStage_facts cfg now t1 s h1sa
  generalize ht2 : Tcb.takeWindow s (if Tcb.ackAcceptable t1 s.header.ack then
    Tcb.takeAck cfg now s.header.ack t1 else t1) = t2 at hv2 h2q
  have h2ph : t2.phase = t1.phase := congrArg View.phase hv2
  have h2sa : t2.synAcked = true := (congrArg View.synAcked hv2).trans h1sa
  have h2rs : RecvSame t1 t2 := recvSame_of_fields hv2 rfl rfl rfl rfl rfl rfl
  -- Stage three: our FIN acknowledged.
  obtain ⟨h3l, hv3, h3ph, -⟩ := finAckedStep_facts cfg now t2
  have h3ph' := h3ph (by rw [h2ph]; exact h1ph)
  generalize ht3 : Tcb.finAckedStep cfg now t2 = t3 at h3l hv3 h3ph h3ph'
  have h3rs : RecvSame t2 t3 := recvSame_of_fields hv3 rfl rfl rfl rfl rfl rfl
  have h3sa : t3.synAcked = t2.synAcked := congrArg View.synAcked hv3
  have hrs : RecvSame t t3 := recvSame_trans h1rs (recvSame_trans h2rs h3rs)
  -- The step itself.
  generalize hst : Tcb.otherProcess cfg now t s = st
  unfold Tcb.otherProcess at hst
  dsimp only at hst
  rw [ht1, ht2] at hst
  have hlast : (decide (t2.phase = .lastAck) && (t2.finSent && t2.finAcked)) = false := by
    rw [h2ph]; rcases h1ph with h | h | h <;> simp [h]
  simp only [hlast, Bool.false_eq_true, ↓reduceIte, ht3] at hst
  obtain ⟨t', hf, hq', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    textAndFin_takes cfg now t3 s _ h3ph' (by rw [hrs.peerFin, hpf])
  rw [hst] at hf
  refine ⟨t', hf, qe_trans h1q (qe_trans h2q (by rw [← h3l]; exact hq')), ?_, ?_, ?_, ?_, ?_, ?_, ?_, e11, e12⟩
  · rw [e1, h3sa, h2sa]
  · rw [e2, hrs.iss]
  · rw [e6, hrs.irs]
  · rw [e7, hrs.rcvCap]
  · rw [e8, hrs.rcvNxt, hrs.rcvWnd]
  · rw [e9, hrs.rcvBuf, hrs.rcvNxt, hrs.rcvWnd]
  · rw [e10, hrs.rcvNxt, hrs.rcvWnd]

/-- The record a step leaves, whatever its fate. -/
def fateTcb : Tcb.Fate → Tcb
  | .stays t => t
  | .toListen t => t
  | .gone t _ => t

/-- A segment that passed the first five checks past the peer's FIN: the
receive side is as it was; the record may be deleted (LAST-ACK). -/
theorem otherProcess_frozen (cfg : Config) (now : Nat) (t : Tcb) (s : Segment)
    (hph : t.phase = .closeWait ∨ t.phase = .closing ∨ t.phase = .lastAck ∨ t.phase = .timeWait)
    (hsa : t.synAcked = true) :
    ∃ t', fateTcb (Tcb.otherProcess cfg now t s).fate = t' ∧ QuietExt t.log t'.log ∧
      t'.synAcked = true ∧ RecvSame t t' ∧
      (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .lastAck ∨ t'.phase = .timeWait) := by
  have hnr : t.phase ≠ .synReceived := by rcases hph with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨hv2, h2q⟩ := ackStage_facts cfg now t s hsa
  generalize ht2 : Tcb.takeWindow s (if Tcb.ackAcceptable t s.header.ack then
    Tcb.takeAck cfg now s.header.ack t else t) = t2 at hv2 h2q
  have h2ph : t2.phase = t.phase := congrArg View.phase hv2
  have h2sa : t2.synAcked = true := (congrArg View.synAcked hv2).trans hsa
  have h2rs : RecvSame t t2 := recvSame_of_fields hv2 rfl rfl rfl rfl rfl rfl
  generalize hst : Tcb.otherProcess cfg now t s = st
  unfold Tcb.otherProcess at hst
  dsimp only at hst
  simp only [hnr, ↓reduceIte, ht2] at hst
  split at hst
  · subst hst
    exact ⟨t2, rfl, h2q, h2sa, h2rs, by rw [h2ph]; exact hph⟩
  · obtain ⟨h3l, hv3, -, h3ph⟩ := finAckedStep_facts cfg now t2
    have h3ph' := h3ph (by rw [h2ph]; exact hph)
    generalize ht3 : Tcb.finAckedStep cfg now t2 = t3 at h3l hv3 h3ph h3ph' hst
    obtain ⟨t', hf, hq', hv'⟩ := textAndFin_frozen cfg now t3 s _ h3ph'
    rw [hst] at hf
    refine ⟨t', by rw [hf]; rfl, qe_trans h2q (by rw [← h3l]; exact hq'), ?_, ?_, ?_⟩
    · exact (congrArg View.synAcked hv').trans ((congrArg View.synAcked hv3).trans h2sa)
    · exact recvSame_trans h2rs (recvSame_trans (recvSame_of_fields hv3 rfl rfl rfl rfl rfl rfl)
        (recvSame_of_fields hv' rfl rfl rfl rfl rfl rfl))
    · rw [show t'.phase = t3.phase from congrArg View.phase hv']; exact h3ph'

/-- SYN-SENT, the peer's <SYN,ACK>: established, and its text and FIN taken
from just past its SYN. -/
theorem synSent_ack (cfg : Config) (now : Nat) (t : Tcb) (s : Segment)
    (hack : s.header.flags.ack = true) (hpf : t.peerFin = false) :
    ∃ t', (Tcb.synSentProcess cfg now t s).fate = .stays t' ∧ QuietExt t.log t'.log ∧
      t'.synAcked = true ∧ t'.irs = s.header.seq ∧ t'.iss = t.iss ∧ t'.rcvCap = t.rcvCap ∧
      t'.rcvNxt = s.header.seq + 1 + UInt32.ofNat ((Tcb.textCount (s.header.seq + 1) t.rcvWnd s).1 +
        if (Tcb.textCount (s.header.seq + 1) t.rcvWnd s).2 = true then 1 else 0) ∧
      t'.rcvBuf = t.rcvBuf ++ (s.data.drop (s.header.seq + 1 - s.firstDataSeq).toNat).take
        (Tcb.textCount (s.header.seq + 1) t.rcvWnd s).1 ∧
      t'.peerFin = (Tcb.textCount (s.header.seq + 1) t.rcvWnd s).2 ∧ t'.phase.synchronized = true ∧
      (t'.peerFin = true ↔
        (t'.phase = .closeWait ∨ t'.phase = .closing ∨ t'.phase = .lastAck ∨ t'.phase = .timeWait)) := by
  generalize hst : Tcb.synSentProcess cfg now t s = st
  unfold Tcb.synSentProcess at hst
  simp only [hack, ↓reduceIte] at hst
  have hv0 : view (Tcb.synTaken t s) = { view t with irs := s.header.seq, rcvNxt := s.header.seq + 1 } := rfl
  have hl0 : (Tcb.synTaken t s).log = t.log := rfl
  generalize Tcb.synTaken t s = t1 at hst hv0 hl0
  have hv1 := view_takeAck cfg now s.header.ack t1
  have hq1 := qe_takeAck cfg now s.header.ack t1
  generalize Tcb.takeAck cfg now s.header.ack t1 = t2 at hv1 hq1 hst
  generalize ht3 : Tcb.congest cfg now { t2 with phase := .established, cwnd := Tcb.initialWindow (Tcb.effMss cfg t2) } = t3 at hst
  have hv3 : view t3 = { view t2 with phase := .established } := by rw [← ht3]; rfl
  have hq3 : QuietExt t2.log t3.log := by
    rw [← ht3, log_congest]; exact qe_snoc _ (qe_refl _) rfl rfl
  obtain ⟨t', hf, hq', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    textAndFin_takes cfg now t3 s [.opened]
      (Or.inl (congrArg View.phase hv3))
      ((congrArg View.peerFin hv3).trans ((congrArg View.peerFin hv1).trans
        ((congrArg View.peerFin hv0).trans hpf)))
  rw [hst] at hf
  have f2 : t3.synAcked = true := (congrArg View.synAcked hv3).trans (congrArg View.synAcked hv1)
  have f3 : t3.iss = t.iss :=
    (congrArg View.iss hv3).trans ((congrArg View.iss hv1).trans (congrArg View.iss hv0))
  have f7 : t3.irs = s.header.seq :=
    (congrArg View.irs hv3).trans ((congrArg View.irs hv1).trans (congrArg View.irs hv0))
  have f8 : t3.rcvNxt = s.header.seq + 1 :=
    (congrArg View.rcvNxt hv3).trans ((congrArg View.rcvNxt hv1).trans (congrArg View.rcvNxt hv0))
  have f9 : t3.rcvBuf = t.rcvBuf :=
    (congrArg View.rcvBuf hv3).trans ((congrArg View.rcvBuf hv1).trans (congrArg View.rcvBuf hv0))
  have f10 : t3.rcvCap = t.rcvCap :=
    (congrArg View.rcvCap hv3).trans ((congrArg View.rcvCap hv1).trans (congrArg View.rcvCap hv0))
  have fw : t3.rcvWnd = t.rcvWnd := by simp only [Tcb.rcvWnd, f9, f10]
  refine ⟨t', hf, by rw [← hl0]; exact qe_trans hq1 (qe_trans hq3 hq'), by rw [e1, f2], by rw [e6, f7],
    by rw [e2, f3],
    by rw [e7, f10], ?_, ?_, ?_, e11, e12⟩
  · rw [e8, f8, fw]
  · rw [e9, f9, f8, fw]
  · rw [e10, f8, fw]

/-! ## What the decision says about the segment -/

theorem action_synSent {t : Tcb} {s : Segment} (h : t.phase = .synSent) (hp : Tcb.action t s = .process) :
    s.header.flags.syn = true ∧ s.header.flags.rst = false ∧
    (s.header.flags.ack = true →
      (le32 s.header.ack t.iss || lt32 t.sndNxt s.header.ack) = false ∧ Tcb.synTextFits t s = true) := by
  unfold Tcb.action at hp
  simp only [h] at hp
  by_cases hA : (s.header.flags.ack && (le32 s.header.ack t.iss || lt32 t.sndNxt s.header.ack)) = true
  · simp only [hA, ↓reduceIte] at hp
    split at hp <;> cases hp
  · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hp
    by_cases hR : s.header.flags.rst = true
    · simp only [hR, ↓reduceIte] at hp
      split at hp <;> cases hp
    · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hS : s.header.flags.syn = true
      · simp only [hS, ↓reduceIte] at hp
        by_cases hF : (s.header.flags.ack && !Tcb.synTextFits t s) = true
        · simp only [hF, ↓reduceIte] at hp
          cases hp
        · refine ⟨hS, Bool.eq_false_iff.mpr hR, fun hk => ⟨?_, ?_⟩⟩
          · simp only [hk, Bool.true_and] at hA
            exact Bool.eq_false_iff.mpr hA
          · simp only [hk, Bool.true_and] at hF
            simpa using hF
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hp
        cases hp

theorem action_other {t : Tcb} {s : Segment} (h : t.phase ≠ .synSent) (hp : Tcb.action t s = .process) :
    acceptable t.rcvNxt t.rcvWnd s = true ∧ s.header.flags.rst = false ∧ s.header.flags.syn = false ∧
    s.header.flags.ack = true ∧ (t.phase = .synReceived → Tcb.ackAcceptable t s.header.ack = true) ∧
    lt32 t.sndNxt s.header.ack = false := by
  unfold Tcb.action at hp
  split at hp
  · rename_i hs; exact absurd hs h
  · by_cases hA : acceptable t.rcvNxt t.rcvWnd s = true
    · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hR : s.header.flags.rst = true
      · simp only [hR, ↓reduceIte] at hp
        split at hp
        · split at hp <;> cases hp
        · cases hp
      · simp only [hR, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hS : s.header.flags.syn = true
        · simp only [hS, ↓reduceIte] at hp
          split at hp <;> cases hp
        · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hp
          by_cases hK : s.header.flags.ack = true
          · simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
            by_cases hC : (decide (t.phase = .synReceived) && !Tcb.ackAcceptable t s.header.ack) = true
            · simp only [hC, ↓reduceIte] at hp
              cases hp
            · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp
              by_cases hL : lt32 t.sndNxt s.header.ack = true
              · simp only [hL, ↓reduceIte] at hp
                cases hp
              · refine ⟨hA, Bool.eq_false_iff.mpr hR, Bool.eq_false_iff.mpr hS, hK, fun hr => ?_,
                  Bool.eq_false_iff.mpr hL⟩
                simp only [hr, decide_true, Bool.true_and, Bool.not_eq_true'] at hC
                simpa using hC
          · simp only [hK, Bool.not_false, ↓reduceIte] at hp
            cases hp
    · simp only [hA, Bool.not_false, ↓reduceIte] at hp
      split at hp <;> cases hp

/-- SND.UNA < SEG.ACK =< SND.NXT with nothing past our SYN sent, or the
SYN-SENT test passed: the ACK is just past our SYN. -/
theorem ack_after_iss (iss ack : UInt32) (h : (le32 ack iss || lt32 (iss + 1) ack) = false) :
    ack = iss + 1 := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  unfold le32 at h1
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1
  obtain ⟨hne, hlt⟩ := h1
  rw [lt32_toNat] at hlt h2
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hlt h2
  apply UInt32.toNat_inj.mp
  have hne' : ack.toNat ≠ iss.toNat := fun e => hne (UInt32.toNat_inj.mp e)
  rw [UInt32.toNat_sub] at hlt
  rw [UInt32.toNat_sub, UInt32.toNat_add] at h2
  rw [UInt32.toNat_add]
  simp only [UInt32.toNat_ofNat] at h2 ⊢
  have := ack.toNat_lt
  have := iss.toNat_lt
  omega

/-! ## Segments this side forms -/

theorem rcvWnd_le (t : Tcb) : t.rcvWnd ≤ 65535 := Nat.min_le_right _ _

theorem shape_segment {t : Tcb} (seq ackNo : UInt32) (fl : Flags) (opts : List TcpOption) (data : Octets)
    (hopts : ∀ o ∈ opts, ∀ c, o ≠ .windowScale c)
    (hpeer : fl.ack = true → fl.rst = false → ackNo = t.rcvNxt ∧ (peerSyn (proj t.log)).isSome = true) :
    Shape (view t) t.log (t.segment seq ackNo fl opts data) := by
  refine ⟨?_, fun hk hr => ⟨(hpeer hk hr).1, window_toNat _ (rcvWnd_le t), (hpeer hk hr).2⟩⟩
  simp only [Tcb.segment, Segment.wsValues]
  rw [List.filterMap_eq_nil_iff]
  intro o ho
  cases o with
  | windowScale c => exact absurd rfl (hopts _ ho c)
  | _ => rfl

theorem shape_reset (v : View) (log : Log) (sp dp : UInt16) (s : Segment) :
    Shape v log (Tcb.resetFor sp dp s) := by
  refine ⟨rfl, fun _ hr => ?_⟩
  simp [Tcb.resetFor, Tcb.flags] at hr

theorem ok_emit {a : Agreed} {t : Tcb} (h : Ok a t) (cfg : Config) (now : Nat) (s : Segment)
    (hs : Shape (view t) t.log s) (hsnd : t.synAcked = true ∨ s.header.flags.rst = true) :
    Ok a (t.emit cfg now s) :=
  core_emit (v := view t) (log := t.log) h _ _ hs hsnd

theorem ok_qe {a : Agreed} {t u : Tcb} (h : Ok a t) (hv : view u = view t) (hq : QuietExt t.log u.log) :
    Ok a u := by
  unfold Ok
  rw [hv]
  exact core_qe h hq

/-! ## An arrival -/

theorem fin_phase_false {a : Agreed} {t : Tcb} (h : Ok a t)
    (hph : t.phase = .listen ∨ t.phase = .synSent ∨ t.phase = .synReceived ∨ t.phase = .established ∨
      t.phase = .finWait1 ∨ t.phase = .finWait2) : t.peerFin = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  have := h.fin.mp hf
  rcases hph with hp | hp | hp | hp | hp | hp <;> simp only [view, hp] at this <;>
    rcases this with h1 | h1 | h1 | h1 <;> cases h1

theorem fin_phase_true {a : Agreed} {t : Tcb} (h : Ok a t)
    (hph : t.phase = .closeWait ∨ t.phase = .closing ∨ t.phase = .lastAck ∨ t.phase = .timeWait) :
    t.peerFin = true :=
  h.fin.mpr hph

/-- An arrival at a record past LISTEN keeps the relation, whatever becomes
of the record. -/
theorem arrive_ok (a : Agreed) (cfg : Config) (now : Nat) (t : Tcb) (e : Arrival) (bytes : Octets)
    (m : RecvMore) (hg : Good a t) (hnl : t.phase ≠ .listen) (hlen : e.segment.data.length ≤ 65535) :
    Ok a (fateTcb (Tcb.arrive cfg now t e bytes m).fate) := by
  obtain ⟨hok, hset⟩ := hg
  unfold Tcb.arrive
  dsimp only
  generalize hact : Tcb.action t e.segment = act
  have hunp : act ≠ .process → Ok a (t.note (.received (Tcb.rxOf now t e bytes act) m)) :=
    fun h => core_unprocessed (v := view t) (log := t.log) hok _ m h rfl rfl
  cases act with
  | dropSilent => exact hunp (by decide)
  | replyAck =>
    have h := hunp (by decide)
    dsimp only [fateTcb, Tcb.Step.keep]
    split
    · exact h
    · exact h
  | replyRst => exact ok_emit (hunp (by decide)) cfg now _ (shape_reset _ _ _ _ _) (Or.inr rfl)
  | reset =>
    show Ok a ((t.note (.received (Tcb.rxOf now t e bytes .reset) m)).say now .Aborted)
    exact ok_qe (hunp (by decide)) (view_say _ _ _) (qe_say _ _ _ _ (qe_refl _))
  | toListen => exact hunp (by decide)
  | rstClose => exact hunp (by decide)
  | reopen => exact hunp (by decide)
  | process =>
    have hnp : (t.note (.received (Tcb.rxOf now t e bytes .process) m)).phase = t.phase := rfl
    rw [hnp]
    have hpr : (Tcb.rxOf now t e bytes .process).d.action = .process := rfl
    have hseg : (Tcb.rxOf now t e bytes .process).seg = e.segment := rfl
    cases hph : t.phase with
    | listen => exact absurd hph hnl
    | synSent =>
      obtain ⟨hsyn, -, hacks⟩ := action_synSent hph hact
      obtain ⟨-, hun⟩ := hok.early (Or.inr hph)
      obtain ⟨hu, hb⟩ := hok.beforeAck hun
      have hss : t.synSent = true := hset (Or.inl hph)
      obtain ⟨hi, hua, hn, hsn⟩ : (sndState a (proj t.log)).iss = some t.iss ∧
          (sndState a (proj t.log)).una = t.iss ∧ (sndState a (proj t.log)).nxt = t.iss + 1 ∧
          t.sndNxt = t.iss + 1 := by
        rcases hb with ⟨-, -, hs⟩ | hb
        · simp only [view, hss] at hs; cases hs
        · exact hb
      have hpf : t.peerFin = false := fin_phase_false hok (Or.inr (Or.inl hph))
      have hver : (Tcb.rxOf now t e bytes .process).d.verdict = .accept := by
        simp [Tcb.rxOf, hph]
      show Ok a (fateTcb (Tcb.synSentProcess cfg now (t.note _) e.segment).fate)
      by_cases hk : e.segment.header.flags.ack = true
      · obtain ⟨hA, hfit⟩ := hacks hk
        rw [hsn] at hA
        have hackn := ack_after_iss t.iss e.segment.header.ack hA
        obtain ⟨t', hf, hq', e1, e2, -, -, e5, e6, e7, e8, e9⟩ :=
          synSent_ack cfg now (t.note (.received (Tcb.rxOf now t e bytes .process) m)) e.segment hk hpf
        rw [hf]
        have hfit' : e.segment.data.length + (if e.segment.header.flags.fin then 1 else 0) ≤ t.rcvWnd := by
          simpa [Tcb.synTextFits] using hfit
        have hc := core_first (v := view t) (v' := view t') (log := t.log) hok hss hph
          (Tcb.rxOf now t e bytes .process) m hpr hver rfl hsyn hk hackn hlen hfit' e1 e2 e8 e9 e5 e6 e7
        exact core_qe hc hq'
      · have hk' : e.segment.header.flags.ack = false := Bool.eq_false_iff.mpr hk
        unfold Tcb.synSentProcess
        simp only [hk', Bool.false_eq_true, ↓reduceIte]
        exact core_peerSyn (v := view t) (log := t.log) hok (Or.inr hph) _ m hpr hver rfl hsyn hk' hlen
          rfl hun ⟨hu, Or.inr ⟨hi, hua, hn, hsn⟩⟩ rfl rfl rfl hpf
    | synReceived | established | finWait1 | finWait2 =>
      have hnss : t.phase ≠ .synSent := by rw [hph]; decide
      obtain ⟨hacc, -, hsyn, hk, hrc, -⟩ := action_other hnss hact
      have hph' : t.phase = .synReceived ∨ t.phase = .established ∨ t.phase = .finWait1 ∨
          t.phase = .finWait2 := by rw [hph]; simp
      have hpf : t.peerFin = false := fin_phase_false hok (by rcases hph' with h | h | h | h <;> simp [h])
      have hsa : t.phase ≠ .synReceived → t.synAcked = true := fun h =>
        (hok.sync (by rcases hph' with h' | h' | h' | h' <;> simp_all [view, TcpModel.Phase.synchronized])).1
      have hver : (Tcb.rxOf now t e bytes .process).d.verdict = .accept := by
        simp [Tcb.rxOf, hacc]
      have hacc' : t.phase = .synReceived →
          lt32 t.iss e.segment.header.ack = true ∧ le32 e.segment.header.ack (t.iss + 1) = true := by
        intro hr
        have hun := (hok.rcvd hr).2
        obtain ⟨hu, hb⟩ := hok.beforeAck hun
        have hss : t.synSent = true := hset (Or.inr hr)
        obtain ⟨-, -, -, hsn⟩ : (sndState a (proj t.log)).iss = some t.iss ∧
            (sndState a (proj t.log)).una = t.iss ∧ (sndState a (proj t.log)).nxt = t.iss + 1 ∧
            t.sndNxt = t.iss + 1 := by
          rcases hb with ⟨-, -, hs⟩ | hb
          · simp only [view, hss] at hs; cases hs
          · exact hb
        have := hrc hr
        simp only [Tcb.ackAcceptable, Bool.and_eq_true] at this
        simp only [view] at hu
        rw [hu, hsn] at this
        exact this
      show Ok a (fateTcb (Tcb.otherProcess cfg now (t.note _) e.segment).fate)
      obtain ⟨t', hf, hq', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ :=
        otherProcess_inorder cfg now (t.note (.received (Tcb.rxOf now t e bytes .process) m)) e.segment
          hph' hpf hsa
      rw [hf]
      have hc := core_inorder (v := view t) (v' := view t') (log := t.log) hok
        (fun hr => hset (Or.inr hr)) (Tcb.rxOf now t e bytes .process) m hpr hver rfl rfl rfl hsyn hk hlen
        (by rcases hph' with h | h | h | h
            · exact Or.inl h
            all_goals exact Or.inr (by simp [view, h, TcpModel.Phase.synchronized]))
        hacc' hpf e1 e3 e4 e8 e9 e5 e6 e7
      exact core_qe hc hq'
    | closeWait | closing | lastAck | timeWait =>
      have hnss : t.phase ≠ .synSent := by rw [hph]; decide
      obtain ⟨-, -, hsyn, hk, -, -⟩ := action_other hnss hact
      have hph' : t.phase = .closeWait ∨ t.phase = .closing ∨ t.phase = .lastAck ∨ t.phase = .timeWait := by
        rw [hph]; simp
      have hpf : t.peerFin = true := fin_phase_true hok hph'
      have hsync : (view t).phase.synchronized = true := by
        rcases hph' with h | h | h | h <;> simp [view, h, TcpModel.Phase.synchronized]
      have hsa : t.synAcked = true := (hok.sync hsync).1
      show Ok a (fateTcb (Tcb.otherProcess cfg now (t.note _) e.segment).fate)
      obtain ⟨t', hf, hq', e1, hrs, e3⟩ :=
        otherProcess_frozen cfg now (t.note (.received (Tcb.rxOf now t e bytes .process) m)) e.segment
          hph' hsa
      rw [hf]
      have hc := core_frozen (v := view t) (v' := view t') (log := t.log) hok
        (fun hr => by change t.phase = _ at hr; rw [hph] at hr; cases hr) (Tcb.rxOf now t e bytes .process) m
        hpr rfl rfl hsyn hk hsync hpf e1 hrs.irs hrs.rcvCap
        (by rcases e3 with h | h | h | h <;> simp [view, h, TcpModel.Phase.synchronized])
        ⟨fun _ => e3, fun _ => hrs.peerFin.trans hpf⟩
        hrs.rcvNxt hrs.rcvBuf (hrs.peerFin.trans hpf)
      exact core_qe hc hq'

/-! ## The send pass -/

theorem ok_snd {a : Agreed} {t u : Tcb} (h : Ok a t) (hsa : t.synAcked = true) (h1 : u.phase = t.phase)
    (h2 : u.synAcked = t.synAcked) (h3 : u.irs = t.irs) (h4 : u.rcvNxt = t.rcvNxt) (h5 : u.rcvBuf = t.rcvBuf)
    (h6 : u.rcvCap = t.rcvCap) (h7 : u.peerFin = t.peerFin) (hl : u.log = t.log) : Ok a u := by
  unfold Ok
  rw [hl]
  exact core_snd h hsa h1 h2 h3 h4 h5 h6 h7

/-- What the send pass keeps: the state, our SYN's acknowledgment, the
receive side. -/
structure Keeps (t u : Tcb) : Prop where
  phase : u.phase = t.phase
  synAcked : u.synAcked = t.synAcked
  recv : RecvSame t u

theorem keeps_refl (t : Tcb) : Keeps t t := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem keeps_trans {t u w : Tcb} (h1 : Keeps t u) (h2 : Keeps u w) : Keeps t w :=
  ⟨h2.phase.trans h1.phase, h2.synAcked.trans h1.synAcked, recvSame_trans h1.recv h2.recv⟩

theorem no_ws_none (o : TcpOption) (h : o ∈ ([] : List TcpOption)) (c : UInt8) : o ≠ .windowScale c := by
  simp at h

/-- A segment of a synchronized connection, sent: the relation holds, with
the send-side fields moved. -/
theorem ok_send_seg {a : Agreed} {t u : Tcb} (h : Ok a t) (hsync : t.phase.synchronized = true)
    (cfg : Config) (now : Nat) (seq : UInt32) (fl : Flags) (data : Octets)
    (hk : Keeps (t.emit cfg now (t.segment seq t.rcvNxt fl [] data)) u)
    (hl : u.log = (t.emit cfg now (t.segment seq t.rcvNxt fl [] data)).log) : Ok a u := by
  have hs := h.sync hsync
  have he := ok_emit h cfg now _ (shape_segment seq t.rcvNxt fl [] data no_ws_none
    (fun _ _ => ⟨rfl, hs.2⟩)) (Or.inl hs.1)
  exact ok_snd he hs.1 hk.phase hk.synAcked hk.recv.irs hk.recv.rcvNxt hk.recv.rcvBuf hk.recv.rcvCap
    hk.recv.peerFin hl

theorem keeps_arm {t x : Tcb} (now : Nat) (h : Keeps t x) : Keeps t (Tcb.arm now x) := by
  have hv := view_arm now x
  exact ⟨(congrArg View.phase hv).trans h.phase, (congrArg View.synAcked hv).trans h.synAcked,
    recvSame_trans h.recv (recvSame_of_fields hv rfl rfl rfl rfl rfl rfl)⟩

theorem ok_arm {a : Agreed} {x : Tcb} (now : Nat) (h : Ok a x) : Ok a (Tcb.arm now x) := by
  unfold Ok; rw [view_arm, log_arm]; exact h

theorem sendData_ok (a : Agreed) (cfg : Config) (now : Nat) :
    ∀ (fuel : Nat) (t : Tcb) (acc : List Segment), Ok a t → t.phase.synchronized = true →
      Ok a (Tcb.sendData cfg now fuel t acc).tcb ∧ Keeps t (Tcb.sendData cfg now fuel t acc).tcb := by
  intro fuel
  induction fuel with
  | zero => intro t acc h _; exact ⟨h, keeps_refl t⟩
  | succ f ih =>
    intro t acc h hsync
    unfold Tcb.sendData
    dsimp only
    split
    · exact ⟨h, keeps_refl t⟩
    · have step : ∀ (x : Tcb) (acc' : List Segment), Keeps t x → Ok a x →
          Ok a (Tcb.sendData cfg now f x acc').tcb ∧ Keeps t (Tcb.sendData cfg now f x acc').tcb :=
        fun x acc' hk hok =>
          let hh := ih x acc' hok (by rw [hk.phase]; exact hsync)
          ⟨hh.1, keeps_trans hk hh.2⟩
      exact step _ _ (keeps_arm now ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
        (ok_arm now (ok_send_seg h hsync cfg now _ _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl))

theorem finOut_ok (a : Agreed) (cfg : Config) (now : Nat) (o : Tcb.Out) (h : Ok a o.tcb)
    (hsync : o.tcb.phase.synchronized = true) :
    Ok a (Tcb.finOut cfg now o).tcb ∧ Keeps o.tcb (Tcb.finOut cfg now o).tcb := by
  unfold Tcb.finOut
  dsimp only
  split
  · exact ⟨ok_arm now (ok_send_seg h hsync cfg now _ _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl),
      keeps_arm now ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · exact ⟨h, keeps_refl _⟩

theorem ackOut_ok (a : Agreed) (cfg : Config) (now : Nat) (o : Tcb.Out) (h : Ok a o.tcb)
    (hsync : o.tcb.phase.synchronized = true) :
    Ok a (Tcb.ackOut cfg now o).tcb ∧ Keeps o.tcb (Tcb.ackOut cfg now o).tcb := by
  obtain ⟨t1, ht1, h1, k1⟩ : ∃ t1, (if o.tcb.sndOff < o.tcb.sndBuf.length && o.tcb.flight = 0 then
      Tcb.arm now o.tcb else o.tcb) = t1 ∧ Ok a t1 ∧ Keeps o.tcb t1 := by
    split
    · exact ⟨_, rfl, ok_arm now h, keeps_arm now (keeps_refl _)⟩
    · exact ⟨_, rfl, h, keeps_refl _⟩
  have hs1 : t1.phase.synchronized = true := by rw [k1.phase]; exact hsync
  unfold Tcb.ackOut
  dsimp only
  rw [ht1]
  split
  · exact ⟨ok_send_seg h1 hs1 cfg now _ _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl,
      keeps_trans k1 ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · exact ⟨h1, keeps_trans k1 ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

theorem mss_not_ws (cfg : Config) (o : TcpOption) (h : o ∈ [Tcb.mssOption cfg]) (c : UInt8) :
    o ≠ .windowScale c := by
  rw [List.mem_singleton] at h
  subst h
  simp [Tcb.mssOption]

theorem shape_syn {a : Agreed} {t : Tcb} (h : Ok a t) (cfg : Config)
    (hph : t.phase = .synSent ∨ t.phase = .synReceived) :
    Shape (view t) t.log (Tcb.synSegment cfg t) := by
  unfold Tcb.synSegment
  split
  · exact shape_segment _ _ _ _ _ (mss_not_ws cfg) (fun hk => by simp [Tcb.flags] at hk)
  · rename_i hs
    have hr : t.phase = .synReceived := by rcases hph with hp | hp; exact absurd hp hs; exact hp
    exact shape_segment _ _ _ _ _ (mss_not_ws cfg) (fun _ _ => ⟨rfl, (h.rcvd hr).1⟩)

/-- The send pass leaves every record good: the relation holds after it,
and in SYN-SENT and SYN-RECEIVED our SYN has gone out. -/
theorem output_good (a : Agreed) (cfg : Config) (now : Nat) (t : Tcb) (h : Ok a t) :
    Good a (Tcb.output cfg now t).tcb := by
  unfold Tcb.output
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨hph, -⟩ := hc
    have hun : t.synAcked = false := by
      rcases hph with hp | hp
      · exact (h.early (Or.inr hp)).2
      · exact (h.rcvd hp).2
    have hnl : (view t).phase ≠ .listen := by
      rcases hph with hp | hp <;> simp [view, hp]
    have hsyn : (Tcb.synSegment cfg t).header.flags.syn = true := by unfold Tcb.synSegment; split <;> rfl
    have hrst : (Tcb.synSegment cfg t).header.flags.rst = false := by unfold Tcb.synSegment; split <;> rfl
    have hseq : (Tcb.synSegment cfg t).header.seq = t.iss := by unfold Tcb.synSegment; split <;> rfl
    have hlen : (Tcb.synSegment cfg t).segLen = 1 := by unfold Tcb.synSegment; split <;> rfl
    refine ⟨ok_arm now ?_, fun _ => by dsimp only; exact congrArg View.synSent (view_arm now _)⟩
    exact core_emit_syn (v := view t) (log := t.log) h _ _ (shape_syn h cfg hph) hun hnl hsyn hrst hseq hlen
  · split
    · rename_i hc1 hc2
      refine ⟨h, fun hp => ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc1
      by_contra hn
      exact hc1 ⟨hp, Bool.eq_false_iff.mpr hn⟩
    · rename_i hc2
      have hsync : t.phase.synchronized = true := by simpa using hc2
      obtain ⟨h1, k1⟩ := sendData_ok a cfg now t.sndBuf.length t [] h hsync
      obtain ⟨h2, k2⟩ := finOut_ok a cfg now _ h1 (by rw [k1.phase]; exact hsync)
      obtain ⟨h3, k3⟩ := ackOut_ok a cfg now _ h2 (by rw [k2.phase, k1.phase]; exact hsync)
      refine ⟨h3, fun hp => ?_⟩
      rw [k3.phase, k2.phase, k1.phase] at hp
      rcases hp with hp | hp <;> rw [hp] at hsync <;> cases hsync

/-! ## The application's calls -/

theorem ok_note {a : Agreed} {t : Tcb} (h : Ok a t) (e : Entry Message) (he : e.event? = none)
    (hq : quiet e = true) : Ok a (t.note e) :=
  ok_qe h rfl (qe_snoc e (qe_refl _) he hq)

theorem send_ok (a : Agreed) (now count : Nat) (urgent push : Bool) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.send now count urgent push t).fate) := by
  unfold Tcb.send
  dsimp only
  repeat' split
  all_goals exact ok_qe h rfl (qe_snoc _ (qe_refl _) rfl rfl)

theorem receive_ok (a : Agreed) (now count : Nat) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.receive now count t).fate) := by
  unfold Tcb.receive
  split
  · exact ok_note h _ rfl rfl
  · rename_i hc
    have hr : Ok a { t.note (.user now (.receive (t.rcvBuf.take count))) with rcvBuf := t.rcvBuf.drop count } :=
      core_receive (v := view t) (log := t.log) h now count (by simp only [view]; omega)
    dsimp only [fateTcb, Tcb.Step.keep]
    split
    · exact hr
    · exact hr

theorem close_ok (a : Agreed) (now : Nat) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.close now t).fate) := by
  have h' : Ok a (t.note (.user now .close)) := ok_note h _ rfl rfl
  unfold Tcb.close
  dsimp only
  split
  · exact ok_note h _ rfl rfl
  · split
    · exact h'
    · exact h'
    · exact h'
    · rename_i hph
      exact core_close (v := view (t.note (.user now .close))) h' .finWait1 (Or.inl ⟨hph, rfl⟩)
    · rename_i hph
      exact core_close (v := view (t.note (.user now .close))) h' .lastAck (Or.inr ⟨hph, rfl⟩)
    · exact ok_note h _ rfl rfl

theorem abort_ok (a : Agreed) (cfg : Config) (now : Nat) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.abort cfg now t).fate) := by
  have h' : Ok a (t.note (.user now .abort)) := ok_note h _ rfl rfl
  unfold Tcb.abort
  dsimp only
  split
  · exact h'
  · exact h'
  · exact h'
  · exact h'
  · exact h'
  · exact ok_emit h' cfg now _ (shape_segment _ _ _ _ _ no_ws_none (fun hk => by simp [Tcb.flags] at hk))
      (Or.inr rfl)

/-! ## The timers -/

theorem shape_transport {v v' : View} {log log' : Log} {s : Segment} (h : Shape v log s)
    (h1 : v'.rcvNxt = v.rcvNxt) (h2 : v'.rcvWnd = v.rcvWnd)
    (h3 : peerSyn (proj log') = peerSyn (proj log)) : Shape v' log' s :=
  ⟨h.ws, fun hk hr => ⟨by rw [h1]; exact (h.ack hk hr).1, by rw [h2]; exact (h.ack hk hr).2.1,
    by rw [h3]; exact (h.ack hk hr).2.2⟩⟩

theorem peerSyn_qe {l l' : Log} (h : QuietExt l l') : peerSyn (proj l') = peerSyn (proj l) := by
  obtain ⟨L, rfl, hL⟩ := h
  rw [proj_quiets l L fun e he => (hL e he).1]

theorem backoff_facts (cfg : Config) (now : Nat) (t : Tcb) :
    view (Tcb.backoff cfg now t) = view t ∧ QuietExt t.log (Tcb.backoff cfg now t).log := by
  unfold Tcb.backoff
  dsimp only
  split
  · exact ⟨rfl, by rw [log_congest]; exact qe_snoc _ (qe_refl _) rfl rfl⟩
  · exact ⟨rfl, qe_refl _⟩

theorem adviseR1_facts (now : Nat) (t : Tcb) :
    view (Tcb.adviseR1 now t) = view t ∧ QuietExt t.log (Tcb.adviseR1 now t).log := by
  unfold Tcb.adviseR1
  exact ⟨by rw [view_say]; rfl, qe_say _ _ _ _ (qe_snoc _ (qe_refl _) rfl rfl)⟩

theorem front_facts {a : Agreed} {t : Tcb} (h : Ok a t) (cfg : Config) (s : Segment)
    (hf : Tcb.front cfg t = some s) :
    Shape (view t) t.log s ∧
      (t.synAcked = true ∨ (t.synAcked = false ∧ s.header.flags.syn = true ∧ s.header.flags.rst = false ∧
        s.header.seq = t.iss ∧ s.segLen = 1 ∧ t.synSent = true ∧ t.phase ≠ .listen ∧
        t.sndNxt = t.iss + 1)) := by
  unfold Tcb.front at hf
  by_cases hun : t.synAcked = false
  · simp only [hun, Bool.not_false, ↓reduceIte] at hf
    by_cases hss : t.synSent = true
    · simp only [hss, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      obtain ⟨-, hb⟩ := h.beforeAck hun
      obtain ⟨hi, -, -, hsn⟩ : (sndState a (proj t.log)).iss = some t.iss ∧
          (sndState a (proj t.log)).una = t.iss ∧ (sndState a (proj t.log)).nxt = t.iss + 1 ∧
          t.sndNxt = t.iss + 1 := by
        rcases hb with ⟨-, -, hs⟩ | hb
        · simp only [view] at hs; rw [hss] at hs; cases hs
        · exact hb
      have hph : t.phase = .synSent ∨ t.phase = .synReceived := by
        cases hp : t.phase
        case listen =>
          have := h.listen (by simp [view, hp])
          rw [this] at hi; cases hi
        case synSent => exact Or.inl rfl
        case synReceived => exact Or.inr rfl
        all_goals exact absurd (h.sync (by simp [view, hp, TcpModel.Phase.synchronized])).1 (by simp [view, hun])
      refine ⟨shape_syn h cfg hph, Or.inr ⟨hun, ?_, ?_, ?_, ?_, hss, ?_, hsn⟩⟩
      · unfold Tcb.synSegment; split <;> rfl
      · unfold Tcb.synSegment; split <;> rfl
      · unfold Tcb.synSegment; split <;> rfl
      · unfold Tcb.synSegment; split <;> rfl
      · rcases hph with hp | hp <;> rw [hp] <;> decide
    · simp only [hss, Bool.false_eq_true, ↓reduceIte] at hf
      cases hf
  · have hsa : t.synAcked = true := by simpa using hun
    simp only [hsa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
    have hps : (peerSyn (proj t.log)).isSome = true := by
      cases hp : t.phase
      case listen => exact absurd ((h.early (Or.inl (by simp [view, hp]))).2.symm.trans hsa) Bool.false_ne_true
      case synSent => exact absurd ((h.early (Or.inr (by simp [view, hp]))).2.symm.trans hsa) Bool.false_ne_true
      case synReceived => exact absurd ((h.rcvd (by simp [view, hp])).2.symm.trans hsa) Bool.false_ne_true
      all_goals exact (h.sync (by simp [view, hp, TcpModel.Phase.synchronized])).2
    split at hf
    · rw [Option.some.injEq] at hf
      subst hf
      exact ⟨shape_segment _ _ _ _ _ no_ws_none (fun _ _ => ⟨rfl, hps⟩), Or.inl hsa⟩
    · split at hf
      · rw [Option.some.injEq] at hf
        subst hf
        exact ⟨shape_segment _ _ _ _ _ no_ws_none (fun _ _ => ⟨rfl, hps⟩), Or.inl hsa⟩
      · cases hf

/-- The retransmission timer expires: the front segment again (or a probe),
or the connection closes at R2. -/
theorem retransmit_ok (a : Agreed) (cfg : Config) (now : Nat) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.retransmit cfg now t).1.fate) := by
  unfold Tcb.retransmit
  split
  · rename_i s hfront
    obtain ⟨hs, hsnd⟩ := front_facts h cfg s hfront
    have h1 : Ok a (t.note (.timerExpired now)) := ok_note h _ rfl rfl
    dsimp only
    split
    · show Ok a (Tcb.say now .ExcessiveRetransmission (t.note (.timerExpired now)))
      exact ok_qe h1 (view_say _ _ _) (qe_say _ _ _ _ (qe_refl _))
    · obtain ⟨t', ht', hv', hq'⟩ : ∃ t', (if (t.note (.timerExpired now)).sends + 1 = cfg.r1 then
          Tcb.adviseR1 now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          else Tcb.backoff cfg now (t.note (.timerExpired now))) = t' ∧
          view t' = view t ∧ QuietExt t.log t'.log := by
        obtain ⟨hv1, hq1⟩ := backoff_facts cfg now (t.note (.timerExpired now))
        split
        · obtain ⟨hv2, hq2⟩ := adviseR1_facts now (Tcb.backoff cfg now (t.note (.timerExpired now)))
          exact ⟨_, rfl, hv2.trans hv1, qe_trans (qe_snoc _ (qe_refl _) rfl rfl) (qe_trans hq1 hq2)⟩
        · exact ⟨_, rfl, hv1, qe_trans (qe_snoc _ (qe_refl _) rfl rfl) hq1⟩
      rw [ht']
      show Ok a (Tcb.arm now (t'.emit cfg now s))
      have ht'ok : Ok a t' := ok_qe h hv' hq'
      have hs' : Shape (view t') t'.log s :=
        shape_transport hs (congrArg View.rcvNxt hv') (congrArg View.rcvWnd hv') (peerSyn_qe hq')
      apply ok_arm
      rcases hsnd with hsa | ⟨hun, hsyn, hrst, hseq, hlen, hss, hnl, hsn⟩
      · exact ok_emit ht'ok cfg now s hs' (Or.inl ((congrArg View.synAcked hv').trans hsa))
      · have heq : ({ view t' with sndNxt := (view t').iss + 1, synSent := true } : View) = view t' := by
          rw [hv']
          simp only [view, hsn, hss]
        have hc : Core a { view t' with sndNxt := (view t').iss + 1, synSent := true }
            (t'.log ++ [Tcb.sentEntry cfg now t' t'.local'.address t'.remote.address s]) :=
          core_emit_syn (v := view t') (log := t'.log) ht'ok _ _ hs'
            (by rw [hv']; exact hun) (by rw [hv']; exact hnl) hsyn hrst
            (by rw [hv']; exact hseq) hlen
        rw [heq] at hc
        exact hc
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      dsimp only [fateTcb, Tcb.Step.keep]
      apply ok_arm
      exact ok_send_seg h hc.2 cfg now _ _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl
    · exact h

theorem tick_ok (a : Agreed) (cfg : Config) (now : Nat) (t : Tcb) (h : Ok a t) :
    Ok a (fateTcb (Tcb.tick cfg now t).1.fate) := by
  unfold Tcb.tick
  repeat' split
  all_goals first
    | exact h
    | exact retransmit_ok a cfg now t h

/-! ## A record in LISTEN, and a record made -/

/-- A segment a record in LISTEN takes but does not open on: dropped or
answered with a reset. -/
theorem listen_unprocessed_ok {a : Agreed} {t : Tcb} (h : Ok a t) (now : Nat) (e : Arrival) (bytes : Octets)
    (m : RecvMore) (act : RxAction) (hact : act ≠ .process) :
    Ok a (t.note (.received (Tcb.rxOf now t e bytes act) m)) :=
  core_unprocessed (v := view t) (log := t.log) h _ m hact rfl rfl

theorem listen_reset_ok {a : Agreed} {t : Tcb} (h : Ok a t) (cfg : Config) (now : Nat) (e : Arrival)
    (bytes : Octets) (m : RecvMore) (src dst : Address) (sp dp : UInt16) (s : Segment) :
    Ok a ((t.note (.received (Tcb.rxOf now t e bytes .replyRst) m)).note
      (Tcb.sentEntry cfg now t src dst (Tcb.resetFor sp dp s))) :=
  core_emit (v := view t) (log := t.log ++ [_]) (listen_unprocessed_ok h now e bytes m _ (by decide)) _ _
    (shape_reset _ _ _ _ _) (Or.inr rfl)

/-- The peer's <SYN> to a record in LISTEN: the record becomes the
connection it opens, in SYN-RECEIVED. -/
theorem listenSyn_ok {a : Agreed} {t : Tcb} (h : Ok a t) (hph : t.phase = .listen) (cfg : Config)
    (now : Nat) (e : Arrival) (bytes : Octets) (m : RecvMore) (l r : Socket)
    (hsyn : e.segment.header.flags.syn = true) (hack : e.segment.header.flags.ack = false)
    (hlen : e.segment.data.length ≤ 65535) :
    Ok a (Tcb.listenSyn cfg now (t.note (.received (Tcb.rxOf now t e bytes .process) m)) l r e.segment) := by
  obtain ⟨-, hun⟩ := h.early (Or.inl hph)
  have hiss := h.listen hph
  have hpf : t.peerFin = false := fin_phase_false h (Or.inl hph)
  have hver : (Tcb.rxOf now t e bytes .process).d.verdict = .accept := by simp [Tcb.rxOf, hph]
  exact core_peerSyn (v := view t) (log := t.log) h (Or.inl hph) _ m rfl hver rfl hsyn hack hlen rfl rfl
    ⟨rfl, Or.inl ⟨hiss, rfl, rfl⟩⟩ rfl rfl rfl hpf

/-- A record just made by an OPEN, its log holding the OPEN. -/
theorem fresh_ok (a : Agreed) (cfg : Config) (phase : TcpModel.Phase) (passive : Bool) (l r : Socket)
    (iss : UInt32) (recv send : Buffer) (log : Log) (hlog : Quiet log)
    (hph : phase = .listen ∨ phase = .synSent) :
    Ok a (Tcb.fresh cfg phase passive l r iss recv send log) :=
  core_fresh a _ log hlog hph rfl rfl rfl rfl rfl rfl

theorem fresh_settled (cfg : Config) (passive : Bool) (l r : Socket) (iss : UInt32) (recv send : Buffer)
    (log : Log) : Settled (Tcb.fresh cfg .listen passive l r iss recv send log) := by
  intro hp
  rcases hp with hp | hp <;> cases hp

end TcpModel.Steps
