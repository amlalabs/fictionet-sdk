import TcpModel.ReceiveSim
import TcpModel.Host

/-! # What every record's RFC log says about its control block

`Core a v log` relates a record's control block (the fields of it the log
speaks of, `View`) to its RFC log, read with `rfc/tcp`'s own functions
(`sndState`, `peerSyn`, `receiveState`, `rcvdData`, `sentAcks`,
`receivedStream`), and carries `ReceiveDataOk` of the log. Every step of the
model keeps it (`TcpModel.Steps`), which gives `ReceiveDataOk` of every
record's log in every reachable state.

* The send side, as far as the receive side needs it: SND.UNA and SND.NXT
  agree with the log until our SYN is acknowledged, and then the log knows
  it is (`sndState`'s `synAcked`).
* The state: the synchronized states have had the peer's SYN and our SYN's
  acknowledgment; LISTEN and SYN-SENT have had neither; the peer's FIN was
  taken exactly in CLOSE-WAIT, CLOSING, LAST-ACK and TIME-WAIT.
* The receive side: RCV.NXT is `rfc/tcp`'s, nothing is queued, `rcvdData`
  counts exactly the octets taken in order (those RECEIVE returned, then
  those ready), `rfc/tcp`'s receiver octets (`recvOctets`) hold nothing out
  of order and have exactly those octets as the stream RCV.NXT advanced
  over (`Octs`), and every window this side announced ends no later than
  RCV.NXT + RCV.WND (`Acks`). -/

namespace TcpModel.Inv

open TcpProtoSpec TcpProtoSpec.SendStream TcpModel.LogFacts TcpModel.ReceiveSim

/-- The fields of a control block the RFC log is related to. -/
structure View where
  phase : TcpModel.Phase
  synAcked : Bool
  iss : UInt32
  sndUna : UInt32
  sndNxt : UInt32
  synSent : Bool
  irs : UInt32
  rcvNxt : UInt32
  rcvBuf : Octets
  rcvCap : Nat
  peerFin : Bool

/-- A control block's view. -/
def view (t : Tcb) : View :=
  ⟨t.phase, t.synAcked, t.iss, t.sndUna, t.sndNxt, t.synSent, t.irs, t.rcvNxt, t.rcvBuf, t.rcvCap,
    t.peerFin⟩

/-- RCV.WND, as `Tcb.rcvWnd`. -/
def View.rcvWnd (v : View) : Nat := min (v.rcvCap - v.rcvBuf.length) 65535

theorem view_rcvWnd (t : Tcb) : (view t).rcvWnd = t.rcvWnd := rfl

/-- The octets taken in order: those RECEIVE returned, then those ready. -/
def stream (log : Log) (v : View) : Octets := receivedStream log ++ v.rcvBuf

/-- `rfc/tcp`'s receiver octets after the log (`recvOctets`): nothing held
out of order, and the stream RCV.NXT advanced over is the octets taken in
order, each the octet the receiver took at its sequence number while it was
new. -/
def Octs (a : Agreed) (log : Log) (v : View) : Prop :=
  recvOctets a (proj log) = ⟨[], (stream log v).map some⟩

/-- Every window this side announced ends no later than RCV.NXT + RCV.WND,
and starts at most a segment and a FIN before RCV.NXT. -/
def Acks (a : Agreed) (log : Log) (v : View) : Prop :=
  ∀ w ∈ sentAcks a (proj log), ∃ k, k < 2 ^ 17 ∧ w.1 + UInt32.ofNat k = v.rcvNxt ∧ w.2 ≤ k + v.rcvWnd

/-- The receive state `rfc/tcp` computes, as the view has it: RCV.NXT,
nothing queued, the FIN just before RCV.NXT once taken. -/
def rstate (v : View) : ReceiveState :=
  ⟨v.rcvNxt, [], if v.peerFin then some (v.rcvNxt - 1) else none, v.peerFin⟩

/-- The relation between a record's view and its RFC log. -/
structure Core (a : Agreed) (v : View) (log : Log) : Prop where
  recv : ReceiveDataOk a log
  noWs : ∀ x ∈ txs (proj log), x.seg.wsValues = []
  synAcked : v.synAcked = (sndState a (proj log)).synAcked
  beforeAck : v.synAcked = false → v.sndUna = v.iss ∧
    (((sndState a (proj log)).iss = none ∧ v.sndNxt = v.iss ∧ v.synSent = false) ∨
     ((sndState a (proj log)).iss = some v.iss ∧ (sndState a (proj log)).una = v.iss ∧
       (sndState a (proj log)).nxt = v.iss + 1 ∧ v.sndNxt = v.iss + 1))
  sync : v.phase.synchronized = true → v.synAcked = true ∧ (peerSyn (proj log)).isSome = true
  early : (v.phase = .listen ∨ v.phase = .synSent) → peerSyn (proj log) = none ∧ v.synAcked = false
  rcvd : v.phase = .synReceived → (peerSyn (proj log)).isSome = true ∧ v.synAcked = false
  fin : v.peerFin = true ↔
    (v.phase = .closeWait ∨ v.phase = .closing ∨ v.phase = .lastAck ∨ v.phase = .timeWait)
  noPeer : peerSyn (proj log) = none → receiveState a (proj log) = none ∧ v.rcvBuf = [] ∧
    receivedStream log = [] ∧ sentAcks a (proj log) = [] ∧ rcvdData a (proj log) = 0
  peer : ∀ ps, peerSyn (proj log) = some ps → ps.seg.header.seq = v.irs ∧
    receiveState a (proj log) = some (rstate v) ∧
    rcvdData a (proj log) = (stream log v).length ∧
    v.rcvNxt = v.irs + 1 + UInt32.ofNat (stream log v).length + (if v.peerFin then 1 else 0) ∧
    Octs a log v ∧ Acks a log v
  listen : v.phase = .listen → (sndState a (proj log)).iss = none

/-! ## The log grows by entries that are no event and no RECEIVE -/

theorem proj_quiets (log L : Log) (hL : ∀ e ∈ L, e.event? = none) : proj (log ++ L) = proj log := by
  simp only [proj, List.filterMap_append]
  rw [List.filterMap_eq_nil_iff.mpr hL, List.append_nil]

theorem receivedStream_quiets (log L : Log) (hL : ∀ e ∈ L, quiet e = true) :
    receivedStream (log ++ L) = receivedStream log := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L x ih =>
    rw [← List.append_assoc, receivedStream_concat, ih (fun e he => hL e (List.mem_append_left _ he))]
    have hx := hL x (List.mem_append_right _ (List.mem_singleton_self x))
    cases x with
    | user t c => cases c <;> simp_all [receivedOf, quiet]
    | _ => simp [receivedOf]

theorem core_congr {a : Agreed} {v : View} {log log' : Log} (h : Core a v log)
    (h1 : ReceiveDataOk a log') (h2 : proj log' = proj log)
    (h3 : receivedStream log' = receivedStream log) : Core a v log' := by
  have hs : stream log' v = stream log v := by simp only [stream, h3]
  obtain ⟨_, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, r8, ?_, ?_, by rw [h2]; exact r11⟩
  · rw [h2]; exact r2
  · rw [h2]; exact r3
  · rw [h2]; exact r4
  · rw [h2]; exact r5
  · rw [h2]; exact r6
  · rw [h2]; exact r7
  · rw [h2, h3]; exact r9
  · intro ps hps
    rw [h2] at hps
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r10 ps hps
    refine ⟨q1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2]; exact q2
    · rw [h2, hs]; exact q3
    · rw [hs]; exact q4
    · unfold Octs; rw [hs, h2]; exact q5
    · unfold Acks; rw [h2]; exact q6

/-- Entries that are no protocol event and no RECEIVE keep the relation. -/
theorem core_quiet {a : Agreed} {v : View} {log : Log} (h : Core a v log) (L : Log)
    (hL : ∀ e ∈ L, e.event? = none ∧ quiet e = true) : Core a v (log ++ L) :=
  core_congr h (receiveDataOk_quiets a log L h.recv fun e he => (hL e he).2)
    (proj_quiets log L fun e he => (hL e he).1) (receivedStream_quiets log L fun e he => (hL e he).2)

/-! ## `rfc/tcp`'s send-side folds, one sent segment further -/

theorem sndState_sent_synAcked (a : Agreed) (p : List TcpProtoSpec.Event) (x : Tx) :
    (sndState a (p ++ [.sent x])).synAcked = (sndState a p).synAcked := by
  rw [sndState_concat]
  simp only [sndStep]
  split
  · rfl
  · cases (sndState a p).iss with
    | none => simp only; split <;> rfl
    | some _ => rfl

theorem sndState_rst (a : Agreed) (p : List TcpProtoSpec.Event) (x : Tx)
    (h : x.seg.header.flags.rst = true) : sndState a (p ++ [.sent x]) = sndState a p := by
  rw [sndState_concat]
  simp [sndStep, h]

theorem sentAcks_sent (a : Agreed) (p : List TcpProtoSpec.Event) (x : Tx) :
    sentAcks a (p ++ [.sent x]) =
      if x.seg.header.flags.ack && !x.seg.header.flags.rst then
        (sentAcks a p).filterMap (remainingWindow x.seg.header.ack) ++ [(x.seg.header.ack,
          if x.seg.isSyn then x.seg.header.window.toNat
          else x.seg.header.window.toNat * 2 ^ rcvShiftNow a p)]
      else sentAcks a p := by
  rw [sentAcks_concat]
  rfl

theorem sentAcks_received (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) :
    sentAcks a (p ++ [.received r]) =
      if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow r.d.rcvNxt)
      else sentAcks a p := by
  rw [sentAcks_concat]
  rfl

theorem peerSyn_sent (p : List TcpProtoSpec.Event) (x : Tx) : peerSyn (p ++ [.sent x]) = peerSyn p := by
  rw [peerSyn_concat]
  simp [Event.rx?]

theorem rxs_sent (p : List TcpProtoSpec.Event) (x : Tx) : rxs (p ++ [.sent x]) = rxs p := by
  rw [rxs_concat]
  simp [Event.rx?]

theorem txs_sent (p : List TcpProtoSpec.Event) (x : Tx) : txs (p ++ [.sent x]) = txs p ++ [x] := by
  rw [txs_concat]
  rfl

/-- With no Window Scale option ever sent, Rcv.Wind.Shift is zero. -/
theorem rcvShift_zero (a : Agreed) (p : List TcpProtoSpec.Event) (h : ∀ x ∈ txs p, x.seg.wsValues = []) :
    rcvShiftNow a p = 0 := by
  have hw : windowScaleSeen p = false := by
    unfold windowScaleSeen ourSyns
    have : (((txs p).map (·.seg)).filter (·.isSyn)).any (fun s => !s.wsValues.isEmpty) = false := by
      rw [List.any_eq_false]
      intro s hs
      rw [List.mem_filter, List.mem_map] at hs
      obtain ⟨⟨x, hx, rfl⟩, -⟩ := hs
      simp [h x hx]
    rw [this, Bool.false_and]
  unfold rcvShiftNow
  rw [hw, Bool.and_false]
  rfl

/-- A window announced up to RCV.NXT `N`, trimmed at `N`, starts at `N` and
holds at most RCV.WND. -/
theorem trim_ok (N : UInt32) (W : Nat) (w w' : UInt32 × Nat)
    (hw : ∃ k, k < 2 ^ 17 ∧ w.1 + UInt32.ofNat k = N ∧ w.2 ≤ k + W)
    (h : remainingWindow N w = some w') : w'.1 = N ∧ w'.2 ≤ W := by
  obtain ⟨k, hk, hwk, hw2⟩ := hw
  have hused : (N - w.1).toNat = k := by rw [← hwk]; exact off_sub _ k (by omega)
  have hle : le32 w.1 N = true := by rw [le32_iff, hused]; omega
  unfold remainingWindow at h
  rw [hle, hused] at h
  simp only [↓reduceIte] at h
  split at h
  · rw [Option.some.injEq] at h
    subst h
    exact ⟨rfl, by omega⟩
  · simp at h

theorem window_toNat (n : Nat) (h : n ≤ 65535) : (UInt16.ofNat n).toNat = n := by
  rw [UInt16.toNat_ofNat']
  omega

/-! ## A segment sent -/

/-- What a segment this side sends must look like for the relation to hold
after it: no Window Scale option, and an ACK of RCV.NXT offering RCV.WND,
past the peer's SYN. -/
structure Shape (v : View) (log : Log) (s : Segment) : Prop where
  ws : s.wsValues = []
  ack : s.header.flags.ack = true → s.header.flags.rst = false →
    s.header.ack = v.rcvNxt ∧ s.header.window.toNat = v.rcvWnd ∧ (peerSyn (proj log)).isSome = true

theorem proj_sent (log : Log) (x : Tx) (m : SendMore) :
    proj (log ++ [.sent x m]) = proj log ++ [.sent x] := by
  rw [proj_concat]
  rfl

theorem receivedStream_sent (log : Log) (x : Tx) (m : SendMore) :
    receivedStream (log ++ [.sent x m]) = receivedStream log := by
  rw [receivedStream_concat]
  simp [receivedOf]

/-- The receive side and the state facts after a segment sent, whatever the
send side does. -/
theorem core_sent_rest {a : Agreed} {v v' : View} {log : Log} (h : Core a v log) (x : Tx) (m : SendMore)
    (hs : Shape v log x.seg)
    (hphase : v'.phase = v.phase) (hirs : v'.irs = v.irs) (hrn : v'.rcvNxt = v.rcvNxt)
    (hrb : v'.rcvBuf = v.rcvBuf) (hrc : v'.rcvCap = v.rcvCap) (hpf : v'.peerFin = v.peerFin)
    (hsa : v'.synAcked = v.synAcked)
    (hsnd : v'.synAcked = (sndState a (proj log ++ [.sent x])).synAcked)
    (hlisten : v'.phase = .listen → (sndState a (proj log ++ [.sent x])).iss = none)
    (hbefore : v'.synAcked = false → v'.sndUna = v'.iss ∧
      (((sndState a (proj log ++ [.sent x])).iss = none ∧ v'.sndNxt = v'.iss ∧ v'.synSent = false) ∨
       ((sndState a (proj log ++ [.sent x])).iss = some v'.iss ∧
         (sndState a (proj log ++ [.sent x])).una = v'.iss ∧
         (sndState a (proj log ++ [.sent x])).nxt = v'.iss + 1 ∧ v'.sndNxt = v'.iss + 1))) :
    Core a v' (log ++ [.sent x m]) := by
  have hw : v'.rcvWnd = v.rcvWnd := by simp only [View.rcvWnd, hrb, hrc]
  have hst : stream (log ++ [.sent x m]) v' = stream log v := by
    simp only [stream, receivedStream_sent, hrb]
  obtain ⟨r1, r2, _, _, r5, r6, r7, r8, r9, r10, _⟩ := h
  have hp := proj_sent log x m
  refine ⟨receiveDataOk_quiet a log _ r1 rfl, ?_, by rw [hp]; exact hsnd, by rw [hp]; exact hbefore,
    ?_, ?_, ?_, ?_, ?_, ?_, by rw [hp]; exact hlisten⟩
  · intro y hy
    rw [hp, txs_sent, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact r2 y hy
    · exact hs.ws
  · rw [hp, hphase, hsa, peerSyn_sent]; exact r5
  · rw [hp, hphase, hsa, peerSyn_sent]; exact r6
  · rw [hp, hphase, hsa, peerSyn_sent]; exact r7
  · rw [hphase, hpf]; exact r8
  · rw [hp]
    intro hn
    rw [peerSyn_sent] at hn
    obtain ⟨q1, q2, q3, q4, q5⟩ := r9 hn
    refine ⟨?_, by rw [hrb]; exact q2, by rw [receivedStream_sent]; exact q3, ?_, ?_⟩
    · rw [(sent_sim a (proj log) x (by rw [q1]; simp)).1]; exact q1
    · rw [sentAcks_sent]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have := (hs.ack hc.1 hc.2).2.2
        rw [hn] at this
        simp at this
      · exact q4
    · rw [rcvdData_concat, (sent_sim a (proj log) x (by rw [q1]; simp)).2, q5]
  · rw [hp]
    intro ps hps
    rw [peerSyn_sent] at hps
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r10 ps hps
    have hq : ∀ q, receiveState a (proj log) = some q → q.queued = [] := by
      intro q hq
      rw [q2, Option.some.injEq] at hq
      subst hq
      rfl
    have hsr := sent_sim a (proj log) x hq
    have hrst : rstate v' = rstate v := by simp only [rstate, hrn, hpf]
    refine ⟨by rw [hirs]; exact q1, by rw [hsr.1, hrst]; exact q2, ?_, ?_, ?_, ?_⟩
    · rw [rcvdData_concat, hsr.2, hst, q3]
      rfl
    · rw [hst, hrn, hirs, hpf]; exact q4
    · unfold Octs
      rw [hst, hp]
      exact octets_sent a (proj log) x _ q5
    · intro w hw'
      rw [hp, sentAcks_sent] at hw'
      split at hw'
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨ha1, ha2, -⟩ := hs.ack hc.1 hc.2
        rw [List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hw' | rfl
        · rw [List.mem_filterMap] at hw'
          obtain ⟨w0, hw0, hrw⟩ := hw'
          rw [ha1] at hrw
          obtain ⟨e1, e2⟩ := trim_ok v.rcvNxt v.rcvWnd w0 w (q6 w0 hw0) hrw
          exact ⟨0, by decide, by rw [off_zero, e1, hrn], by rw [hw]; omega⟩
        · refine ⟨0, by decide, by rw [off_zero, ha1, hrn], ?_⟩
          simp only
          rw [rcvShift_zero a (proj log) r2, Nat.pow_zero, Nat.mul_one, hw]
          split <;> omega
      · obtain ⟨k, hk, e1, e2⟩ := q6 w hw'
        exact ⟨k, hk, by rw [e1, hrn], by rw [hw]; exact e2⟩

/-- A segment sent once our SYN is acknowledged, or a reset: the relation
holds with the control block as it was. -/
theorem core_emit {a : Agreed} {v : View} {log : Log} (h : Core a v log) (x : Tx) (m : SendMore)
    (hs : Shape v log x.seg) (hsnd : v.synAcked = true ∨ x.seg.header.flags.rst = true) :
    Core a v (log ++ [.sent x m]) := by
  refine core_sent_rest h x m hs rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
  · rw [sndState_sent_synAcked]; exact h.synAcked
  · intro hl
    rcases hsnd with hsnd | hsnd
    · rw [(h.early (Or.inl hl)).2] at hsnd; simp at hsnd
    · rw [sndState_rst a _ x hsnd]; exact h.listen hl
  · intro hf
    rcases hsnd with hsnd | hsnd
    · rw [hsnd] at hf; simp at hf
    · rw [sndState_rst a _ x hsnd]; exact h.beforeAck hf

theorem sndStep_sent (a : Agreed) (st : SndState) (p : List TcpProtoSpec.Event) (x : Tx) :
    sndStep a st (p, .sent x) =
      if x.seg.header.flags.rst || keepAliveForm st x.seg then st
      else match st.iss with
        | none =>
          if x.seg.isSyn then
            { st with iss := some x.seg.header.seq, nxt := x.seg.header.seq + UInt32.ofNat x.seg.segLen,
                      una := x.seg.header.seq }
          else st
        | some _ =>
          { st with nxt := if lt32 st.nxt (x.seg.header.seq + UInt32.ofNat x.seg.segLen)
                           then x.seg.header.seq + UInt32.ofNat x.seg.segLen else st.nxt } := rfl

/-- `rfc/tcp`'s send state after our SYN, sent before it is acknowledged:
ISS fixed, SND.UNA at it and SND.NXT just past it. -/
theorem syn_sndState (a : Agreed) (p : List TcpProtoSpec.Event) (x : Tx) (iss : UInt32)
    (hb : (sndState a p).iss = none ∨
      ((sndState a p).iss = some iss ∧ (sndState a p).una = iss ∧ (sndState a p).nxt = iss + 1))
    (hsa : (sndState a p).synAcked = false)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hseq : x.seg.header.seq = iss) (hlen : x.seg.segLen = 1) :
    (sndState a (p ++ [.sent x])).iss = some iss ∧ (sndState a (p ++ [.sent x])).una = iss ∧
      (sndState a (p ++ [.sent x])).nxt = iss + 1 ∧ (sndState a (p ++ [.sent x])).synAcked = false := by
  have hka : keepAliveForm (sndState a p) x.seg = false := by simp [keepAliveForm, hsa]
  rw [sndState_concat, sndStep_sent, hrst, hka]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rcases hb with hi | ⟨hi, hu, hn⟩
  · rw [hi]
    simp only [Segment.isSyn, hsyn, ↓reduceIte]
    rw [hseq, hlen]
    refine ⟨?_, ?_, ?_, hsa⟩ <;> trivial
  · rw [hi]
    simp only
    rw [hseq, hlen, hn, show iss + UInt32.ofNat 1 = iss + 1 from rfl, lt32_self]
    refine ⟨?_, ?_, ?_, hsa⟩ <;> trivial

/-- Our SYN, before it is acknowledged: SND.NXT moves just past it. -/
theorem core_emit_syn {a : Agreed} {v : View} {log : Log} (h : Core a v log) (x : Tx) (m : SendMore)
    (hs : Shape v log x.seg) (hun : v.synAcked = false) (hph : v.phase ≠ .listen)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hseq : x.seg.header.seq = v.iss) (hlen : x.seg.segLen = 1) :
    Core a { v with sndNxt := v.iss + 1, synSent := true } (log ++ [.sent x m]) := by
  have hb := h.beforeAck hun
  have hsa : (sndState a (proj log)).synAcked = false := by rw [← h.synAcked, hun]
  have hss := syn_sndState a (proj log) x v.iss
    (by rcases hb.2 with ⟨hi, -, -⟩ | ⟨hi, hu, hn, -⟩
        · exact Or.inl hi
        · exact Or.inr ⟨hi, hu, hn⟩) hsa hsyn hrst hseq hlen
  refine core_sent_rest h x m hs rfl rfl rfl rfl rfl rfl rfl ?_ (fun hl => absurd hl hph) ?_
  · rw [hss.2.2.2]; exact hun
  · intro _
    exact ⟨hb.1, Or.inr ⟨hss.1, hss.2.1, hss.2.2.1, rfl⟩⟩

/-! ## RECEIVE -/

theorem getD_after (A B : Octets) (i count : Nat) (hi : i < (B.take count).length) :
    (A ++ B).getD (A.length + i) 0 = (B.take count).getD i 0 := by
  rw [List.length_take] at hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_take_of_lt (by omega)]

/-- RECEIVE of `count` ready octets: they leave the receive buffer and go
in the log as what RECEIVE returned, and that entry is one `ReceiveDataOk`
allows. -/
theorem core_receive {a : Agreed} {v : View} {log : Log} (h : Core a v log) (now count : Nat)
    (hc : count ≤ v.rcvBuf.length) :
    Core a { v with rcvBuf := v.rcvBuf.drop count }
      (log ++ [.user now (.receive (v.rcvBuf.take count))]) := by
  set d := v.rcvBuf.take count with hd
  have hp : proj (log ++ [.user now (.receive d)]) = proj log := by
    rw [proj_concat]; simp [Entry.event?]
  have hrs : receivedStream (log ++ [.user now (.receive d)]) = receivedStream log ++ d := by
    rw [receivedStream_concat]; rfl
  have hst : stream (log ++ [.user now (.receive d)]) { v with rcvBuf := v.rcvBuf.drop count } =
      stream log v := by
    show receivedStream (log ++ [.user now (.receive d)]) ++ v.rcvBuf.drop count =
      receivedStream log ++ v.rcvBuf
    rw [hrs, List.append_assoc, hd, List.take_append_drop]
  have hw : v.rcvWnd ≤ ({ v with rcvBuf := v.rcvBuf.drop count } : View).rcvWnd := by
    simp only [View.rcvWnd, List.length_drop]
    omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := h
  -- The RECEIVE entry is one `ReceiveDataOk` allows.
  have hbody : recvBody a (log, .user now (.receive d)) := by
    show (receivedStream log).length + d.length ≤ rcvdData a (proj log) ∧
      ∀ i < d.length, (peerOctets a (proj log))[(receivedStream log).length + i]? = some (some (d.getD i 0))
    cases hps : peerSyn (proj log) with
    | none =>
      obtain ⟨-, q2, q3, -, q5⟩ := r9 hps
      have hd0 : d = [] := by rw [hd, q2, List.take_nil]
      rw [hd0, q3, q5]
      exact ⟨le_refl _, fun i hi => absurd hi (by simp)⟩
    | some ps =>
      obtain ⟨-, -, q3, -, q5, -⟩ := r10 ps hps
      refine ⟨?_, fun i hi => ?_⟩
      · rw [q3]
        simp only [stream, List.length_append, hd, List.length_take]
        omega
      · have hk : (receivedStream log).length + i < (stream log v).length := by
          simp only [stream, List.length_append]
          simp only [hd, List.length_take] at hi
          omega
        have e : (stream log v).getD ((receivedStream log).length + i) 0 = d.getD i 0 :=
          getD_after _ _ i count hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at e
        have hq : peerOctets a (proj log) = (stream log v).map some := by
          unfold peerOctets
          rw [show recvOctets a (proj log) = _ from q5]
        rw [hq, List.getElem?_map, List.getElem?_eq_getElem hk, e]
        rfl
  refine ⟨(receiveDataOk_concat a log _).2 ⟨r1, hbody⟩, by rw [hp]; exact r2, by rw [hp]; exact r3,
    by rw [hp]; exact r4, by rw [hp]; exact r5, by rw [hp]; exact r6, by rw [hp]; exact r7, r8, ?_, ?_,
    by rw [hp]; exact r11⟩
  · rw [hp]
    intro hn
    obtain ⟨q1, q2, q3, q4, q5⟩ := r9 hn
    refine ⟨q1, by simp only [q2, List.drop_nil], ?_, q4, q5⟩
    rw [hrs, q3, hd, q2, List.take_nil, List.append_nil]
  · rw [hp]
    intro ps hps
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r10 ps hps
    refine ⟨q1, q2, by rw [hst]; exact q3, by rw [hst]; exact q4, ?_, ?_⟩
    · unfold Octs
      rw [hst, hp]
      exact q5
    · intro w hw'
      rw [hp] at hw'
      obtain ⟨k, hk, e1, e2⟩ := q6 w hw'
      exact ⟨k, hk, e1, by omega⟩

/-! ## A segment arrives and is not processed -/

theorem sndState_unprocessed (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (h : r.d.action ≠ .process) : sndState a (p ++ [.received r]) = sndState a p := by
  rw [sndState_concat]
  simp [sndStep, h]

theorem peerSyn_unprocessed (p : List TcpProtoSpec.Event) (r : Rx) (h : r.d.action ≠ .process) :
    peerSyn (p ++ [.received r]) = peerSyn p := by
  rw [peerSyn_concat]
  simp [Event.rx?, h]

theorem taken_unprocessed (r : Rx) (h : r.d.action ≠ .process) : r.taken = false := by
  simp [Rx.taken, h]

theorem proj_received (log : Log) (x : Rx) (m : RecvMore) :
    proj (log ++ [.received x m]) = proj log ++ [.received x] := by
  rw [proj_concat]
  rfl

theorem receivedStream_received (log : Log) (x : Rx) (m : RecvMore) :
    receivedStream (log ++ [.received x m]) = receivedStream log := by
  rw [receivedStream_concat]
  simp [receivedOf]

theorem rxs_received (p : List TcpProtoSpec.Event) (x : Rx) : rxs (p ++ [.received x]) = rxs p ++ [x] := by
  rw [rxs_concat]
  rfl

/-- Windows announced, trimmed at RCV.NXT when a segment arrives, start at
RCV.NXT and hold at most RCV.WND. -/
theorem acks_received {a : Agreed} {log : Log} {v : View} (r : Rx) (hN : r.d.rcvNxt = v.rcvNxt)
    (hps : (peerSyn (proj log)).isSome = true) (hacks : Acks a log v) :
    ∀ w ∈ sentAcks a (proj log ++ [.received r]), w.1 = v.rcvNxt ∧ w.2 ≤ v.rcvWnd := by
  intro w hw
  rw [sentAcks_received] at hw
  simp only [hps, ↓reduceIte, List.mem_filterMap] at hw
  obtain ⟨w0, hw0, hrw⟩ := hw
  rw [hN] at hrw
  exact trim_ok v.rcvNxt v.rcvWnd w0 w (hacks w0 hw0) hrw

/-- A segment not processed (dropped, answered, or one that resets or ends
the connection): the relation holds with the control block as it was. -/
theorem core_unprocessed {a : Agreed} {v : View} {log : Log} (h : Core a v log) (r : Rx) (m : RecvMore)
    (hact : r.d.action ≠ .process) (hN : r.d.rcvNxt = v.rcvNxt) (hq : r.d.queued = []) :
    Core a v (log ++ [.received r m]) := by
  have hp := proj_received log r m
  have hsnd := sndState_unprocessed a (proj log) r hact
  have hpeer := peerSyn_unprocessed (proj log) r hact
  have ht := taken_unprocessed r hact
  have hst : stream (log ++ [.received r m]) v = stream log v := by
    simp only [stream, receivedStream_received]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := h
  refine ⟨receiveDataOk_quiet a log _ r1 rfl, ?_, ?_, ?_, ?_, ?_, ?_, r8, ?_, ?_,
    by rw [hp, hsnd]; exact r11⟩
  · rw [hp, txs_concat]; simpa [Event.tx?] using r2
  · rw [hp, hsnd]; exact r3
  · rw [hp, hsnd]; exact r4
  · rw [hp, hpeer]; exact r5
  · rw [hp, hpeer]; exact r6
  · rw [hp, hpeer]; exact r7
  · rw [hp, hpeer]
    intro hn
    obtain ⟨q1, q2, q3, q4, q5⟩ := r9 hn
    have hs := none_sim a (proj log) r q1 ht
    refine ⟨hs.1, q2, by rw [receivedStream_received]; exact q3, ?_, ?_⟩
    · rw [sentAcks_received, hn]; exact q4
    · rw [rcvdData_concat, hs.2, q5]
  · rw [hp, hpeer]
    intro ps hps
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r10 ps hps
    have hs := stays_sim a (proj log) r v.rcvNxt _ v.peerFin q2 (Or.inl ht) hq
      (fun hf => by simp [hf])
    refine ⟨q1, hs.1, by rw [rcvdData_concat, hs.2, hst, q3]; rfl, by rw [hst]; exact q4, ?_, ?_⟩
    · unfold Octs
      rw [hst, hp]
      refine octets_still a (proj log) r _ q5 fun c hc => ?_
      rw [hs.1, Option.some.injEq] at hc
      subst hc
      rw [q2]
      exact ⟨rfl, rfl⟩
    · intro w hw
      rw [hp] at hw
      obtain ⟨e1, e2⟩ := acks_received r hN (by rw [hps]; rfl) q6 w hw
      exact ⟨0, by decide, by rw [off_zero, e1], by omega⟩

/-! ## A segment processed past the peer's SYN -/

theorem synAcked_received (a : Agreed) (st : SndState) (p : List TcpProtoSpec.Event) (r : Rx) :
    (sndStep a st (p, .received r)).synAcked =
      if (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true then
        st.synAcked || (st.iss == some st.una &&
          (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt))
      else st.synAcked := by
  simp only [sndStep]
  split <;> rfl

theorem peerSyn_nosyn (p : List TcpProtoSpec.Event) (r : Rx) (h : r.seg.header.flags.syn = false) :
    peerSyn (p ++ [.received r]) = peerSyn p := by
  rw [peerSyn_concat]
  simp [Event.rx?, Segment.isSyn, h]

theorem txs_received (p : List TcpProtoSpec.Event) (r : Rx) : txs (p ++ [.received r]) = txs p := by
  rw [txs_concat]
  simp [Event.tx?]

theorem sub_one_after (N : UInt32) (k : Nat) : N + UInt32.ofNat (k + 1) - 1 = N + UInt32.ofNat k := by
  rw [← off_add N k 1, show UInt32.ofNat 1 = (1 : UInt32) from rfl, UInt32.add_sub_cancel]

theorem nxt_step (irs N : UInt32) (S k : Nat) (b : Bool)
    (hN : N = irs + 1 + UInt32.ofNat S + (if false = true then 1 else 0)) :
    N + UInt32.ofNat (k + if b = true then 1 else 0) =
      irs + 1 + UInt32.ofNat (S + k) + (if b = true then 1 else 0) := by
  subst hN
  apply UInt32.toNat_inj.mp
  cases b <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_add, UInt32.toNat_ofNat',
      UInt32.toNat_ofNat]
    omega

theorem first_add_skip (N f : UInt32) : f + UInt32.ofNat (N - f).toNat = N := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_sub]
  have := N.toNat_lt
  have := f.toNat_lt
  omega

theorem takeCount_pos (N : UInt32) (W : Nat) (s : Segment) (h : 0 < (Tcb.textCount N W s).1) :
    lt32 N s.firstDataSeq = false ∧ (Tcb.textCount N W s).1 ≤ s.data.length - (N - s.firstDataSeq).toNat := by
  unfold Tcb.textCount at h ⊢
  by_cases hl : lt32 N s.firstDataSeq = true
  · simp [hl] at h
  · have hl' : lt32 N s.firstDataSeq = false := Bool.eq_false_iff.mpr hl
    refine ⟨hl', ?_⟩
    simp only [hl', Bool.false_eq_true, ↓reduceIte]
    exact Nat.min_le_left _ _

theorem sndStep_iss (a : Agreed) (st : SndState) (pe : List TcpProtoSpec.Event × TcpProtoSpec.Event)
    (h : st.synAcked = true → st.iss.isSome = true) :
    (sndStep a st pe).synAcked = true → (sndStep a st pe).iss.isSome = true := by
  unfold sndStep
  split
  · split
    · exact h
    · split
      · split
        · intro _; rfl
        · exact h
      · intro hs; simp_all
  · split
    · rename_i hc
      intro _
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    · exact h
  · exact h

/-- `rfc/tcp` knows our SYN acknowledged only once it knows our ISS. -/
theorem sndState_iss (a : Agreed) (tr : List TcpProtoSpec.Event) :
    (sndState a tr).synAcked = true → (sndState a tr).iss.isSome = true := by
  induction tr using List.reverseRecOn with
  | nil => intro h; simp [sndState, withPrefix, withPrefixAux, SndState.init] at h
  | append_singleton l e ih =>
    rw [sndState_concat]
    exact sndStep_iss a _ _ ih

/-- What every processed segment past the peer's SYN does to the log, our
SYN acknowledged by it or before it. -/
theorem processed_common {a : Agreed} {v : View} {log : Log} (h : Core a v log)
    (hset : v.phase = .synReceived → v.synSent = true) (r : Rx)
    (hpr : r.d.action = .process) (hsyn : r.seg.header.flags.syn = false)
    (hack : r.seg.header.flags.ack = true)
    (hph : v.phase = .synReceived ∨ v.phase.synchronized = true)
    (hacc : v.phase = .synReceived →
      lt32 v.iss r.seg.header.ack = true ∧ le32 r.seg.header.ack (v.iss + 1) = true) :
    peerSyn (proj log ++ [.received r]) = peerSyn (proj log) ∧
      (peerSyn (proj log)).isSome = true ∧
      (sndState a (proj log ++ [.received r])).synAcked = true ∧
      established a (proj log ++ [.received r]) = true := by
  have hpeer := peerSyn_nosyn (proj log) r hsyn
  have hps : (peerSyn (proj log)).isSome = true := by
    rcases hph with hph | hph
    · exact (h.rcvd hph).1
    · exact (h.sync hph).2
  have hsa : (sndState a (proj log ++ [.received r])).synAcked = true := by
    rw [sndState_concat, synAcked_received]
    rcases hph with hph | hph
    · -- SYN-RECEIVED: this ACK acknowledges our SYN.
      have hun := (h.rcvd hph).2
      obtain ⟨-, hb⟩ := h.beforeAck hun
      rcases hb with ⟨-, -, hs⟩ | ⟨hi, hu, hn, -⟩
      · rw [hset hph] at hs; simp at hs
      · obtain ⟨h1, h2⟩ := hacc hph
        simp [hpr, hack, hi, hu, hn, h1, h2]
    · have hs := (h.sync hph).1
      rw [h.synAcked] at hs
      simp [hpr, hack, hs, sndState_iss a _ hs]
  refine ⟨hpeer, hps, hsa, ?_⟩
  simp [established, hpeer, hps, hsa]

theorem getD_append_left' (A B : Octets) (k : Nat) (hk : k < A.length) :
    (A ++ B).getD k 0 = A.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem getD_append_right' (A B : Octets) (i : Nat) : (A ++ B).getD (A.length + i) 0 = B.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem getD_drop_take (D : Octets) (s i c : Nat) (hi : i < c) :
    ((D.drop s).take c).getD i 0 = D.getD (s + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    List.getElem?_drop]

/-- A segment past the peer's SYN processed in order, before the peer's
FIN: RCV.NXT moves over the octets taken (`Tcb.textCount`), they join the
receive buffer, and the FIN is taken when it is in order and in the
window. -/
theorem core_inorder {a : Agreed} {v v' : View} {log : Log} (h : Core a v log)
    (hset : v.phase = .synReceived → v.synSent = true) (r : Rx) (m : RecvMore)
    (hpr : r.d.action = .process) (hver : r.d.verdict = .accept)
    (hN : r.d.rcvNxt = v.rcvNxt) (hW : r.d.rcvWnd = v.rcvWnd) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = false) (hack : r.seg.header.flags.ack = true)
    (hlen : r.seg.data.length ≤ 65535)
    (hph : v.phase = .synReceived ∨ v.phase.synchronized = true)
    (hacc : v.phase = .synReceived →
      lt32 v.iss r.seg.header.ack = true ∧ le32 r.seg.header.ack (v.iss + 1) = true)
    (hpf : v.peerFin = false)
    (h'sa : v'.synAcked = true) (h'irs : v'.irs = v.irs) (h'cap : v'.rcvCap = v.rcvCap)
    (h'ph : v'.phase.synchronized = true)
    (h'fin : v'.peerFin = true ↔
      (v'.phase = .closeWait ∨ v'.phase = .closing ∨ v'.phase = .lastAck ∨ v'.phase = .timeWait))
    (h'nxt : v'.rcvNxt = v.rcvNxt + UInt32.ofNat ((Tcb.textCount v.rcvNxt v.rcvWnd r.seg).1 +
      if (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).2 = true then 1 else 0))
    (h'buf : v'.rcvBuf = v.rcvBuf ++ (r.seg.data.drop (v.rcvNxt - r.seg.firstDataSeq).toNat).take
      (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).1)
    (h'pf : v'.peerFin = (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).2) :
    Core a v' (log ++ [.received r m]) := by
  obtain ⟨hpeer, hps, hsa, hest⟩ := processed_common h hset r hpr hsyn hack hph hacc
  have hp := proj_received log r m
  obtain ⟨ps, hps'⟩ : ∃ ps, peerSyn (proj log) = some ps := Option.isSome_iff_exists.mp hps
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.peer ps hps'
  have htaken : r.taken = true := by simp [Rx.taken, hver, hpr]
  have hrs0 : receiveState a (proj log) = some (inOrder v.rcvNxt) := by
    rw [q2]; simp [rstate, inOrder, hpf]
  have hWb : v.rcvWnd ≤ 65535 := Nat.min_le_right _ _
  obtain ⟨hrs, hterm⟩ := arrival_sim a (proj log) r v.rcvNxt v.rcvWnd hrs0 hps htaken hN hW hq hWb
    hsyn hlen hest q6
  have hcW : (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).1 ≤ v.rcvWnd := takeCount_le _ _ _
  have hposF : 0 < (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).1 →
      (Tcb.textCount v.rcvNxt v.rcvWnd r.seg).1 ≤
        r.seg.data.length - (v.rcvNxt - r.seg.firstDataSeq).toNat :=
    fun h0 => (takeCount_pos _ _ _ h0).2
  generalize Tcb.textCount v.rcvNxt v.rcvWnd r.seg = c at hrs hterm h'nxt h'buf h'pf hcW hposF
  obtain ⟨X, hXdef⟩ : ∃ X, X = (r.seg.data.drop (v.rcvNxt - r.seg.firstDataSeq).toNat).take c.1 :=
    ⟨_, rfl⟩
  rw [← hXdef] at h'buf
  have hX : X.length = c.1 := by
    rw [hXdef, List.length_take, List.length_drop]
    by_cases hc0 : 0 < c.1
    · have := hposF hc0
      omega
    · omega
  have hst : stream (log ++ [.received r m]) v' = stream log v ++ X := by
    simp only [stream, receivedStream_received, h'buf, List.append_assoc]
  have hw' : v.rcvWnd ≤ c.1 + (if c.2 = true then 1 else 0) + v'.rcvWnd := by
    simp only [View.rcvWnd, h'buf, h'cap, List.length_append, hX]
    simp only [View.rcvWnd] at hcW
    split <;> omega
  refine ⟨receiveDataOk_quiet a log _ h.recv rfl, ?_, ?_, ?_, ?_, ?_, ?_, h'fin, ?_, ?_, ?_⟩
  · rw [hp, txs_received]; exact h.noWs
  · rw [hp, hsa, h'sa]
  · intro hf; rw [h'sa] at hf; simp at hf
  · intro _; rw [hp, hpeer]; exact ⟨h'sa, hps⟩
  · rintro (hl | hl) <;> rw [hl] at h'ph <;> simp [TcpModel.Phase.synchronized] at h'ph
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph
  · rw [hp, hpeer, hps']; intro hn; simp at hn
  · rw [hp, hpeer]
    intro ps' hps''
    rw [hps'] at hps''
    cases hps''
    refine ⟨by rw [h'irs]; exact q1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrs]
      simp only [after, rstate, h'nxt, h'pf, Option.some.injEq]
      congr 1
      cases c.2
      · rfl
      · simp only [↓reduceIte]
        rw [sub_one_after]
    · rw [rcvdData_concat, hterm, q3, hst, List.length_append, hX]
    · rw [h'nxt, hst, h'irs, h'pf, List.length_append, hX]
      rw [hpf] at q4
      exact nxt_step _ _ _ _ _ q4
    · unfold Octs
      rw [hst, hp, List.map_append, hXdef]
      have hL : r.seg.data.length ≤ r.seg.segLen := by
        simp only [Segment.segLen, hsyn]
        split <;> omega
      have hfds : r.seg.firstDataSeq = r.seg.header.seq := by simp [Segment.firstDataSeq, hsyn]
      have hlenc : c.1 ≤ r.seg.data.length - (v.rcvNxt - r.seg.firstDataSeq).toNat := by
        rcases Nat.eq_zero_or_pos c.1 with h0 | h0
        · omega
        · exact hposF h0
      refine octets_take a (proj log) r _ v.rcvNxt c (v.rcvNxt - r.seg.firstDataSeq).toNat q5
        (by rw [hrs0]; rfl) htaken hrs (by omega) (fun k hk => ?_) (fun k hk => ?_) hlenc
      · rw [mem_positions_synced a (proj log) r hps, hN, hW, window_iff a (proj log) v.rcvNxt v.rcvWnd hWb q6,
          off_sub _ k (by omega)]
        refine ⟨⟨(v.rcvNxt - r.seg.firstDataSeq).toNat + k, by omega, ?_⟩, by omega⟩
        rw [← off_add, ← hfds, first_add_skip]
      · unfold octetAt
        rw [sub_add_off _ _ k (by omega)]
    · intro w hw
      rw [hp] at hw
      obtain ⟨e1, e2⟩ := acks_received r hN hps q6 w hw
      refine ⟨c.1 + (if c.2 = true then 1 else 0), by split <;> omega, by rw [e1, h'nxt], by omega⟩
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph

/-- A segment past the peer's FIN processed: the receive side is as it was. -/
theorem core_frozen {a : Agreed} {v v' : View} {log : Log} (h : Core a v log)
    (hset : v.phase = .synReceived → v.synSent = true) (r : Rx) (m : RecvMore)
    (hpr : r.d.action = .process) (hN : r.d.rcvNxt = v.rcvNxt) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = false) (hack : r.seg.header.flags.ack = true)
    (hph : v.phase.synchronized = true) (hpf : v.peerFin = true)
    (h'sa : v'.synAcked = true) (h'irs : v'.irs = v.irs) (h'cap : v'.rcvCap = v.rcvCap)
    (h'ph : v'.phase.synchronized = true)
    (h'fin : v'.peerFin = true ↔
      (v'.phase = .closeWait ∨ v'.phase = .closing ∨ v'.phase = .lastAck ∨ v'.phase = .timeWait))
    (h'nxt : v'.rcvNxt = v.rcvNxt) (h'buf : v'.rcvBuf = v.rcvBuf) (h'pf : v'.peerFin = true) :
    Core a v' (log ++ [.received r m]) := by
  obtain ⟨hpeer, hps, hsa, -⟩ := processed_common h hset r hpr hsyn hack (Or.inr hph)
    (fun hr => by rw [hr] at hph; simp [TcpModel.Phase.synchronized] at hph)
  have hp := proj_received log r m
  obtain ⟨ps, hps'⟩ : ∃ ps, peerSyn (proj log) = some ps := Option.isSome_iff_exists.mp hps
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.peer ps hps'
  have hs := stays_sim a (proj log) r v.rcvNxt (if v.peerFin then some (v.rcvNxt - 1) else none)
    v.peerFin (by rw [q2]; rfl) (Or.inr hpf) hq (fun hf => by simp [hf])
  have hst : stream (log ++ [.received r m]) v' = stream log v := by
    simp only [stream, receivedStream_received, h'buf]
  have hrst : rstate v' = rstate v := by simp only [rstate, h'nxt, h'pf, hpf]
  have hw : v'.rcvWnd = v.rcvWnd := by simp only [View.rcvWnd, h'buf, h'cap]
  refine ⟨receiveDataOk_quiet a log _ h.recv rfl, ?_, ?_, ?_, ?_, ?_, ?_, h'fin, ?_, ?_, ?_⟩
  · rw [hp, txs_received]; exact h.noWs
  · rw [hp, hsa, h'sa]
  · intro hf; rw [h'sa] at hf; simp at hf
  · intro _; rw [hp, hpeer]; exact ⟨h'sa, hps⟩
  · rintro (hl | hl) <;> rw [hl] at h'ph <;> simp [TcpModel.Phase.synchronized] at h'ph
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph
  · rw [hp, hpeer, hps']; intro hn; simp at hn
  · rw [hp, hpeer]
    intro ps' hps''
    rw [hps'] at hps''
    cases hps''
    refine ⟨by rw [h'irs]; exact q1, by rw [hs.1, hrst]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [rcvdData_concat, hs.2, q3, hst]; rfl
    · rw [hst, h'nxt, h'irs, h'pf]
      rw [hpf] at q4
      exact q4
    · unfold Octs
      rw [hst, hp]
      refine octets_still a (proj log) r _ q5 fun c hc => ?_
      rw [hs.1, Option.some.injEq] at hc
      subst hc
      rw [q2]
      exact ⟨rfl, rfl⟩
    · intro w hw'
      rw [hp] at hw'
      obtain ⟨e1, e2⟩ := acks_received r hN hps q6 w hw'
      exact ⟨0, by decide, by rw [off_zero, e1, h'nxt], by omega⟩
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph

/-! ## The peer's SYN -/

theorem peerSyn_first (p : List TcpProtoSpec.Event) (r : Rx) (hps : peerSyn p = none)
    (hpr : r.d.action = .process) (hsyn : r.seg.header.flags.syn = true) :
    peerSyn (p ++ [.received r]) = some r := by
  rw [peerSyn_concat, hps]
  simp [Event.rx?, Segment.isSyn, hsyn, hpr]

theorem sndState_noack (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx)
    (h : r.seg.header.flags.ack = false) : sndState a (p ++ [.received r]) = sndState a p := by
  rw [sndState_concat]
  simp [sndStep, h]

theorem sentAcks_first (a : Agreed) (p : List TcpProtoSpec.Event) (r : Rx) (hps : peerSyn p = none) :
    sentAcks a (p ++ [.received r]) = sentAcks a p := by
  rw [sentAcks_received, hps]
  rfl

/-- The peer's <SYN,ACK> in SYN-SENT, acknowledging our SYN: the connection
is established, RCV.NXT starts just past the peer's SYN and moves over the
octets and FIN taken. -/
theorem core_first {a : Agreed} {v v' : View} {log : Log} (h : Core a v log)
    (hset : v.synSent = true) (hph : v.phase = .synSent) (r : Rx) (m : RecvMore)
    (hpr : r.d.action = .process) (hver : r.d.verdict = .accept) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = true) (hack : r.seg.header.flags.ack = true)
    (hackn : r.seg.header.ack = v.iss + 1) (hlen : r.seg.data.length ≤ 65535)
    (hfit : r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) ≤ v.rcvWnd)
    (h'sa : v'.synAcked = true) (h'irs : v'.irs = r.seg.header.seq)
    (h'ph : v'.phase.synchronized = true)
    (h'fin : v'.peerFin = true ↔
      (v'.phase = .closeWait ∨ v'.phase = .closing ∨ v'.phase = .lastAck ∨ v'.phase = .timeWait))
    (h'nxt : v'.rcvNxt = r.seg.header.seq + 1 + UInt32.ofNat
      ((Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).1 +
        if (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).2 = true then 1 else 0))
    (h'buf : v'.rcvBuf = v.rcvBuf ++
      (r.seg.data.drop (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat).take
        (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).1)
    (h'pf : v'.peerFin = (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).2) :
    Core a v' (log ++ [.received r m]) := by
  have hp := proj_received log r m
  obtain ⟨hps, hun⟩ := h.early (Or.inr hph)
  obtain ⟨q1, q2, q3, q4, q5⟩ := h.noPeer hps
  obtain ⟨hu, hb⟩ := h.beforeAck hun
  obtain ⟨hi, hua, hn⟩ : (sndState a (proj log)).iss = some v.iss ∧ (sndState a (proj log)).una = v.iss ∧
      (sndState a (proj log)).nxt = v.iss + 1 := by
    rcases hb with ⟨-, -, hs⟩ | ⟨hi, hua, hn, -⟩
    · rw [hset] at hs; simp at hs
    · exact ⟨hi, hua, hn⟩
  have hsa0 : (sndState a (proj log)).synAcked = false := by rw [← h.synAcked, hun]
  have hlt : lt32 v.iss (v.iss + 1) = true := by
    rw [lt32_iff', show v.iss + 1 = v.iss + UInt32.ofNat 1 from rfl, off_sub _ 1 (by decide)]
    decide
  have hsa : (sndState a (proj log ++ [.received r])).synAcked = true := by
    rw [sndState_concat, synAcked_received]
    simp [hpr, hack, hi, hua, hn, hackn, hlt, le32, hsa0]
  have hpeer := peerSyn_first (proj log) r hps hpr hsyn
  have hest : established a (proj log ++ [.received r]) = true := by
    simp [established, hpeer, hsa]
  have htaken : r.taken = true := by simp [Rx.taken, hver, hpr]
  obtain ⟨hrs, hterm⟩ := first_sim a (proj log) r v.rcvWnd q1 hps htaken hq hsyn hlen hfit hest
  have hcW : (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).1 ≤ v.rcvWnd := takeCount_le _ _ _
  have hposF : 0 < (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).1 →
      (Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg).1 ≤
        r.seg.data.length - (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat :=
    fun h0 => (takeCount_pos _ _ _ h0).2
  generalize Tcb.textCount (r.seg.header.seq + 1) v.rcvWnd r.seg = c at hrs hterm h'nxt h'buf h'pf hcW hposF
  obtain ⟨X, hXdef⟩ : ∃ X, X = (r.seg.data.drop (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat).take c.1 :=
    ⟨_, rfl⟩
  rw [← hXdef] at h'buf
  have hX : X.length = c.1 := by
    rw [hXdef, List.length_take, List.length_drop]
    by_cases hc0 : 0 < c.1
    · have := hposF hc0
      omega
    · omega
  have hst : stream (log ++ [.received r m]) v' = X := by
    simp only [stream, receivedStream_received, h'buf, q2, q3, List.nil_append]
  refine ⟨receiveDataOk_quiet a log _ h.recv rfl, ?_, ?_, ?_, ?_, ?_, ?_, h'fin, ?_, ?_, ?_⟩
  · rw [hp, txs_received]; exact h.noWs
  · rw [hp, hsa, h'sa]
  · intro hf; rw [h'sa] at hf; simp at hf
  · intro _; rw [hp, hpeer]; exact ⟨h'sa, rfl⟩
  · rintro (hl | hl) <;> rw [hl] at h'ph <;> simp [TcpModel.Phase.synchronized] at h'ph
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph
  · rw [hp, hpeer]; intro hn'; simp at hn'
  · rw [hp, hpeer]
    intro ps' hps''
    cases hps''
    refine ⟨h'irs.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrs]
      simp only [after, rstate, h'nxt, h'pf, Option.some.injEq]
      congr 1
      cases c.2
      · rfl
      · simp only [↓reduceIte]
        rw [sub_one_after]
    · rw [rcvdData_concat, hterm, q5, hst, hX, Nat.zero_add]
    · rw [h'nxt, hst, h'irs, h'pf, hX]
      have := nxt_step (r.seg.header.seq) (r.seg.header.seq + 1) 0 c.1 c.2
        (by rw [off_zero]; simp)
      rw [Nat.zero_add] at this
      exact this
    · unfold Octs
      rw [hst, hp, hXdef]
      have hfds : r.seg.firstDataSeq = r.seg.header.seq + 1 := by simp [Segment.firstDataSeq, hsyn]
      have hskip : (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat = 0 := by
        rw [hfds, UInt32.sub_self]; rfl
      have hL : r.seg.segLen = 1 + r.seg.data.length + (if r.seg.header.flags.fin then 1 else 0) := by
        simp [Segment.segLen, hsyn]; omega
      have hlenc : c.1 ≤ r.seg.data.length - (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat := by
        rcases Nat.eq_zero_or_pos c.1 with h0 | h0
        · omega
        · exact hposF h0
      rw [hskip] at hlenc
      have hWb : v.rcvWnd ≤ 65535 := Nat.min_le_right _ _
      have hpos : ∀ k < c.1, r.seg.header.seq + 1 + UInt32.ofNat k ∈ receivePositions a (proj log) r := by
        intro k hk
        rw [mem_positions_first a (proj log) r hps]
        refine ⟨⟨k + 1, by rw [hL]; split <;> omega, by rw [one_off]⟩, fun he => ?_⟩
        have h2 := congrArg (fun z => (z - r.seg.header.seq).toNat) he
        simp only [one_off, UInt32.sub_self] at h2
        rw [off_sub _ _ (by omega)] at h2
        simp at h2
      have hoct : ∀ k < c.1, octetAt r.seg (r.seg.header.seq + 1 + UInt32.ofNat k) =
          r.seg.data[(r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat + k]? := by
        intro k hk
        unfold octetAt
        rw [sub_add_off _ _ k (by rw [hskip]; omega)]
      rw [octets_take a (proj log) r [] (r.seg.header.seq + 1) c
        (r.seg.header.seq + 1 - r.seg.firstDataSeq).toNat (octets_of_none a _ q1)
        (by rw [q1]; rfl) htaken hrs (by omega) hpos hoct (by rw [hskip]; exact hlenc), List.nil_append]
    · intro w hw
      rw [hp, sentAcks_first a _ r hps, q4] at hw
      simp at hw
  · intro hl; rw [hl] at h'ph; simp [TcpModel.Phase.synchronized] at h'ph

/-- The peer's <SYN> without ACK, to a record in LISTEN or crossing ours in
SYN-SENT: SYN-RECEIVED, RCV.NXT just past it, its text left waiting. The
send side is the caller's: `h'before` says how it stands. -/
theorem core_peerSyn {a : Agreed} {v v' : View} {log : Log} (h : Core a v log)
    (hph : v.phase = .listen ∨ v.phase = .synSent) (r : Rx) (m : RecvMore)
    (hpr : r.d.action = .process) (hver : r.d.verdict = .accept) (hq : r.d.queued = [])
    (hsyn : r.seg.header.flags.syn = true) (hack : r.seg.header.flags.ack = false)
    (hlen : r.seg.data.length ≤ 65535)
    (h'ph : v'.phase = .synReceived) (h'sa : v'.synAcked = false)
    (h'before : v'.sndUna = v'.iss ∧
      (((sndState a (proj log)).iss = none ∧ v'.sndNxt = v'.iss ∧ v'.synSent = false) ∨
       ((sndState a (proj log)).iss = some v'.iss ∧ (sndState a (proj log)).una = v'.iss ∧
         (sndState a (proj log)).nxt = v'.iss + 1 ∧ v'.sndNxt = v'.iss + 1)))
    (h'irs : v'.irs = r.seg.header.seq) (h'rn : v'.rcvNxt = r.seg.header.seq + 1)
    (h'buf : v'.rcvBuf = v.rcvBuf) (h'pf : v'.peerFin = false) :
    Core a v' (log ++ [.received r m]) := by
  have hp := proj_received log r m
  obtain ⟨hps, hun⟩ := h.early hph
  obtain ⟨q1, q2, q3, q4, q5⟩ := h.noPeer hps
  have hsnd := sndState_noack a (proj log) r hack
  have hpeer := peerSyn_first (proj log) r hps hpr hsyn
  have hest : established a (proj log ++ [.received r]) = false := by
    simp [established, hsnd, ← h.synAcked, hun]
  have htaken : r.taken = true := by simp [Rx.taken, hver, hpr]
  obtain ⟨hrs, hterm⟩ := passive_sim a (proj log) r q1 htaken hq hsyn hlen hest
  have hst : stream (log ++ [.received r m]) v' = [] := by
    simp only [stream, receivedStream_received, h'buf, q2, q3, List.nil_append]
  refine ⟨receiveDataOk_quiet a log _ h.recv rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, txs_received]; exact h.noWs
  · rw [hp, hsnd, h'sa, ← h.synAcked, hun]
  · intro _; rw [hp, hsnd]; exact h'before
  · intro hs; rw [h'ph] at hs; simp [TcpModel.Phase.synchronized] at hs
  · rintro (hl | hl) <;> rw [h'ph] at hl <;> cases hl
  · intro _; rw [hp, hpeer]; exact ⟨rfl, h'sa⟩
  · rw [h'pf, h'ph]; simp
  · rw [hp, hpeer]; intro hn'; simp at hn'
  · rw [hp, hpeer]
    intro ps' hps''
    cases hps''
    refine ⟨h'irs.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrs]
      simp [inOrder, rstate, h'rn, h'pf]
    · rw [rcvdData_concat, hterm, q5, hst]; rfl
    · rw [h'rn, hst, h'irs, h'pf]
      simp only [List.length_nil, Bool.false_eq_true, ↓reduceIte, UInt32.add_zero]
      rw [off_zero]
    · unfold Octs
      rw [hst, hp]
      refine octets_still a (proj log) r [] (octets_of_none a _ q1) fun c hc => ?_
      rw [hrs, Option.some.injEq] at hc
      subst hc
      rw [q1]
      exact ⟨rfl, rfl⟩
    · intro w hw
      rw [hp, sentAcks_first a _ r hps, q4] at hw
      simp at hw
  · intro hl; rw [h'ph] at hl; cases hl

/-! ## The state changes and a record made -/

/-- CLOSE moves ESTABLISHED to FIN-WAIT-1 and CLOSE-WAIT to LAST-ACK. -/
theorem core_close {a : Agreed} {v : View} {log : Log} (h : Core a v log) (ph : TcpModel.Phase)
    (hph : (v.phase = .established ∧ ph = .finWait1) ∨ (v.phase = .closeWait ∧ ph = .lastAck)) :
    Core a { v with phase := ph } log := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := h
  have hs : v.phase.synchronized = true := by
    rcases hph with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> rfl
  refine ⟨r1, r2, r3, r4, fun _ => r5 hs, ?_, ?_, ?_, r9, r10, ?_⟩
  · rintro (hl | hl) <;> rcases hph with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hl
  · intro hl; rcases hph with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hl
  · rw [r8]
    rcases hph with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;> rw [hv] <;> simp
  · intro hl; rcases hph with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases hl

/-- A record just made, its log holding only calls: LISTEN or SYN-SENT,
nothing sent or received. -/
theorem core_fresh (a : Agreed) (v : View) (log : Log)
    (hlog : ∀ e ∈ log, e.event? = none ∧ quiet e = true)
    (hph : v.phase = .listen ∨ v.phase = .synSent) (hsa : v.synAcked = false)
    (hsu : v.sndUna = v.iss) (hsn : v.sndNxt = v.iss) (hss : v.synSent = false)
    (hrb : v.rcvBuf = []) (hpf : v.peerFin = false) : Core a v log := by
  have hp : proj log = [] := by
    have := proj_quiets [] log fun e he => (hlog e he).1
    rwa [List.nil_append, proj_nil] at this
  have hrs : receivedStream log = [] := by
    have := receivedStream_quiets [] log fun e he => (hlog e he).2
    rwa [List.nil_append, receivedStream_nil] at this
  have hsnd : sndState a [] = SndState.init := rfl
  refine ⟨by simpa using receiveDataOk_quiets a [] log (receiveDataOk_nil a) fun e he => (hlog e he).2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]; intro x hx; simp [txs] at hx
  · rw [hp, hsnd, hsa]; rfl
  · intro _; rw [hp, hsnd]; exact ⟨hsu, Or.inl ⟨rfl, hsn, hss⟩⟩
  · intro hs; rcases hph with hl | hl <;> rw [hl] at hs <;> simp [TcpModel.Phase.synchronized] at hs
  · intro _; rw [hp]; exact ⟨rfl, hsa⟩
  · intro hl; rcases hph with hl' | hl' <;> rw [hl'] at hl <;> cases hl
  · rw [hpf]; rcases hph with hl | hl <;> rw [hl] <;> simp
  · intro _; rw [hp, hrb, hrs]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [hp]; intro ps hps; simp [peerSyn, rxs] at hps
  · intro _; rw [hp, hsnd]; rfl

/-- Once our SYN is acknowledged, the send-side fields of the view may move
freely. -/
theorem core_snd {a : Agreed} {v v' : View} {log : Log} (h : Core a v log) (hsa : v.synAcked = true)
    (h1 : v'.phase = v.phase) (h2 : v'.synAcked = v.synAcked) (h3 : v'.irs = v.irs)
    (h4 : v'.rcvNxt = v.rcvNxt) (h5 : v'.rcvBuf = v.rcvBuf) (h6 : v'.rcvCap = v.rcvCap)
    (h7 : v'.peerFin = v.peerFin) : Core a v' log := by
  have hw : v'.rcvWnd = v.rcvWnd := by simp only [View.rcvWnd, h5, h6]
  have hst : stream log v' = stream log v := by simp only [stream, h5]
  have hrst : rstate v' = rstate v := by simp only [rstate, h4, h7]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := h
  refine ⟨r1, r2, by rw [h2]; exact r3, fun hf => ?_, by rw [h1, h2]; exact r5, by rw [h1, h2]; exact r6,
    by rw [h1, h2]; exact r7, by rw [h1, h7]; exact r8, ?_, ?_, by rw [h1]; exact r11⟩
  · rw [h2, hsa] at hf; cases hf
  · intro hn
    obtain ⟨q1, q2, q3, q4, q5⟩ := r9 hn
    exact ⟨q1, by rw [h5]; exact q2, q3, q4, q5⟩
  · intro ps hps
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := r10 ps hps
    refine ⟨by rw [h3]; exact q1, by rw [hrst]; exact q2, by rw [hst]; exact q3,
      by rw [hst, h4, h3, h7]; exact q4, ?_, ?_⟩
    · unfold Octs
      rw [hst]
      exact q5
    · intro w hw'
      obtain ⟨k, hk, e1, e2⟩ := q6 w hw'
      exact ⟨k, hk, by rw [e1, h4], by rw [hw]; exact e2⟩

end TcpModel.Inv
